# Reproduce the local artifact using the pinned Lean toolchain and cached Mathlib.
$ErrorActionPreference = 'Stop'
$env:ELAN_HOME = 'D:\.elan'
$env:PATH = 'D:\.elan\bin;' + $env:PATH
$env:TMP = 'D:\tmp'
$env:TEMP = 'D:\tmp'
$env:PYTHONDONTWRITEBYTECODE = '1'
$env:PYTHONUTF8 = '1'
$env:PYTHONIOENCODING = 'utf-8'
[Console]::OutputEncoding = [System.Text.UTF8Encoding]::new($false)
$OutputEncoding = [Console]::OutputEncoding
$lakeExe = 'D:\.elan\toolchains\leanprover--lean4---v4.28.0\bin\lake.exe'
$pythonExe = 'D:\.conda\envs\pytorch\python.exe'
Push-Location -LiteralPath (Join-Path $PSScriptRoot 'lean')
try {
    $leanExe = Join-Path (Split-Path -Parent $lakeExe) 'lean.exe'
    $version = & $leanExe --version
    if ($LASTEXITCODE -ne 0 -or $version -notmatch 'version 4\.28\.0[, )]') { throw "Unexpected Lean version $version" }
    Write-Output $version
    $mathlib = (Get-Content -Encoding UTF8 -Raw -LiteralPath 'lake-manifest.json' | ConvertFrom-Json).packages |
        Where-Object name -eq mathlib
    $mathlibHead = & git -C .lake/packages/mathlib rev-parse HEAD
    if ($LASTEXITCODE -ne 0 -or $mathlib.inputRev -ne 'v4.28.0' -or $mathlibHead -ne $mathlib.rev) {
        throw "Cached Mathlib checkout differs from the pinned v4.28.0 manifest"
    }
    Write-Output "Mathlib $($mathlib.inputRev) at $mathlibHead"
    $ownSources = @(Get-ChildItem -LiteralPath OpenSourceGames -Filter '*.lean' -File -Recurse)
    $ownSources += Get-Item -LiteralPath 'OpenSourceGames.lean', 'Audit.lean'
    $placeholders = $ownSources | Select-String -Encoding UTF8 -CaseSensitive -Pattern '\b(sorry|admit|sorryAx)\b|^\s*(?:private\s+)?axiom\s+'
    if ($placeholders) { throw "Found a proof placeholder or axiom declaration in project sources: $placeholders" }
    Write-Output "Scanned $($ownSources.Count) project Lean files for proof placeholders and axiom declarations."
    & $lakeExe build
    if ($LASTEXITCODE -ne 0) { throw "Lake build failed with exit $LASTEXITCODE" }
    & $lakeExe env lean Audit.lean
    if ($LASTEXITCODE -ne 0) { throw "Lean axiom audit failed with exit $LASTEXITCODE" }
} finally {
    Pop-Location
}
Push-Location -LiteralPath $PSScriptRoot
try {
    & $pythonExe --version
    & $pythonExe code/verify_osgt.py
    if ($LASTEXITCODE -ne 0) { throw "Python verification failed with exit $LASTEXITCODE" }
    & $pythonExe code/verify_osgt.py --replay code/example_npf_certificate.json
    if ($LASTEXITCODE -ne 0) { throw "Certificate replay failed with exit $LASTEXITCODE" }
    & $pythonExe -B code/lean_certificate.py code/example_npf_certificate.json --check-lean
    if ($LASTEXITCODE -ne 0) { throw "Kernel replay of the Python certificate failed with exit $LASTEXITCODE" }
} finally {
    Pop-Location
}
