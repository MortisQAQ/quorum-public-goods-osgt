"""Print a closed Lean 4 proof from a JSON NPf transcript to standard output.

Pipe the result to 'lake env lean --stdin' in lean/ (UTF-8). Lean checks all
source equalities, side conditions, formula shapes and tree costs itself.
"""

import argparse
import json
import os
import subprocess
from pathlib import Path

from npf_certificates import Line, Transcript, guard, replay, search


def freeze(value):
    return tuple(map(freeze, value)) if isinstance(value, list) else value


def load(path):
    data = json.loads(path.read_text(encoding="utf-8"))
    profile, goal = freeze(data["profile"]), freeze(data["goal"])
    lines = [Line(row["rule"], freeze(row["args"]), freeze(row["refs"])) for row in data["lines"]]
    cost = replay(profile, lines, goal, data["budget"])
    if cost != data["cost"]:
        raise ValueError("incorrect transcript cost")
    return profile, goal, data["budget"], lines, cost


def to_lean(profile, goal, budget, lines):
    n = len(profile)
    header = ["import OpenSourceGames.NPlayerEngine", "namespace OSGT.CertificateReplay"]
    terms = {}

    def name(term):
        if term in terms:
            return terms[term]
        tag, *args = term
        parts = [name(arg) if isinstance(arg, tuple) else
                 "." + arg if arg in ("C", "D") else str(arg) for arg in args]
        program = tag in ("const", "ite", "search")
        symbol = ("p" if program else "f") + str(len(terms))
        terms[term] = symbol
        kind = "NProg" if program else "NFormula"
        header.append(f"private abbrev {symbol} : {kind} {n} := .{tag} {' '.join(parts)}")
        return symbol

    names = [name(p) for p in profile]
    if names:
        selection = " ".join(f"if i.val = {i} then {p} else" for i, p in enumerate(names[:-1]))
        header.append(f"private def profile : Profile {n} := fun i => {selection} {names[-1]}")
    else:
        header.append("private def profile : Profile 0 := Fin.elim0")
    t = Transcript(profile)
    proof = []
    side = "(by decide)"
    for j, line in enumerate(lines):
        t.emit(line.rule, *line.args, refs=line.refs)
        result = t.proved[j]
        refs = [f"h{i}" for i in line.refs]
        pre = [t.proved[i] for i in line.refs]
        costs = [item.cost for item in pre]
        forms = [item.formula for item in pre]
        args = list(line.args)
        rule = line.rule
        if rule == "mp":
            args = [*costs, forms[0][1], result.formula, *refs, side]
        elif rule == "implTrans":
            args = [forms[0][1], forms[0][2], forms[1][2], *costs, *refs, side]
        elif rule == "impS2":
            args = [forms[0][1], forms[1][2], result.formula[2], *costs, result.cost, *refs, side]
        elif rule == "andIntroImp":
            args = [forms[0][1], forms[0][2], forms[1][2], *costs, *refs, side]
        elif rule == "boxIntro":
            args = [args[0], result.cost, forms[0], f"(NPf_mono {refs[0]} {side})", side]
        elif rule in ("axKf", "box4", "boxMono"):
            split = 3 if rule == "axKf" else 2
            args = [*args[:split], result.cost, *args[split:], side, side]
        elif rule in ("diagF", "diagB"):
            args = [costs[0], forms[0][1][1], args[0], result.cost, forms[0][2], *refs, side]
        elif rule == "constBranch":
            args = [args[0], "." + profile[args[0]][1], args[1], "rfl", side]
        elif rule == "searchBranch":
            i = args[0]
            _, k, phi, yes, no = profile[i]
            args = [i, k, phi, "." + yes[1], "." + no[1], "rfl", side]
        else:
            args.append(side)
        words = [name(arg) if isinstance(arg, tuple) else str(arg) for arg in args]
        proof.append(f"  have h{j} : NPf profile {result.cost} {name(result.formula)} :=")
        proof.append(f"    NPf.{rule} " + " ".join(words))
    theorem = f"private theorem witness : NPf profile {budget} {name(goal)} := by"
    body = [theorem, *proof, f"  exact NPf_mono h{len(lines)-1} {side}"]
    for i, p in enumerate(profile):
        if p[0] == "search" and p[1:3] == (budget, goal) and p[3][0] == p[4][0] == "const":
            body += [f"example : nplay profile 2 {i} = some .{p[3][1]} := by",
                     f"  have hit := (proofSearch_spec profile {budget} {name(goal)}).2 witness",
                     f"  change (if proofSearch profile {budget} {name(goal)} then some Action.{p[3][1]} "
                     f"else some Action.{p[4][1]}) = some Action.{p[3][1]}",
                     "  simp [hit]"]
    if n and tuple(search(budget, guard([(i+1) % n], 1)) for i in range(n)) == profile:
        body += [f"example : profile = quorumBot (cycleGraph {n}) (fun _ => 1) {budget} := by",
                 "  funext i", "  fin_cases i <;> rfl"]
    return "\n".join(header + body + ["#print axioms witness", "end OSGT.CertificateReplay"])


def check_lean(source):
    directory = Path(__file__).resolve().parents[1] / "lean"
    env = os.environ.copy()
    if os.name == "nt":
        elan = Path("D:/.elan")
        env.update(ELAN_HOME=str(elan), PATH=str(elan / "bin") + os.pathsep + env["PATH"],
                   TEMP="D:\\tmp", TMP="D:\\tmp")
        tag = (directory / "lean-toolchain").read_text(encoding="utf-8").strip()
        name = tag.replace("/", "--").replace(":", "---")
        lake = elan / "toolchains" / name / "bin" / "lake.exe"
    else:
        lake = "lake"
    subprocess.run([lake, "env", "lean", "--stdin"], cwd=directory, env=env,
                   input=source.encode("utf-8"), check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path)
    parser.add_argument("--check-lean", action="store_true",
                        help="pass the generated proof to the pinned Lean kernel")
    config = parser.parse_args()
    profile, goal, budget, lines, _ = load(config.certificate)
    source = to_lean(profile, goal, budget, lines)
    if config.check_lean:
        check_lean(source)
        print(f"Lean accepted the {len(lines)}-line certificate.")
    else:
        print(source)
