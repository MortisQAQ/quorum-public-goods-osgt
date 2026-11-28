"""Finite audit of bounded proof policies, coalitions and network topologies.

Run from any directory. Without --write, compare recomputed outputs to the
tracked JSON and SVG files. All checks use the Python standard library.
"""

import argparse
import json
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from pathlib import Path

from bounded_search import BoundedSearch
from lean_certificate import load as load_certificate
from npf_certificates import (BOT, C, D, TOP, Line, Transcript, atom, box, guard,
                              imp, replay, require, search, size)
from operational_checks import Execution, height, short_queries


ROOT = Path(__file__).resolve().parents[1]
BUDGET = 2**26


def indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def assignments(n):
    """Enumerate ordered disjoint (defectors, shields), including empty sets."""
    full = (1 << n) - 1
    for defect in range(full + 1):
        available = full ^ defect
        shield = available
        while True:
            yield defect, shield
            if not shield:
                break
            shield = (shield - 1) & available


def graphs(n, loops=False, excess=False):
    full = (1 << n) - 1
    rows = [[(row, t) for row in range(full + 1) if loops or not (row >> i & 1)
             for t in range(row.bit_count() + 1 + int(excess))] for i in range(n)]
    yield from product(*rows)


def cycle(n):
    return tuple((1 << ((i + 1) % n), 1) for i in range(n))


def modules(n, s, clique=True):
    require(n % s == 0, "equal module sizes")
    if clique:
        return tuple(((((1 << s) - 1) << (i // s * s)) ^ (1 << i), s - 1) for i in range(n))
    return tuple((1 << (i // s * s + (i + 1) % s), 1) for i in range(n))


def canonical(rows, defect=0, shield=0, budget=BUDGET):
    return tuple(D if defect >> i & 1 else C if shield >> i & 1 else
                 search(budget, guard(indices(neighbors), tau))
                 for i, (neighbors, tau) in enumerate(rows))


class GraphChecks:
    def __init__(self, rows):
        self.n = len(rows)
        self.full = (1 << self.n) - 1
        self.fails = [sum(1 << i for i, (row, t) in enumerate(rows)
                          if (row & mask).bit_count() < t) for mask in range(self.full + 1)]

    def peel(self, defect, shield=0):
        live = self.full ^ defect
        while True:
            after = live & ~(self.fails[live] & ~shield)
            if live == after:
                return live
            live = after

    def union_of_supported(self, defect, shield):
        """Independent specification, brute-force union of all postfixed sets."""
        allowed, union = self.full ^ defect, 0
        sub = allowed
        while True:
            if not (sub & self.fails[sub] & ~shield):
                union |= sub
            if not sub:
                return union
            sub = (sub - 1) & allowed


def lpgg(mask, i, n, r, c=Q(1)):
    return r * c * mask.bit_count() / n - c * ((mask >> i) & 1)


def tpgg(mask, i, t, b=Q(3), c=Q(2)):
    return b * (mask.bit_count() >= t) - c * ((mask >> i) & 1)


def encode(obj):
    return json.dumps(obj, indent=2, ensure_ascii=False) + "\n"


def primitive_checks():
    p = tuple(search(BUDGET, guard([(i + 1) % 3], 1)) for i in range(3))
    execution = Execution(p)
    require(execution.exact == 7, "three-cycle certificate")
    phi = p[0][2]
    cost, lines = execution.evidence[BUDGET, phi]
    rejected = []
    def reject(name, attempt):
        try:
            attempt()
        except ValueError:
            rejected.append(name)
        else:
            raise AssertionError(f"accepted invalid certificate: {name}")
    reject("one below replayed tree cost", lambda: replay(p, lines, phi, cost - 1))
    reject("wrong goal", lambda: replay(p, lines, BOT, cost))
    reject("hidden source changed", lambda: replay((p[0], p[1], D), lines, phi, cost))
    reject("missing diagonal premise", lambda: replay(p, [Line("diagF", (1,), ())], phi, cost))
    reject("forward reference", lambda: replay(p, [Line("mp", (), (0, 0))], phi, cost))
    reject("program in formula slot", lambda: replay(p, [Line("implTop", (C,), ())], imp(C, TOP), 50))
    reject("unsupported nested search branch",
           lambda: Transcript((search(7, TOP, search(3, TOP), C),)).emit("searchBranch", 0))
    reject("invalid modal K budget", lambda: Transcript(p).emit("axKf", 2, 2, 3, TOP, TOP))
    t = Transcript((C,))
    j = t.emit("implTop", TOP)
    dup = t.emit("andIntroImp", refs=(j, j))
    require(t.proved[dup].cost == 2 * t.proved[j].cost + size(t.proved[dup].formula, (C,)),
            "a shared line must be charged twice")
    require(short_queries((C,), 3) == {TOP, imp(TOP, TOP), imp(BOT, TOP)}, "small rule census")
    require(box(1, TOP) in short_queries((D,), 4), "small box")
    counts = {}
    for profile in ((C,), (D,), (search(2, TOP),)):
        oracle = BoundedSearch(profile)
        checks = 0
        for k in range(5):
            expected = short_queries(profile, k)
            for length in range(1, k+1):
                for formula in oracle.terms_of_size(length):
                    require(oracle.decide(k, formula) == (formula in expected), "exhaustive rule census")
                    checks += 1
        counts[profile[0][0]+str(profile[0][1])] = checks
        for k in range(11):
            require(oracle.decide(k, atom(0)) == (profile == (C,) and k >= 7),
                    "exact budget threshold for an atomic cooperation proof")
    opens = Execution((C, search(7, atom(0)), search(6, atom(0))))
    require(opens.exact == 3, "one-unit budget gap")
    # Deliberately unresolved: a transparent ite plays C, but the reader has no positive
    # source rule for an ite. Absence from our certificate generator cannot establish D.
    unknown = Execution((search(64, atom(1)), ("ite", C, "C", C, D)))
    require(unknown.masks == [2, 3], "unproved queries cannot be declared false")
    return ({"profile": "cycle of length 3, threshold 1", "budget": BUDGET,
             "queried_agent": 0, "certified_actions": "CCC", "guard_cost": cost,
             "certificate_lines_including_premise_sharing": len(lines),
             "calculus_exhaustion": {"maximum_executed_budget": 10,
                                     "all_formula_queries_against_independent_0_to_4_census": counts,
                                     "const_C_atomic_proof_minimum_cost": 7},
             "rejected_mutations": rejected, "inconclusive_query_possible_C_masks": unknown.masks},
            {"profile": p, "goal": phi, "budget": BUDGET, "cost": cost,
             "lines": [{"rule": line.rule, "args": line.args, "refs": line.refs} for line in lines]})


def operational_suite():
    counts, evidence = Counter(), Counter()
    # Cache source-identical profiles reached through different graph descriptions.
    solved = {}
    def solve(p):
        if p not in solved:
            ex = Execution(p)
            solved[p] = ex.exact
            evidence.update(ex.reasons)
        return solved[p]
    for n in (1, 2):
        for rows in graphs(n, loops=True, excess=True):
            g = GraphChecks(rows)
            for d, s in assignments(n):
                expected = g.peel(d, s)
                require(g.union_of_supported(d, s) == expected, "anchored core")
                require(solve(canonical(rows, d, s)) == expected, "independent operational/core mismatch")
                counts[f"N={n} with loops and thresholds 0..outdegree+1"] += 1
    for rows in (cycle(3), modules(3, 3), ((6,1),(5,1),(3,1)),
                 ((6,2),(4,1),(0,0)), ((1,1),(1,1),(3,1))):
        g = GraphChecks(rows)
        for d, s in assignments(3):
            require(solve(canonical(rows, d, s)) == g.peel(d,s), "three-player profiles")
            counts["five named three-player graphs, all constant interventions"] += 1
    # Conditional deviations with guaranteed outcome decisions in this finite suite.
    # The underbudget searches have a negative answer by conclusion size alone.
    # Positive-budget readers of arbitrary ite programs may remain unresolved.
    h = canonical(cycle(3))
    ex = Execution((h[0], h[1], D))
    require(ex.exact == 0 and (h[0],h[1]) == ex.profile[:2], "one-hop counterexample")
    for budget in range(5):
        tests = (TOP, BOT, box(1, TOP), imp(BOT, TOP), atom(0), imp(TOP, atom(0)))
        for phi in tests:
            branch = search(budget, phi, C, D)
            p = (C, ("ite", branch, "C", search(0, TOP, D, C), D))
            run = Execution(p)
            require(run.exact == 1 + 2 * (phi in short_queries(p, budget)), "small branch")
            require(run.run(p[1], 1, run.exact) == {None}, "fuel floor")
            require(run.run(p[1], height(p[1]) + 7, run.exact) == run.run(p[1], height(p[1]), run.exact),
                    "fuel persistence")
            counts["nested search/ite full-oracle small-budget queries"] += 1
    rows = cycle(3)
    graph = GraphChecks(rows)
    library = (C, D, search(4, box(1,TOP), D,C), ("ite",D,"C",D,C),
               search(0, atom(0), C,D), search(3, TOP, search(0, BOT, D,C), D))
    seen, constant_only, resolved, ambiguous = 0, 0, 0, 0
    for choices in product(range(-1, len(library)), repeat=3):
        coalition = sum(1 << i for i, x in enumerate(choices) if x >= 0)
        if not coalition:
            continue
        p = tuple(h[i] if x < 0 else library[x] for i,x in enumerate(choices))
        run = Execution(p)
        seen += 1
        constant_only += all(x < 2 for x in choices)
        resolved += len(run.masks) == 1
        ambiguous += len(run.masks) > 1
        for actual in run.masks:
            d, s = coalition & ~actual, coalition & actual
            require(not (actual & ~graph.union_of_supported(d,s)), "canonical payoff dominance")
        counts["nonempty coalition submissions"] += 1
    require(seen == resolved + ambiguous and resolved and ambiguous, "conditional coverage")
    require((seen, constant_only) == (342, 26), "coalition submission composition")
    k = 128
    reader = search(k, guard([1,2], 1))
    plain = (reader, C, D)
    padded_d = ("ite", D, "D", D, search(1 << k, TOP, C, C))
    padded = (reader, C, padded_d)
    require(Execution(plain).exact == 3 and Execution(padded).exact == 2, "padding effect")
    # The second K3 has no outgoing arcs into the padded block. Its joint proof
    # is still obtainable even when player 0's actual source exceeds the budget.
    block_budget = 2**22
    rows = modules(6, 3)
    block_profile = canonical(rows, budget=block_budget)
    evidence_rows = []
    for action in ("C", "D"):
        source = ("ite", ("const", action), action, ("const", action),
                  search(1 << block_budget, BOT, D, D))
        plain_block = (("const", action),) + block_profile[1:]
        padded_block = (source,) + block_profile[1:]
        before, after = Execution(plain_block), Execution(padded_block)
        expected_after = 0b111000 | int(action == "C")
        require(before.exact == (63 if action == "C" else 56), "unmodified independent blocks")
        require(after.exact == expected_after and size(source) > block_budget, "out-closed block")
        costs = [after.evidence[block_budget, padded_block[i][2]][0] for i in (3,4,5)]
        evidence_rows.append({"padded_action": action, "original_C_mask": before.exact,
                              "padded_C_mask": after.exact, "source_size": size(source),
                              "unaffected_guard_certificate_costs": costs})
    return {"counts": dict(counts), "distinct_canonical_source_profiles": len(solved),
            "canonical_query_decisions_in_hypothetical_assignments": dict(sorted(evidence.items())),
            "conditional_suite": {"constant_only": constant_only, "with_conditional": seen - constant_only,
                                  "fully_resolved": resolved, "inconclusive": ambiguous,
                                  "all_outer_approximation_masks_checked": True},
            "padding": {"budget": k, "unmodified_guard_size": size(reader[2], plain),
                        "padded_guard_size": size(reader[2], padded), "before": "CCD", "after": "DCD"},
            "padding_on_two_K3_blocks": {"budget": block_budget, "vertex": 0, "runs": evidence_rows}}


def small_games():
    n = 3
    configs = checks = 0
    results = Counter()
    for rows in graphs(n):
        g = GraphChecks(rows)
        states = [(d, s, g.union_of_supported(d,s)) for d,s in assignments(n)]
        for d, s, mask in states:
            require(g.peel(d,s) == mask, "exhaustive anchored core")
            checks += 1
        for r in (Q(3,2), Q(2)):
            nash = all(r * (n-g.peel(1 << v).bit_count()) >= n for v in range(n))
            tu = all((d|s).bit_count()*r*(n-g.peel(d,s).bit_count()) >= n*d.bit_count()
                     for d,s,_ in states)
            flags = dict(nash=True, all_strict=True, tu=True)
            for d,s,mask in states:
                coalition = d|s
                if not coalition:
                    continue
                gain = [lpgg(mask,i,n,r)-lpgg(g.full,i,n,r) for i in indices(coalition)]
                flags["nash"] &= not (coalition.bit_count()==1 and gain[0]>0)
                flags["all_strict"] &= not all(x>0 for x in gain)
                flags["tu"] &= sum(gain) <= 0
            require((nash,nash,tu) == tuple(flags.values()), "LPGG finite equilibrium criteria")
            results[str(r)+" Nash"] += nash
            results[str(r)+" TU"] += tu
        for t in range(1,n):
            cond = all(n-g.peel(1<<v).bit_count() >= n-t+1 for v in range(n))
            direct = all(tpgg(mask,i,t)<=tpgg(g.full,i,t) for d,s,mask in states
                         if (d|s).bit_count()==1 for i in indices(d|s))
            require(cond == direct, "TPGG singleton threshold")
        configs += 1
    return {"N": n, "loop_free_viable_graph_threshold_configurations": configs,
            "all_disjoint_defector_shield_assignments": checks, "LPGG_counts": dict(results),
            "TPGG_thresholds": [1, 2]}


def extremal_suite():
    """Every viable simple four-vertex graph and every canonical assignment."""
    n = 4
    cases = list(assignments(n))
    counts = Counter({"rigid equality configurations q=2": 0, "rigid equality configurations q=3": 0})
    target = []
    for rows in graphs(n):
        g = GraphChecks(rows)
        minimum_survival = min(g.peel(1<<v).bit_count() for v in range(n))
        # Largest integer q for which m*lost >= q*d on every nonempty defection.
        safe_to = min((d|s).bit_count()*(n-g.peel(d,s).bit_count())//d.bit_count()
                      for d,s in cases if d)
        for q in (2,3):
            if safe_to < q:
                continue
            counts[f"TU profiles with r=4/{q}"] += 1
            pred = [sum(1 << u for u,(row,t) in enumerate(rows)
                        if (row>>v)&1 and row.bit_count()==t) for v in range(n)]
            require(all(x.bit_count() >= q-1 for x in pred), "tight predecessor lower bound")
            counts[f"individual tight-predecessor bounds checked q={q}"] += n
            if minimum_survival == n-q:
                require(n%q==0 and all(row.bit_count()==t==q-1 for row,t in rows),
                        "extremal thresholds")
                require(all((rows[u][0]|(1<<u))==(row|(1<<i)) for i,(row,t) in enumerate(rows)
                            for u in indices(row)), "extremal cliques")
                target.append([row for row,_ in rows])
                counts[f"rigid equality configurations q={q}"] += 1
            require(minimum_survival <= n-q-(n%q != 0), "nondivisible bound")
        counts["graphs_and_thresholds"] += 1
    require(len(target)==3, "three labeled pairings")
    constructions = []
    for n in range(3,9):
        for q in range(2,n):
            if n%q == 0:
                rows = modules(n,q)
            else:
                full = (1 << n) - 1
                rows = tuple((full ^ (1 << i), n-1) if i < q else (0,0) for i in range(n))
            g = GraphChecks(rows)
            survival = min(g.peel(1<<v).bit_count() for v in range(n))
            require(survival == n-q-(n%q!=0), "construction survival")
            require(all((d|s).bit_count()*(n-g.peel(d,s).bit_count())>=q*d.bit_count()
                        for d,s in assignments(n)), "construction TU")
            constructions.append({"n":n,"q":q,"worst_survival":survival})
    return {"N":4,"loop_free_viable":dict(counts),"equally_optimal_pairings":target,
            "nondivisible_and_divisible_witnesses":constructions}


def tpg_games():
    cases = 0
    for n in range(2,8):
        for name,rows in (("clique", modules(n,n)), ("cycle",cycle(n))):
            g = GraphChecks(rows)
            outcomes = [(d,s,g.union_of_supported(d,s)) for d,s in assignments(n) if d|s]
            for t in range(1,n):
                weak,tu = set(),set()
                for d,s,mask in outcomes:
                    m=(d|s).bit_count()
                    gain=[tpgg(mask,i,t)-tpgg(g.full,i,t) for i in indices(d|s)]
                    if all(x>=0 for x in gain) and any(x>0 for x in gain):
                        weak.add(m)
                    if sum(gain)>0:
                        tu.add(m)
                    cases+=1
                expected=set(range((t+1) if name=="clique" else 2,n+1))
                require(weak==tu==expected, "TPGG exact coalition cardinalities")
    return {"N_range":[2,7],"T":"all integers 1..N-1","B":3,"c":2,
            "coalition_assignment_threshold_cases":cases,
            "violating_exact_sizes":{"complete":"T+1..N","cycle":"2..N"}}


def mixed_case():
    rows=((2,1),(1,1),(3,1),(52,3),(44,3),(28,3))
    g=GraphChecks(rows)
    r,p,n=Q(2),Q(1,8),6
    singleton=[n-g.peel(1<<v).bit_count() for v in range(n)]
    require(singleton==[6,6,4,3,3,3],"singleton collapse sizes")
    gains=[Q(0),Q(0)]
    lottery=[]
    for a,b in product((C,D),repeat=2):
        pfile=list(canonical(rows))
        pfile[:2]=[a,b]
        mask=Execution(tuple(pfile)).exact
        d=(a==D)+(b==D)
        weight=p**d*(1-p)**(2-d)
        lottery.append({"programs":a[1]+b[1],"probability":str(weight),"cooperators":mask.bit_count()})
        for i in range(2):
            gains[i]+=weight*(lpgg(mask,i,n,r)-lpgg(g.full,i,n,r))
    require(gains==[Q(1,48)]*2,"independent mixed deviation")
    return {"rows":rows,"multiplier":str(r),"defection_probability":str(p),
            "singleton_collapse_sizes":singleton,"draws":lottery,"gains":list(map(str,gains))}


def hybrid_table():
    n=12
    results=[]
    for r in (Q(2),Q(5,2),Q(3),Q(4)):
        flags=[]
        for t in range(1,n+1):
            rows=cycle(t)+((0,0),)*(n-t)
            g=GraphChecks(rows)
            outsiders=g.full ^ ((1<<t)-1)
            mask=g.peel(outsiders)
            require(mask.bit_count()==t,"hybrid on-path count")
            profitable=False
            for i in range(n):
                for action in (C,D):
                    d=(outsiders & ~(1<<i)) | ((1<<i) if action==D else 0)
                    s=(1<<i) if action==C else 0
                    after=g.peel(d,s)
                    profitable |= lpgg(after,i,n,r)>lpgg(mask,i,n,r)
            require((not profitable)==(r*t>=n),"hybrid cutoff")
            flags.append(not profitable)
        results.append({"r":str(r),"is_nash_for_t_1_to_12":flags})
    return {"N":n,"on_path_cooperators":list(range(1,n+1)),
            "t1_convention":"self-loop","pure_constant_unilateral_deviations":results}


def singleton_statistics(graph, n, r):
    survivors = [graph.peel(1 << v).bit_count() for v in range(n)]
    return min(survivors), all(r * (n - count) >= n for count in survivors)


def topology_table():
    n,r=12,3
    uneven = GraphChecks(modules(11, 11) + ((0, 0),))
    require(singleton_statistics(uneven, n, r) == (1, False),
            "Nash must deter a singleton even when another causes a large collapse")
    out=[]
    for name,rows in (("Global cycle",cycle(n)),("4-cycles",modules(n,4,False)),
                      ("4-cliques",modules(n,4)),("6-cliques",modules(n,6)),
                      ("Complete",modules(n,n))):
        g=GraphChecks(rows)
        count=0
        violates=False
        for d,s in assignments(n):
            count+=1
            if d and r*(d|s).bit_count()*(n-g.peel(d,s).bit_count())<n*d.bit_count():
                violates=True
        worst, nash = singleton_statistics(g, n, r)
        out.append({"name":name,"worst_survival":worst,"Nash":nash,
                    "TU":not violates,"assignments_examined":count,
                    "edges":sum(row.bit_count() for row,_ in rows)})
    require([x["TU"] for x in out]==[False,False,True,True,True],"topology TU")
    return {"N":n,"r":r,"Nash_survival_upper_bound":8,"rows":out}


def figures(hybrid,topology):
    def frame(title,desc,parts):
        return ('<svg xmlns="http://www.w3.org/2000/svg" width="800" height="355" '
                'viewBox="0 0 800 355" role="img"><title>'+title+'</title><desc>'+desc
                +'</desc><rect width="800" height="355" fill="white"/>'
                +'<g font-family="sans-serif" font-size="15" fill="#182630">'
                +f'<text x="30" y="38" font-size="21" font-weight="bold">{title}</text>'
                +"".join(parts)+'</g></svg>\n')
    tags=['<text x="30" y="75">Designated cycle size t (the on-path number of cooperators)</text>']
    for t in range(1,13):
        tags.append(f'<text x="{142+48*t}" y="108" text-anchor="middle">{t}</text>')
    for j,row in enumerate(hybrid["pure_constant_unilateral_deviations"]):
        y=126+40*j
        tags.append(f'<text x="35" y="{y+19}">r = {row["r"]}</text>')
        for t,yes in enumerate(row["is_nash_for_t_1_to_12"],1):
            color="#126453" if yes else "#e3e8eb"
            tags.append(f'<rect x="{124+48*t}" y="{y}" width="36" height="26" fill="{color}"/>')
    tags+=['<rect x="35" y="306" width="21" height="17" fill="#126453"/>',
           '<text x="65" y="320">Hybrid profile is Nash</text>',
           '<rect x="280" y="306" width="21" height="17" fill="#e3e8eb"/>',
           '<text x="310" y="320">A unilateral deviation improves payoff</text>']
    f1=frame("Nash status of a designated hybrid profile (N = 12)",
             "All t cycle members cooperate in every column. Color shows incentive stability.",tags)
    tags=['<text x="30" y="73">Worst-case surviving cooperators after one unconditional defection</text>',
          '<text x="618" y="104">TU stable</text>']
    for j,row in enumerate(topology["rows"]):
        y=120+36*j
        tags.append(f'<text x="32" y="{y+15}">{row["name"]}</text>')
        tags.append(f'<rect x="185" y="{y}" width="{42*row["worst_survival"]}" height="20" fill="#215d76"/>')
        tags.append(f'<text x="{193+42*row["worst_survival"]}" y="{y+15}">{row["worst_survival"]}</text>')
        tags.append(f'<text x="638" y="{y+15}">{"yes" if row["TU"] else "no"}</text>')
    nash_count = sum(row["Nash"] for row in topology["rows"])
    bound = topology["Nash_survival_upper_bound"]
    tags.append(f'<text x="30" y="330">{nash_count} of {len(topology["rows"])} profiles are Nash. '
                f'The Nash survival upper bound is {bound}.</text>')
    f2=frame(f'Unanimity topologies at N = {topology["N"]} and r = {topology["r"]}', 
             "Three disjoint four-vertex cliques attain eight survivors and transferable-utility stability.",tags)
    return {"figures/fig1_phase_transition.svg":f1,"figures/fig2_resilience_pareto.svg":f2}


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--write",action="store_true",help="regenerate the report, example certificate and figures")
    mode.add_argument("--replay", type=Path, metavar="FILE", help="check a JSON certificate on its supplied profile")
    args=parser.parse_args()
    if args.replay:
        _, _, budget, lines, cost = load_certificate(args.replay)
        print(f"Accepted {len(lines)} lines at tree cost {cost} within budget {budget}")
        return
    report={"scope":"Finite Python checks. Operational positives replay primitive NPf transcripts. "
                    "Negatives use exhaustive bounded search for budgets 0..10, the conclusion-size lower bound "
                    "or NPf soundness. Remaining branches are overapproximated. No Lean kernel is run in Python."}
    report["primitive_certificates"],example=primitive_checks()
    for name,suite in (("operational",operational_suite),("small_games",small_games),
                       ("extremal",extremal_suite),("threshold_games",tpg_games),
                       ("mixed_deviation",mixed_case),("hybrid",hybrid_table),("topologies",topology_table)):
        report[name]=suite()
        print(f"{name} passed",flush=True)
    outputs=figures(report["hybrid"],report["topologies"])
    outputs["code/verification_report.json"]=encode(report)
    outputs["code/example_npf_certificate.json"]=encode(example)
    for rel,contents in outputs.items():
        path=ROOT/rel
        if args.write:
            with path.open("w",encoding="utf-8",newline="\n") as file:
                file.write(contents)
        else:
            require(path.read_text(encoding="utf-8")==contents,f"generated artifact differs: {rel}")
    print(f"{len(outputs)} generated artifacts {'written' if args.write else 'verified'}")


if __name__=="__main__":
    main()
