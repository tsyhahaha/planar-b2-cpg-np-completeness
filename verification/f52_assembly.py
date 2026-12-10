"""Degree and size accounting for G(phi) with F52 as the end-eating gadget.

Obligation (5) of the planar B2-CPG reduction, arithmetic part.  The core is
the one from Champseix, Galby, Munaro and Ries (DAM 290 (2021) 17-35): the
variable gadget is the wheel W4, the clause gadget is the friendship graph F3,
connectors are seven-vertex paths bridging a variable terminal to a clause
terminal, and a two-literal clause gets a false terminator on its spare
terminal.  A copy of F52 is attached by one edge at every vertex of S(phi).

This script builds G(phi) explicitly for concrete instances and checks:

  * the vertex and edge counts against the closed formulas;
  * the maximum degree, and exactly where it is attained;
  * that |E| <= 3|V| - 6, which planarity requires;
  * that the four-cycle of each attached copy stays induced and that no core
    vertex other than the designated one touches a copy.

Degrees are the reason the bound is 10 rather than the 11 of the one-bend case:
the root of H13 has degree 7, the root four-cycle brings it to 9, and the
bridge to the core brings it to 10.

Standard library only.
"""

from itertools import combinations

OCTA_EDGES = [(0, 1), (0, 2), (0, 3), (0, 5), (1, 2), (1, 3), (1, 4),
              (2, 4), (2, 5), (3, 4), (3, 5), (4, 5)]
FACE_VERTEX = {6: (0, 1, 3), 7: (0, 2, 5), 8: (0, 3, 5), 9: (1, 2, 4),
               10: (1, 3, 4), 11: (2, 4, 5), 12: (3, 4, 5)}
ROOT = 0


def h13_edges():
    edges = set()
    for u, v in OCTA_EDGES:
        edges.add((u, v) if u < v else (v, u))
    for new, face in FACE_VERTEX.items():
        for v in face:
            edges.add((v, new))
    return sorted(edges)


# --------------------------------------------------------------------------
# Instance checking
# --------------------------------------------------------------------------

def check_instance(clauses):
    """Planar Exactly 3-Bounded 3-SAT shape, minus the planarity condition.

    Each clause has two or three literals on distinct variables, and each
    variable occurs in exactly three clauses with mixed polarities ({p, n} =
    {1, 2}, as in Dahlhaus et al. 1994).  Planarity of the incidence graph is a
    property of the input and does not affect degrees or sizes, so it is not
    checked here.
    """
    occ = {}
    for ci, cl in enumerate(clauses):
        assert 2 <= len(cl) <= 3, f"clause {ci} has {len(cl)} literals"
        seen = set()
        for var, pol in cl:
            assert var not in seen, f"clause {ci} repeats variable {var}"
            seen.add(var)
            occ.setdefault(var, []).append((ci, pol))
    for var, os in occ.items():
        assert len(os) == 3, f"variable {var} occurs {len(os)} times, not 3"
        pos = sum(1 for _, p in os if p)
        neg = len(os) - pos
        assert pos <= 2 and neg <= 2, \
            f"variable {var} has {pos} positive and {neg} negated occurrences"
    return occ


# --------------------------------------------------------------------------
# Core construction
# --------------------------------------------------------------------------

def build_core(clauses, occ):
    """The core graph, with the end-eater attachment set S(phi)."""
    V, E = set(), set()
    S = set()

    def add(u, v):
        E.add((u, v) if repr(u) <= repr(v) else (v, u))

    # Variable gadgets: wheel W4 on a,b,c,d plus hub e.
    ring = ["a", "b", "c", "d"]
    for x in occ:
        vs = {k: ("V", x, k) for k in ring + ["e"]}
        V.update(vs.values())
        for i in range(4):
            add(vs[ring[i]], vs[ring[(i + 1) % 4]])
        for k in ring:
            add(vs["e"], vs[k])
            S.add(vs[k])

    # Clause gadgets: friendship graph F3.
    for ci, cl in enumerate(clauses):
        o = ("C", ci, "o")
        V.add(o)
        for i in range(3):
            p, q = ("C", ci, f"p{i}"), ("C", ci, f"q{i}")
            V.update((p, q))
            add(o, p)
            add(o, q)
            add(p, q)
            S.update((p, q))

    # Terminal assignment. Positive occurrences take the positive terminals
    # (b,c) and (d,a); negated occurrences take the negative terminals (a,b)
    # and (c,d). No terminal is used twice.
    pos_terms = [("b", "c"), ("d", "a")]
    neg_terms = [("a", "b"), ("c", "d")]
    var_next = {x: {True: 0, False: 0} for x in occ}
    clause_next = {ci: 0 for ci in range(len(clauses))}

    for ci, cl in enumerate(clauses):
        for var, pol in cl:
            k = var_next[var][pol]
            var_next[var][pol] += 1
            terms = pos_terms if pol else neg_terms
            assert k < len(terms), f"variable {var} ran out of terminals"
            vt = [("V", var, s) for s in terms[k]]

            j = clause_next[ci]
            clause_next[ci] += 1
            ct = [("C", ci, f"p{j}"), ("C", ci, f"q{j}")]

            # Connector: t_xc -- t1..t5 -- t_cx.
            txc = ("L", var, ci, "txc")
            tcx = ("L", var, ci, "tcx")
            mids = [("L", var, ci, f"t{i}") for i in range(1, 6)]
            V.update([txc, tcx] + mids)
            for w in vt:
                add(txc, w)
            for w in ct:
                add(tcx, w)
            chain = [txc] + mids + [tcx]
            for u, w in zip(chain, chain[1:]):
                add(u, w)
            S.update(mids)

    # False terminators on the spare terminal of every two-literal clause.
    m2 = 0
    for ci, cl in enumerate(clauses):
        if len(cl) == 2:
            m2 += 1
            j = clause_next[ci]
            assert j == 2, f"clause {ci} has {j} used terminals"
            z = ("F", ci)
            V.add(z)
            for w in (("C", ci, "p2"), ("C", ci, "q2")):
                add(z, w)
            S.add(z)

    return V, E, S, m2


# --------------------------------------------------------------------------
# Attachment
# --------------------------------------------------------------------------

def attach_gadgets(V, E, S):
    """Attach one copy of F52 at each vertex of S by a single bridge edge."""
    V, E = set(V), set(E)
    base = h13_edges()
    roots = []

    def add(u, v):
        E.add((u, v) if repr(u) <= repr(v) else (v, u))

    for t in sorted(S, key=repr):
        copies = []
        for i in range(4):
            for w in range(13):
                V.add(("G", t, i, w))
            for u, w in base:
                add(("G", t, i, u), ("G", t, i, w))
            copies.append(("G", t, i, ROOT))
        for i in range(4):
            add(copies[i], copies[(i + 1) % 4])
        add(t, copies[0])
        roots.append((t, copies))

    return V, E, roots


# --------------------------------------------------------------------------
# Main
# --------------------------------------------------------------------------

INSTANCES = {
    # Two variables, three two-literal clauses.
    "n2": [[("x", True), ("y", True)],
           [("x", False), ("y", True)],
           [("x", True), ("y", False)]],
    # Three variables, three three-literal clauses.
    "n3": [[("x", True), ("y", True), ("z", True)],
           [("x", False), ("y", False), ("z", True)],
           [("x", True), ("y", False), ("z", False)]],
    # Four variables, mixed clause widths: 3n = 12 = 2*3 + 3*2.
    "n4": [[("x", True), ("y", True), ("z", True)],
           [("x", False), ("y", False), ("w", True)],
           [("z", False), ("w", False)],
           [("x", True), ("y", True)],
           [("z", True), ("w", True)]],
}


def report(name, clauses):
    occ = check_instance(clauses)
    n = len(occ)
    m = len(clauses)
    L = sum(len(cl) for cl in clauses)
    assert L == 3 * n, f"{L} occurrences but 3n = {3 * n}"

    V, E, S, m2 = build_core(clauses, occ)
    s = len(S)

    # Closed formulas from the paper, with L = 3n.
    exp_core_V = 5 * n + 7 * m + 7 * L + m2
    exp_core_E = 8 * n + 9 * m + 10 * L + 2 * m2
    exp_s = 4 * n + 6 * m + 5 * L + m2

    print(f"instance {name}: n={n} m={m} L={L} m2={m2}")
    print(f"  |S(phi)| = {s}   formula 4n+6m+5L+m2 = {exp_s}   "
          f"{'ok' if s == exp_s else 'MISMATCH'}")
    assert s == exp_s
    print(f"  core |V| = {len(V)}   formula 5n+7m+7L+m2 = {exp_core_V}   "
          f"{'ok' if len(V) == exp_core_V else 'MISMATCH'}")
    assert len(V) == exp_core_V
    print(f"  core |E| = {len(E)}   formula 8n+9m+10L+2m2 = {exp_core_E}   "
          f"{'ok' if len(E) == exp_core_E else 'MISMATCH'}")
    assert len(E) == exp_core_E

    GV, GE, roots = attach_gadgets(V, E, S)
    exp_V = exp_core_V + 52 * s
    exp_E = exp_core_E + 137 * s
    print(f"  G(phi) |V| = {len(GV)}   formula core+52s = {exp_V}   "
          f"{'ok' if len(GV) == exp_V else 'MISMATCH'}")
    print(f"  G(phi) |E| = {len(GE)}   formula core+137s = {exp_E}   "
          f"{'ok' if len(GE) == exp_E else 'MISMATCH'}")
    assert len(GV) == exp_V and len(GE) == exp_E

    deg = {v: 0 for v in GV}
    for u, v in GE:
        deg[u] += 1
        deg[v] += 1
    mx = max(deg.values())
    attaining = sorted({v[0] if isinstance(v, tuple) else v
                        for v in deg if deg[v] == mx}, key=repr)
    print(f"  max degree = {mx}, attained on vertex families {attaining}")
    assert mx == 10, f"max degree is {mx}, expected 10"

    # Where is 10 attained? Only on attachment roots.
    tens = [v for v in deg if deg[v] == 10]
    assert all(v[0] == "G" and v[2] == 0 and v[3] == ROOT for v in tens), \
        "degree 10 occurs outside the attachment roots"
    print(f"  all {len(tens)} degree-10 vertices are attachment roots "
          f"(one per element of S)")
    assert len(tens) == s

    core_max = max(deg[v] for v in V)
    print(f"  max degree among core vertices = {core_max}")

    dist = {}
    for d in deg.values():
        dist[d] = dist.get(d, 0) + 1
    print(f"  degree distribution = {dict(sorted(dist.items()))}")

    bound = 3 * len(GV) - 6
    print(f"  |E| = {len(GE)} <= 3|V|-6 = {bound}   "
          f"{'ok' if len(GE) <= bound else 'VIOLATED: not planar'}")
    assert len(GE) <= bound

    # The root four-cycles must stay induced after attachment.
    es = set(GE)
    for t, copies in roots:
        for i, j in [(0, 2), (1, 3)]:
            u, w = copies[i], copies[j]
            key = (u, w) if repr(u) <= repr(w) else (w, u)
            assert key not in es, f"chord in the four-cycle at {t}"
    print(f"  all {len(roots)} attached four-cycles remain induced")
    print()
    return n, m, m2, s, len(GV), len(GE)


def main():
    rows = []
    for name, clauses in INSTANCES.items():
        rows.append((name,) + report(name, clauses))

    print("summary")
    print(f"  {'inst':6} {'n':>3} {'m':>3} {'m2':>3} {'s':>4} {'|V|':>7} {'|E|':>7}")
    for name, n, m, m2, s, V, E in rows:
        print(f"  {name:6} {n:3} {m:3} {m2:3} {s:4} {V:7} {E:7}")

    print()
    print("With L = 3n the closed forms are")
    print("  s      = 19n + 6m + m2")
    print("  |V|    = 1014n + 319m + 53m2")
    print("  |E|    = 2641n + 831m + 139m2")
    print("and since 2m <= 3n = 2*m2 + 3*m3 gives m <= 3n/2 and m2 <= m,")
    print("both are O(n): the output is linear in the instance size.")

    for name, n, m, m2, s, V, E in rows:
        assert s == 19 * n + 6 * m + m2
        assert V == 1014 * n + 319 * m + 53 * m2
        assert E == 2641 * n + 831 * m + 139 * m2
    print("closed forms agree with every instance above.")


if __name__ == "__main__":
    main()
