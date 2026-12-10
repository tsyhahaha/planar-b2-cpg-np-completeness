"""Cross-check the independent Python model of F52 against the Lean sources.

The Python scripts in this directory rebuild F52 from the prose description in
the paper: the octahedron K_{2,2,2}, a degree-three vertex inserted into
each of the seven triangular faces other than 012, four copies, roots joined in
an induced four-cycle.  The Lean development instead carries explicit literals.

If the prose, the Python model and the Lean literals all agree, a transcription
error in any one of them is unlikely to have survived.  That is the point of
this file: it is an agreement check between independently written artefacts, not
a proof of anything.

Nothing here verifies a Lean proof.  Running Lean is a separate step; see
the reproduction commands in README.md.

The Lean literals are parsed out of the sources rather than retyped, so this
script fails loudly if the sources change.

Standard library only.
"""

import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
LEAN = HERE.parent / "lean"
sys.path.insert(0, str(HERE))

from f52_certificate import build_f52, H13_PATHS, EXPOSED, path_points  # noqa: E402
from f52_planarity import build_h13  # noqa: E402


def read(name):
    return (LEAN / name).read_text()


def parse_pairs(text):
    return [(int(a), int(b)) for a, b in re.findall(r"\((\d+),\s*(\d+)\)", text)]


def parse_edge_list(source, decl):
    m = re.search(rf"def {decl} : List \(Nat × Nat\) := \[(.*?)\]\n", source, re.S)
    assert m, f"could not locate {decl}"
    return set(parse_pairs(m.group(1)))


def parse_path_list(source, decl):
    """Parse `def <decl> : List Path := [ [ (x,y), ... ], ... ]`."""
    m = re.search(rf"def {decl} : List Path := \[(.*?)\n\]", source, re.S)
    assert m, f"could not locate {decl}"
    paths = []
    for block in re.findall(r"\[((?:\s*\(-?\d+,\s*-?\d+\),?)+)\s*\]", m.group(1)):
        pts = [(int(a), int(b))
               for a, b in re.findall(r"\((-?\d+),\s*(-?\d+)\)", block)]
        paths.append(pts)
    return paths


def check(label, ok):
    print(f"  {'ok  ' if ok else 'FAIL'}  {label}")
    return ok


def main():
    cert = read("CoordinateCertificate.lean")
    failures = 0

    print("F52 edge set: Python model vs Lean `gadgetEdges`")
    lean_edges = parse_edge_list(cert, "gadgetEdges")
    _, mine_raw = build_f52()
    mine = set()
    for u, v in mine_raw:
        a, b = 13 * u[0] + u[1], 13 * v[0] + v[1]
        mine.add((min(a, b), max(a, b)))
    failures += not check(f"both have 136 edges",
                          len(lean_edges) == 136 == len(mine))
    failures += not check("edge sets identical under copy i vertex v -> 13i+v",
                          lean_edges == mine)
    if lean_edges != mine:
        print(f"      only in Lean  : {sorted(lean_edges - mine)[:10]}")
        print(f"      only in Python: {sorted(mine - lean_edges)[:10]}")

    roots = [0, 13, 26, 39]
    cyc = sorted(e for e in lean_edges if e[0] in roots and e[1] in roots)
    failures += not check(f"root four-cycle is {cyc}",
                          cyc == [(0, 13), (0, 39), (13, 26), (26, 39)])
    failures += not check("no chord between opposite roots",
                          (0, 26) not in lean_edges and (13, 39) not in lean_edges)

    print("\nH13 edge set: Python model vs the first block of `gadgetEdges`")
    _, h13 = build_h13()
    block = {e for e in lean_edges if e[0] < 13 and e[1] < 13}
    failures += not check("33 edges on vertices 0..12, identical",
                          block == set(h13) and len(block) == 33)

    print("\nH13 degrees: Python model vs Lean `base_combinatorics`")
    m = re.search(r"\(List\.range 13\)\.map \(degree baseEdges\) = \[([0-9,\s]+)\]",
                  cert)
    assert m, "could not locate the base degree literal"
    lean_deg = [int(x) for x in m.group(1).split(",")]
    deg = [0] * 13
    for u, v in h13:
        deg[u] += 1
        deg[v] += 1
    failures += not check(f"degrees {lean_deg}", lean_deg == deg)
    failures += not check("root degree 7, max degree 8",
                          deg[0] == 7 and max(deg) == 8)

    print("\nCoordinates: Python Appendix-A transcription vs Lean `basePaths` and `gadgetPaths`")
    base_paths = parse_path_list(cert, "basePaths")
    failures += not check("13 paths in Lean basePaths", len(base_paths) == 13)
    if len(base_paths) == 13:
        same = all(base_paths[v] == H13_PATHS[v] for v in range(13))
        failures += not check("all 13 base coordinate sequences identical", same)
        if not same:
            for v in range(13):
                if base_paths[v] != H13_PATHS[v]:
                    print(f"      path {v}: Lean {base_paths[v]}")
                    print(f"               ours {H13_PATHS[v]}")
    gadget_paths = parse_path_list(cert, "gadgetPaths")
    mine_paths, _ = build_f52()
    failures += not check("52 paths in Lean gadgetPaths", len(gadget_paths) == 52)
    if len(gadget_paths) == 52:
        same_full = all(gadget_paths[13 * r + v] == mine_paths[(r, v)]
                        for r in range(4) for v in range(13))
        failures += not check("all 52 F52 coordinate sequences identical", same_full)

    print("\nExposed point: Python choice vs Lean `gadget_exposed_point`")
    m = re.search(r"exposedPoint gadgetPaths 0 \((-?\d+),\s*(-?\d+)\)", cert)
    assert m, "could not locate the exposed-point literal"
    lean_p = (int(m.group(1)), int(m.group(2)))
    failures += not check(f"both use p = {lean_p} on path 0", lean_p == EXPOSED)

    print("\nLean's own declared counts")
    m = re.search(r"gadgetEdges\.length = (\d+) ∧ degree gadgetEdges 0 = (\d+)", cert)
    assert m, "could not locate gadget_combinatorics"
    print(f"  Lean asserts |E| = {m.group(1)}, root degree = {m.group(2)}")
    failures += not check("matches the Python model",
                          int(m.group(1)) == 136 and int(m.group(2)) == 9)

    print()
    if failures:
        print(f"{failures} check(s) FAILED")
        return 1
    print("All agreement checks passed.")
    print("This establishes agreement between three independently written")
    print("artefacts. It does not verify any Lean proof and does not establish")
    print("the theorem.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
