"""Planarity certificate for the endpoint-forcing gadget F52.

Obligation (1) of the planar B2-CPG reduction: show that

  H13 = octahedron (K_{2,2,2}) with a degree-three vertex inserted into each of
        the seven triangular faces other than 012,
  F52 = four vertex-disjoint copies of H13 whose roots (vertex 0 of each copy)
        are joined in an induced four-cycle,

are planar, and that F52 admits a planar embedding with the attachment root on
the outer face.  Sun, Xu and Yang (arXiv:2610.05838v1, Lemma 2.2) require the
attachment root to lie on the outer face of the attached copy; neither that
paper nor Champseix, Galby, Munaro and Ries (DAM 290 (2021) 17-35) verifies the
corresponding claim for its own gadget, so it is discharged here.

Certificates produced:

  * for H13, an exact straight-line drawing over Rationals together with an
    exhaustive check that no two non-incident edges cross and no vertex lies on
    a non-incident edge, PLUS the rotation system induced by that drawing;
  * for F52, the spliced rotation system obtained by inserting the root
    four-cycle darts into the corner of the empty face 012 of each copy,
    verified to be symmetric, connected, simple, and genus 0 via Euler's
    formula V - E + F = 2.

Only the standard library is used.  Exact arithmetic throughout: coordinates
are Fractions, so the crossing tests are exact and no tolerance is involved.
"""

from fractions import Fraction as Q
from itertools import combinations

# --------------------------------------------------------------------------
# H13
# --------------------------------------------------------------------------

OCTA_EDGES = [
    (0, 1), (0, 2), (0, 3), (0, 5),
    (1, 2), (1, 3), (1, 4),
    (2, 4), (2, 5),
    (3, 4), (3, 5),
    (4, 5),
]

# Vertex inserted into each face, as recorded in Appendix A of the paper.
FACE_VERTEX = {
    6: (0, 1, 3),
    7: (0, 2, 5),
    8: (0, 3, 5),
    9: (1, 2, 4),
    10: (1, 3, 4),
    11: (2, 4, 5),
    12: (3, 4, 5),
}

EMPTY_FACE = (0, 1, 2)   # left without an inserted vertex; carries the root
ROOT = 0


def octahedron_faces():
    """The eight faces of K_{2,2,2}, as one vertex from each antipodal pair."""
    parts = [(0, 4), (1, 5), (2, 3)]
    faces = []
    for a in parts[0]:
        for b in parts[1]:
            for c in parts[2]:
                faces.append(tuple(sorted((a, b, c))))
    return sorted(faces)


def build_h13():
    """Return (vertices, edges) of H13 and check the structure against Appendix A."""
    faces = octahedron_faces()
    edges = set(tuple(sorted(e)) for e in OCTA_EDGES)

    # Every face must be a triangle of the octahedron.
    for f in faces:
        for u, v in combinations(f, 2):
            assert tuple(sorted((u, v))) in edges, (f, u, v)

    # The inserted vertices must occupy exactly the seven faces other than 012.
    occupied = sorted(tuple(sorted(f)) for f in FACE_VERTEX.values())
    expected = sorted(f for f in faces if f != EMPTY_FACE)
    assert occupied == expected, (occupied, expected)
    assert EMPTY_FACE in faces

    for new, face in FACE_VERTEX.items():
        for v in face:
            edges.add(tuple(sorted((new, v))))

    vertices = list(range(13))
    return vertices, sorted(edges)


# --------------------------------------------------------------------------
# Straight-line drawing of H13
# --------------------------------------------------------------------------

def h13_coords():
    """A straight-line drawing of H13 with the triangle 012 as the outer face.

    The octahedron is drawn as the outer triangle 012 together with the inner
    triangle 345 of antipodes: 4 is opposite 0, 5 is opposite 1, 3 is opposite
    2, so 4 is placed away from 0, and so on.  Each inserted vertex goes at the
    centroid of its own face, which lies strictly inside that face.
    """
    pos = {
        0: (Q(0), Q(6)),
        1: (Q(-6), Q(-4)),
        2: (Q(6), Q(-4)),
        3: (Q(-2), Q(1)),
        5: (Q(2), Q(1)),
        4: (Q(0), Q(-2)),
    }
    for new, face in FACE_VERTEX.items():
        xs = sum((pos[v][0] for v in face), Q(0))
        ys = sum((pos[v][1] for v in face), Q(0))
        pos[new] = (xs / 3, ys / 3)
    return pos


# --------------------------------------------------------------------------
# Exact geometric predicates
# --------------------------------------------------------------------------

def orient(a, b, c):
    """Sign of the cross product (b-a) x (c-a).  Exact over Fractions."""
    val = (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])
    return (val > 0) - (val < 0)


def on_segment(a, b, p):
    """True if p lies on the closed segment ab (assuming p is collinear)."""
    return (min(a[0], b[0]) <= p[0] <= max(a[0], b[0])
            and min(a[1], b[1]) <= p[1] <= max(a[1], b[1]))


def segments_properly_cross(p1, p2, p3, p4):
    """True if segments p1p2 and p3p4 share any point."""
    d1 = orient(p3, p4, p1)
    d2 = orient(p3, p4, p2)
    d3 = orient(p1, p2, p3)
    d4 = orient(p1, p2, p4)
    if ((d1 > 0 and d2 < 0) or (d1 < 0 and d2 > 0)) and \
       ((d3 > 0 and d4 < 0) or (d3 < 0 and d4 > 0)):
        return True
    # Collinear overlap.
    if d1 == 0 and on_segment(p3, p4, p1):
        return True
    if d2 == 0 and on_segment(p3, p4, p2):
        return True
    if d3 == 0 and on_segment(p1, p2, p3):
        return True
    if d4 == 0 and on_segment(p1, p2, p4):
        return True
    return False


def check_straight_line_planar(edges, pos):
    """Exhaustively verify a straight-line drawing has no crossings.

    Checks every pair of non-incident edges for intersection, and every
    vertex against every non-incident edge.  Returns the number of pairs
    tested so the coverage is visible.
    """
    pairs = 0
    for e, f in combinations(edges, 2):
        if set(e) & set(f):
            continue                      # incident edges meet only at the shared end
        pairs += 1
        if segments_properly_cross(pos[e[0]], pos[e[1]], pos[f[0]], pos[f[1]]):
            raise AssertionError(f"edges {e} and {f} cross")
    incidences = 0
    for v in pos:
        for e in edges:
            if v in e:
                continue
            incidences += 1
            a, b, p = pos[e[0]], pos[e[1]], pos[v]
            if orient(a, b, p) == 0 and on_segment(a, b, p):
                raise AssertionError(f"vertex {v} lies on edge {e}")
    return pairs, incidences


# --------------------------------------------------------------------------
# Rotation systems and face tracing
# --------------------------------------------------------------------------

def rotation_from_coords(edges, pos):
    """Counterclockwise rotation system induced by a straight-line drawing.

    Neighbours are sorted by angle without floating point, using a half-plane
    key plus an exact cross-product comparison.
    """
    import functools

    adj = {v: [] for v in pos}
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)

    def half(d):
        # 0 for the upper half-plane (including the positive x axis), 1 otherwise.
        if d[1] > 0 or (d[1] == 0 and d[0] > 0):
            return 0
        return 1

    def rot_for(v):
        def key_cmp(a, b):
            da = (pos[a][0] - pos[v][0], pos[a][1] - pos[v][1])
            db = (pos[b][0] - pos[v][0], pos[b][1] - pos[v][1])
            ha, hb = half(da), half(db)
            if ha != hb:
                return -1 if ha < hb else 1
            cross = da[0] * db[1] - da[1] * db[0]
            if cross > 0:
                return -1
            if cross < 0:
                return 1
            return 0
        return sorted(adj[v], key=functools.cmp_to_key(key_cmp))

    return {v: rot_for(v) for v in pos}


def trace_faces(rot):
    """Trace all faces of a rotation system.

    Darts are ordered pairs.  The successor of the dart (u, v) within a face is
    (v, w), where w follows u in the rotation at v.  With counterclockwise
    rotations this enumerates the faces of the embedding.
    """
    index = {v: {u: i for i, u in enumerate(order)} for v, order in rot.items()}
    darts = {(u, v) for v, order in rot.items() for u in order}
    unvisited = set(darts)
    faces = []
    while unvisited:
        start = next(iter(unvisited))
        face = []
        dart = start
        while True:
            unvisited.discard(dart)
            face.append(dart)
            u, v = dart
            order = rot[v]
            nxt = order[(index[v][u] + 1) % len(order)]
            dart = (v, nxt)
            if dart == start:
                break
        faces.append(face)
    return faces


def check_connected_and_valid_rotation(name, vertices, edges, rot):
    """Verify that `rot` is a valid symmetric rotation system for the connected
    simple graph (vertices, edges), so V - E + F = 2 implies a genus-0 sphere
    embedding."""
    vset = set(vertices)
    assert set(rot.keys()) == vset, f"{name}: rotation keys mismatch vertices"
    adj = {v: set() for v in vertices}
    for u, v in edges:
        assert u != v, f"{name}: self-loop at {u}"
        adj[u].add(v)
        adj[v].add(u)
    for v, order in rot.items():
        assert len(order) == len(set(order)), f"{name}: duplicate neighbor in rot[{v}]"
        assert set(order) == adj[v], f"{name}: rot[{v}] does not match adjacency"
    # BFS connectivity check
    start = vertices[0]
    seen = {start}
    queue = [start]
    while queue:
        cur = queue.pop()
        for nxt in adj[cur]:
            if nxt not in seen:
                seen.add(nxt)
                queue.append(nxt)
    assert len(seen) == len(vertices), f"{name}: graph is not connected ({len(seen)}/{len(vertices)})"


def euler_report(name, vertices, edges, rot):
    check_connected_and_valid_rotation(name, vertices, edges, rot)
    faces = trace_faces(rot)
    V, E, F = len(vertices), len(edges), len(faces)
    chi = V - E + F
    genus2 = 2 - chi
    print(f"  {name}: V={V} E={E} F={F}  V-E+F={chi}  genus={genus2 // 2}  (connected, valid rotation)")
    assert chi == 2, f"{name} is not embedded in the sphere: V-E+F={chi}"
    return faces


def face_vertex_sets(faces):
    return [tuple(u for u, _ in face) for face in faces]


# --------------------------------------------------------------------------
# F52
# --------------------------------------------------------------------------

def build_f52(h13_vertices, h13_edges, h13_rot):
    """Four copies of H13 with the roots joined in a four-cycle.

    Copy i uses labels (i, v).  The rotation at the root of each copy is
    extended by inserting the two four-cycle darts into the corner of the face
    012, which is the face left empty by construction.  Inserting both new
    darts inside one face of the copy is what keeps the result planar and what
    leaves the four roots together on a common face.
    """
    vertices = [(i, v) for i in range(4) for v in h13_vertices]
    edges = [((i, u), (i, v)) for i in range(4) for u, v in h13_edges]

    roots = [(i, ROOT) for i in range(4)]
    cycle = [(roots[i], roots[(i + 1) % 4]) for i in range(4)]
    edges.extend(cycle)

    rot = {(i, v): [(i, u) for u in h13_rot[v]] for i in range(4) for v in h13_vertices}

    # At the root, locate the corner of the empty face 012 and splice the two
    # four-cycle neighbours into it.
    for i in range(4):
        r = (i, ROOT)
        order = rot[r]
        a, b = (i, 1), (i, 2)
        ia, ib = order.index(a), order.index(b)
        # The two darts bounding the empty face at the root are consecutive in
        # the rotation; insert between them.
        assert (ia + 1) % len(order) == ib or (ib + 1) % len(order) == ia, \
            "the empty face does not form a corner at the root"
        cut = (max(ia, ib) if abs(ia - ib) == 1 else len(order))
        prev_root = ((i - 1) % 4, ROOT)
        next_root = ((i + 1) % 4, ROOT)
        rot[r] = order[:cut] + [prev_root, next_root] + order[cut:]

    return vertices, edges, rot, roots, cycle


def normalise_edges(edges):
    return sorted(tuple(sorted(e, key=repr)) for e in edges)


# --------------------------------------------------------------------------
# Main
# --------------------------------------------------------------------------

def main():
    print("H13")
    h13_vertices, h13_edges = build_h13()
    pos = h13_coords()
    pairs, incid = check_straight_line_planar(h13_edges, pos)
    print(f"  straight-line drawing: no crossings "
          f"({pairs} non-incident edge pairs, {incid} vertex-edge tests)")

    deg = {v: 0 for v in h13_vertices}
    for u, v in h13_edges:
        deg[u] += 1
        deg[v] += 1
    print(f"  |V|={len(h13_vertices)} |E|={len(h13_edges)}")
    print(f"  degree of root {ROOT}: {deg[ROOT]}")
    print(f"  degrees: {sorted(deg.items())}")
    print(f"  max degree: {max(deg.values())}")
    assert len(h13_vertices) == 13 and len(h13_edges) == 33
    assert deg[ROOT] == 7
    assert sorted(deg[v] for v in FACE_VERTEX) == [3] * 7

    h13_rot = rotation_from_coords(h13_edges, pos)
    h13_faces = euler_report("H13", h13_vertices, h13_edges, h13_rot)

    sets = face_vertex_sets(h13_faces)
    empty = [f for f in sets if sorted(f) == sorted(EMPTY_FACE)]
    print(f"  triangle 012 is a face: {bool(empty)}  (as traced: {empty})")
    assert empty, "the triangle 012 is not a face of the embedding"
    tri = sum(1 for f in sets if len(f) == 3)
    print(f"  all {len(sets)} faces are triangles: {tri == len(sets)}")

    print("\nF52")
    vertices, edges, rot, roots, cycle = build_f52(h13_vertices, h13_edges, h13_rot)
    print(f"  |V|={len(vertices)} |E|={len(edges)}")
    assert len(vertices) == 52 and len(edges) == 136

    edge_set = set(normalise_edges(edges))
    assert len(edge_set) == 136, "parallel edges present"

    faces = euler_report("F52", vertices, edges, rot)

    # The four-cycle must be induced: no chords between opposite roots.
    chords = [(roots[0], roots[2]), (roots[1], roots[3])]
    present = [c for c in chords if tuple(sorted(c, key=repr)) in edge_set]
    print(f"  root four-cycle is induced: {not present}")
    assert not present

    # The four roots must share a face, which can then be chosen as the outer face.
    sets = face_vertex_sets(faces)
    shared = [f for f in sets if all(r in f for r in roots)]
    print(f"  a face carrying all four roots: {shared}")
    assert shared, "the four roots do not lie on a common face"
    print(f"  attachment root {roots[0]} lies on that face: "
          f"{roots[0] in shared[0]}")

    deg = {v: 0 for v in vertices}
    for u, v in edges:
        deg[u] += 1
        deg[v] += 1
    print(f"  max degree of F52: {max(deg.values())}")
    print(f"  degree of attachment root: {deg[roots[0]]}")
    print(f"  with the bridge edge to the core: {deg[roots[0]] + 1}")
    assert deg[roots[0]] == 9
    assert max(deg.values()) == 9

    print("\nAll checks passed.")
    print("F52 is planar, the four roots lie on a common face, and that face "
          "may be taken as the outer face, so the attachment root is on the "
          "outer face. Attaching the bridge edge brings its degree to 10.")


if __name__ == "__main__":
    main()
