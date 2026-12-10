"""Exact check of the two-bend coordinate certificate for F52.

Obligation (3) of the planar B2-CPG reduction, and the one Champseix, Galby,
Munaro and Ries flag as strictly stronger than "F2 is B2-CPG": the gadget must
admit a two-bend CPG representation that can be glued onto a prescribed free
endpoint of a core path without adding bends to the existing paths.

The certificate is Appendix A of the paper:

  * thirteen orthogonal grid paths realising H13;
  * the rule  R(x, y) = (-y, x),  copy r  =  R^r (x, y - 48) + t_r,  with the
    first endpoint of the root path replaced by q_r, which lengthens the
    initial segment without adding a bend.

Everything is exact.  Two axis-parallel segments with integer endpoints meet in
a set of grid points or not at all, so representing each path by its set of
grid points loses no information: it decides contact, interior disjointness and
simplicity exactly, with no tolerance and no sampling.

Checks performed, for H13 and then for all 52 paths of F52:

  1. every segment is axis-parallel and non-degenerate;
  2. consecutive segments alternate direction, so the bend count is honest;
  3. at most two bends per path, i.e. at most three segments;
  4. each path is non-trivial and simple (no repeated grid point);
  5. interiors of distinct paths are pairwise disjoint;
  6. the contact graph is exactly the intended graph, both edges and non-edges;
  7. the designated point p on the root path is an exposed interior point:
     interior to a straight segment, not a bend, on no other path, and with a
     perpendicular open ray meeting no path at all;
  8. attaching a core path at p adds no bend to any path of the gadget.
"""

from itertools import combinations

# --------------------------------------------------------------------------
# Appendix A: the thirteen paths of H13
# --------------------------------------------------------------------------

H13_PATHS = {
    0:  [(0, 48), (3, 48), (3, 4), (4, 4)],
    1:  [(50, 4), (50, 50), (3, 50), (3, 48)],
    2:  [(3, 48), (5, 48), (5, 4), (49, 4)],
    3:  [(50, 4), (50, 0), (2, 0), (2, 48)],
    4:  [(50, 4), (49, 4), (49, 2), (4, 2)],
    5:  [(5, 4), (4, 4), (4, 2), (2, 2)],
    6:  [(4, 50), (4, 51), (2, 51), (2, 48)],
    7:  [(5, 5), (4, 5), (4, 4)],
    8:  [(1, 48), (1, 2), (2, 2)],
    9:  [(3, 49), (49, 49), (49, 4)],
    10: [(51, 7), (51, 4), (50, 4)],
    11: [(49, 3), (5, 3), (5, 4)],
    12: [(50, 1), (4, 1), (4, 2)],
}

# Copy placement, Appendix A.
T = {0: (265, 0), 1: (-212, 265), 2: (-477, -212), 3: (0, -477)}
QR = {0: (-212, 0), 1: (-212, -212), 2: (0, -212), 3: (0, 0)}

ROOT = 0
EXPOSED = (106, 0)          # the point p on the root path of copy 0
RAY = (0, 1)                # upward open ray

# H13's edges, rebuilt here so the two scripts stay independent.
OCTA_EDGES = [(0, 1), (0, 2), (0, 3), (0, 5), (1, 2), (1, 3), (1, 4),
              (2, 4), (2, 5), (3, 4), (3, 5), (4, 5)]
FACE_VERTEX = {6: (0, 1, 3), 7: (0, 2, 5), 8: (0, 3, 5), 9: (1, 2, 4),
               10: (1, 3, 4), 11: (2, 4, 5), 12: (3, 4, 5)}


def canon(u, v):
    """Canonical edge key. Sorting by repr works for ints and for (copy, vertex)
    pairs alike, so the same convention is used everywhere in this file."""
    return tuple(sorted((u, v), key=repr))


def h13_edges():
    edges = set(canon(*e) for e in OCTA_EDGES)
    for new, face in FACE_VERTEX.items():
        for v in face:
            edges.add(canon(new, v))
    return edges


# --------------------------------------------------------------------------
# Geometry of orthogonal integer paths
# --------------------------------------------------------------------------

def segment_points(a, b):
    """All grid points of the closed axis-parallel segment ab, in order."""
    (x1, y1), (x2, y2) = a, b
    if x1 == x2:
        step = 1 if y2 > y1 else -1
        return [(x1, y) for y in range(y1, y2 + step, step)]
    if y1 == y2:
        step = 1 if x2 > x1 else -1
        return [(x, y1) for x in range(x1, x2 + step, step)]
    raise AssertionError(f"segment {a}-{b} is not axis-parallel")


def path_points(vertices):
    """Grid points of a polyline, in order, without duplicating the joints."""
    pts = []
    for a, b in zip(vertices, vertices[1:]):
        seg = segment_points(a, b)
        if pts:
            assert pts[-1] == seg[0], f"polyline is broken at {a}"
            pts.extend(seg[1:])
        else:
            pts.extend(seg)
    return pts


def direction(a, b):
    if a[0] == b[0]:
        return "V"
    if a[1] == b[1]:
        return "H"
    raise AssertionError(f"segment {a}-{b} is not axis-parallel")


def check_shape(name, vertices):
    """Items 1-4: axis-parallel, honest bends, at most two bends, simple."""
    assert len(vertices) >= 2, f"{name} is trivial"
    dirs = []
    for a, b in zip(vertices, vertices[1:]):
        assert a != b, f"{name} has a degenerate segment at {a}"
        dirs.append(direction(a, b))
    for d1, d2 in zip(dirs, dirs[1:]):
        assert d1 != d2, f"{name} has two consecutive {d1} segments: not a real bend"
    bends = len(dirs) - 1
    assert bends <= 2, f"{name} has {bends} bends"
    pts = path_points(vertices)
    assert len(pts) == len(set(pts)), f"{name} is not simple"
    return bends, pts


def analyse(paths, name):
    """Run the shape checks and return point sets, interiors and bend counts."""
    pts, interior, bends, bendpoints = {}, {}, {}, {}
    for v, poly in paths.items():
        b, p = check_shape(f"{name} path {v}", poly)
        pts[v] = set(p)
        interior[v] = set(p) - {p[0], p[-1]}
        bends[v] = b
        bendpoints[v] = set(poly[1:-1])
    return pts, interior, bends, bendpoints


def check_representation(paths, edges, name):
    """Items 1-6: a full CPG representation check against an intended graph.

    Checks both grid-point interior disjointness and incident grid-direction
    (unit grid-edge) disjointness at every grid point, so collinear overlaps
    including length-1 segments are rejected.
    """
    pts, interior, bends, bendpoints = analyse(paths, name)

    # Direction / unit-grid-edge disjointness across all paths.
    used_dirs = {}
    for v, poly in paths.items():
        seq = path_points(poly)
        for a, b in zip(seq, seq[1:]):
            d_ab = (b[0] - a[0], b[1] - a[1])
            d_ba = (a[0] - b[0], a[1] - b[1])
            for pt, d in ((a, d_ab), (b, d_ba)):
                if (pt, d) in used_dirs:
                    other = used_dirs[(pt, d)]
                    raise AssertionError(
                        f"{name}: direction collision at {pt} dir {d} between {other} and {v}"
                    )
                used_dirs[(pt, d)] = v

    for u, v in combinations(sorted(paths, key=repr), 2):
        shared = pts[u] & pts[v]
        touching = bool(shared)
        want = canon(u, v) in edges
        if touching != want:
            kind = "unwanted contact" if touching else "missing contact"
            raise AssertionError(f"{name}: {kind} between {u} and {v} at {sorted(shared)[:4]}")
        bad = interior[u] & interior[v]
        if bad:
            raise AssertionError(
                f"{name}: interiors of {u} and {v} meet at {sorted(bad)[:4]}")
    return pts, interior, bends, bendpoints


# --------------------------------------------------------------------------
# Copy transform
# --------------------------------------------------------------------------

def rot(p, times):
    x, y = p
    for _ in range(times % 4):
        x, y = -y, x
    return (x, y)


def transform(point, r):
    x, y = point
    rx, ry = rot((x, y - 48), r)
    tx, ty = T[r]
    return (rx + tx, ry + ty)


def build_f52():
    """The 52 paths, and the 136 intended edges."""
    paths, edges = {}, set()
    base_edges = h13_edges()

    for r in range(4):
        for v, poly in H13_PATHS.items():
            moved = [transform(p, r) for p in poly]
            if v == ROOT:
                # Replace the first endpoint by q_r, extending the initial
                # segment. Verify it really is an extension and not a new bend.
                head, second = moved[0], moved[1]
                q = QR[r]
                assert direction(q, second) == direction(head, second), (
                    f"copy {r}: q_r does not lie along the initial segment")
                along = segment_points(q, second)
                assert head in along, (
                    f"copy {r}: the old endpoint {head} is not on the extended segment")
                moved = [q] + moved[1:]
            paths[(r, v)] = moved
        for u, v in base_edges:
            edges.add(canon((r, u), (r, v)))

    for r in range(4):
        edges.add(canon((r, ROOT), ((r + 1) % 4, ROOT)))

    return paths, edges


# --------------------------------------------------------------------------
# Exposed interior point
# --------------------------------------------------------------------------

def check_exposed(paths, pts, bendpoints, holder, p, ray):
    """Item 7: p is an exposed interior point of the holder's path."""
    poly = paths[holder]
    pp = path_points(poly)
    assert p in set(pp), f"{p} is not on path {holder}"
    assert p != pp[0] and p != pp[-1], f"{p} is an endpoint of {holder}"
    assert p not in bendpoints[holder], f"{p} is a bend of {holder}"

    # Interior to a straight segment: both grid neighbours along the path
    # must be collinear with p.
    i = pp.index(p)
    before, after = pp[i - 1], pp[i + 1]
    assert (before[0] == p[0] == after[0]) or (before[1] == p[1] == after[1]), \
        f"{p} is not interior to a straight segment of {holder}"

    for v, s in pts.items():
        if v != holder and p in s:
            raise AssertionError(f"{p} also lies on path {v}")

    # The perpendicular open ray must avoid every path. The segment through p
    # is horizontal, so the ray is vertical; check it is perpendicular.
    assert before[1] == p[1] == after[1], "the segment through p is not horizontal"
    assert ray[0] == 0, "the ray is not perpendicular to the segment"

    ys = [c[1] for s in pts.values() for c in s]
    limit = max(ys) + 2
    blocked = []
    t = 1
    while p[1] + t * ray[1] <= limit:
        q = (p[0], p[1] + t * ray[1])
        for v, s in pts.items():
            if q in s:
                blocked.append((q, v))
        t += 1
    if blocked:
        raise AssertionError(f"the open ray from {p} hits {blocked[:4]}")
    return limit


# --------------------------------------------------------------------------
# Main
# --------------------------------------------------------------------------

def attachment_constants(paths, p):
    """Constants for the attachment lemma.

    The gadget cannot be shrunk: grid paths have unit spacing, so a copy must
    be placed at its native size and the core representation scaled up instead.
    What the lemma needs is therefore

      rho = max L-inf distance from p to any point of the gadget,

    together with the emptiness of the perpendicular open ray at p.  Scaling a
    representation by an integer M multiplies all separations by M, so:

      * every core path other than P_t is at L-inf distance >= M from a free
        endpoint q of P_t, because q lies on no other path and all paths are
        axis-parallel with integer endpoints, hence separation >= 1 before
        scaling;
      * distinct free endpoints are >= M apart for the same reason;
      * the terminal segment of P_t at q has length >= M.

    Placing the copy with p identified with q confines it to the box of radius
    rho around q.  The box must exclude all other core paths (M > rho) and the
    boxes of different attachment sites must be disjoint (M > 2 rho).  So any

      M >= 2 rho + 1

    works.  L-inf distance is invariant under the ninety-degree rotation
    (x, y) -> (-y, x), so rho is the same for all four orientations, and the
    orientation is chosen so that the empty ray at p points along the terminal
    segment of P_t.
    """
    pts = set()
    for poly in paths.values():
        pts |= set(path_points(poly))
    px, py = p
    rho = max(max(abs(x - px), abs(y - py)) for x, y in pts)

    above = [(x, y) for x, y in pts if x == px and y > py]
    assert not above, f"the upward ray from p is blocked at {above[:4]}"

    reach = {
        "left": px - min(x for x, _ in pts),
        "right": max(x for x, _ in pts) - px,
        "down": py - min(y for _, y in pts),
        "up": max(y for _, y in pts) - py,
    }
    return rho, reach


def main():
    print("H13 certificate")
    edges = h13_edges()
    pts, interior, bends, bendpoints = check_representation(H13_PATHS, edges, "H13")
    print(f"  13 paths, {len(edges)} intended edges")
    print(f"  bends per path: {dict(sorted(bends.items()))}")
    print(f"  max bends: {max(bends.values())}  (B2 requires <= 2)")
    print(f"  contact graph matches H13 on all {13 * 12 // 2} vertex pairs")
    print("  interiors pairwise disjoint")
    print("  incident grid directions / unit grid edges pairwise disjoint (0 collisions)")

    print("\nF52 certificate")
    paths, f52_edges = build_f52()
    print(f"  {len(paths)} paths, {len(f52_edges)} intended edges")
    assert len(paths) == 52 and len(f52_edges) == 136
    pts, interior, bends, bendpoints = check_representation(paths, f52_edges, "F52")
    print(f"  max bends: {max(bends.values())}  (B2 requires <= 2)")
    print(f"  contact graph matches F52 on all {52 * 51 // 2} vertex pairs")
    print("  interiors pairwise disjoint")
    print("  incident grid directions / unit grid edges pairwise disjoint (0 collisions)")

    counts = {}
    for b in bends.values():
        counts[b] = counts.get(b, 0) + 1
    print(f"  bend distribution: {dict(sorted(counts.items()))}")

    print("\nExposed interior point")
    holder = (0, ROOT)
    print(f"  root path of copy 0: {paths[holder]}")
    limit = check_exposed(paths, pts, bendpoints, holder, EXPOSED, RAY)
    print(f"  p = {EXPOSED} is interior to a straight horizontal segment,")
    print(f"  is not a bend, lies on no other path, and the upward open ray")
    print(f"  meets no path (checked to y = {limit}, above every coordinate)")

    print("\nAttachment")
    print(f"  the gadget is glued by identifying p with a free endpoint of a")
    print(f"  core path; p is interior to the root path, so the root keeps its")
    print(f"  {bends[holder]} bends and no other gadget path is touched.")
    print(f"  the core path ends at p, so it gains no bend either.")

    deg = {v: 0 for v in paths}
    for u, v in f52_edges:
        deg[u] += 1
        deg[v] += 1
    print(f"  max degree in F52: {max(deg.values())}; attachment root "
          f"{deg[holder]} -> {deg[holder] + 1} with the bridge edge")

    rho, reach = attachment_constants(paths, EXPOSED)
    print(f"\nAttachment constants")
    print(f"  L-inf radius of the gadget about p: rho = {rho}")
    print(f"  per-axis reach from p: {reach}")
    print(f"  nothing lies directly above p, so the upward ray is free")
    print(f"  any integer scaling factor M >= 2*rho + 1 = {2 * rho + 1} "
          f"separates the attachment boxes")
    assert rho == 634

    print("\nAll checks passed.")


if __name__ == "__main__":
    main()
