"""Exact continuous-segment checks, independent of the unit-grid verifier.

No solver, networkx, or cpg_geometry imports. Coordinates must be integers.
The checker validates concrete drawings; it does not prove universal endpoint
properties or complexity statements.
"""

from itertools import combinations, product
import json
from pathlib import Path


def intersection(first, second):
    """Return None, one point, or 'overlap' for nonzero axial segments."""
    a, b = first
    c, d = second
    horizontal = a[1] == b[1]
    other_horizontal = c[1] == d[1]
    if horizontal != other_horizontal:
        if not horizontal:
            a, b, c, d = c, d, a, b
        point = (c[0], a[1])
        return point if (min(a[0], b[0]) <= c[0] <= max(a[0], b[0]) and
                         min(c[1], d[1]) <= a[1] <= max(c[1], d[1])) else None
    axis = 0 if horizontal else 1
    if a[1-axis] != c[1-axis]:
        return None
    lo = max(min(a[axis], b[axis]), min(c[axis], d[axis]))
    hi = min(max(a[axis], b[axis]), max(c[axis], d[axis]))
    if lo > hi:
        return None
    if lo < hi:
        return 'overlap'
    return (lo, a[1]) if horizontal else (a[0], lo)


def validate(paths, edges, free=(), k=2):
    paths = [[tuple(p) for p in path] for path in paths]
    segments = []
    for path in paths:
        assert 2 <= len(path) <= k+2
        assert all(len(p) == 2 and all(isinstance(x, int) for x in p) for p in path)
        pieces = list(zip(path, path[1:]))
        for a, b in pieces:
            assert (a[0] == b[0]) != (a[1] == b[1])
        for i, j in combinations(range(len(pieces)), 2):
            meet = intersection(pieces[i], pieces[j])
            assert meet == path[j] if j == i+1 else meet is None
        segments.append(pieces)
    expected = {tuple(sorted(e)) for e in edges}
    assert len(expected) == len(edges)
    assert all(0 <= u < v < len(paths) for u, v in expected)
    actual, contacts = set(), []
    for u, v in combinations(range(len(paths)), 2):
        points = set()
        ends = {paths[u][0], paths[u][-1], paths[v][0], paths[v][-1]}
        for a, b in product(segments[u], segments[v]):
            meet = intersection(a, b)
            assert meet != 'overlap', (u, v, 'overlap')
            if meet is not None:
                assert meet in ends, (u, v, 'interior crossing')
                points.add(meet)
        if points:
            actual.add((u, v))
            contacts.append([u, v, sorted(points)])
    assert actual == expected, actual ^ expected
    all_free = []
    for u, path in enumerate(paths):
        for end, point in enumerate((path[0], path[-1])):
            used = any(point in row[2] for row in contacts if u in row[:2])
            if not used:
                all_free.append((u, end))
    assert set(map(tuple, free)) <= set(all_free)
    return dict(n=len(paths), m=len(actual), all_free_endpoints=all_free,
                contacts=contacts, continuous_segment_check_passed=True)


def controls():
    validate([[(0, 0), (2, 0)], [(1, 0), (1, 1)]], [(0, 1)])
    rejected = 0
    for paths in [
        [[(0, 0), (2, 0)], [(1, 0), (3, 0)]],
        [[(0, 0), (2, 0)], [(1, -1), (1, 1)]],
        [[(0, 0), (2, 0)], [(3, 0), (3, 1)]],
    ]:
        try:
            validate(paths, [(0, 1)])
        except AssertionError:
            rejected += 1
    assert rejected == 3
    return dict(endpoint_contact_accepted=True, invalid_drawings_rejected=rejected)


def main():
    base = Path(__file__).parent/'certificates'
    output = dict(controls=controls(), certificates=[])
    for name in ['h13.json',
                 'f52.json']:
        q = json.loads((base/name).read_text())
        result = validate(q['paths'], q['edges'], [(0, 0)] if q['n'] == 13 else [])
        output['certificates'].append(dict(source=name, **result))
    print(dict(controls=output['controls'],
               certificates=[{k:v for k,v in r.items() if k != 'contacts'}
                             for r in output['certificates']]))


if __name__ == '__main__':
    main()
