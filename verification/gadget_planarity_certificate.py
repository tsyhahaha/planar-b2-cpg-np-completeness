"""Emit a finite rotation-system certificate for the actual F52 edge list.

No planarity library is used: orient the eight octahedron faces, stellate seven,
then splice the four root rotations along the retained outer faces. The Lean
consumer uses the audited source foundation's EmbedOK.planarGraph theorem.
"""

from collections import deque
import json
from pathlib import Path

ROOT = Path(__file__).parent


def cycles(permutation):
    unseen = set(range(len(permutation)))
    out = []
    while unseen:
        start = min(unseen)
        cycle, d = [], start
        while d in unseen:
            unseen.remove(d)
            cycle.append(d)
            d = permutation[d]
        assert d == start
        out.append(cycle)
    return out


def oriented_faces():
    raw = [(0,1,2),(0,1,3),(0,2,5),(0,3,5),(1,2,4),(1,3,4),(2,4,5),(3,4,5)]
    def darts(f):
        return list(zip(f,f[1:]+f[:1]))
    done = {0:raw[0]}
    while len(done) < len(raw):
        for j,f in enumerate(raw):
            if j in done:
                continue
            for g in list(done.values()):
                shared = set(f)&set(g)
                if len(shared) != 2:
                    continue
                gdir = next(e for e in darts(g) if set(e) == shared)
                if gdir in darts(f):
                    f = f[::-1]
                done[j] = f
                break
    all_darts = [d for f in done.values() for d in darts(f)]
    assert len(set(all_darts)) == 24 and all((v,u) in all_darts for u,v in all_darts)
    faces = [done[0]]
    for j in range(1,8):
        a,b,c = done[j]
        z = j+5
        faces += [(a,b,z),(b,c,z),(c,a,z)]
    return faces


def build():
    q = json.loads((ROOT/'certificates/f52.json').read_text())
    edges = sorted(tuple(sorted(e)) for e in q['edges'])
    darts = [e for u,v in edges for e in [(u,v),(v,u)]]
    code = {e:i for i,e in enumerate(darts)}
    node = {}
    for copy in range(4):
        for face in oriented_faces():
            a,b,c = [x+13*copy for x in face]
            node[(a,b)] = (a,c)
            node[(b,c)] = (b,a)
            node[(c,a)] = (c,b)
    for copy in range(4):
        root, nxt, prev = 13*copy,13*((copy+1)%4),13*((copy-1)%4)
        assert node[(root,root+1)] == (root,root+2)
        node[(root,root+1)] = (root,nxt)
        node[(root,nxt)] = (root,prev)
        node[(root,prev)] = (root,root+2)
    N = [code[node[e]] for e in darts]
    assert sorted(N) == list(range(len(darts)))
    inverse = {b:a for a,b in enumerate(N)}
    F = [inverse[d^1] for d in range(len(darts))]
    nodes, faces = cycles(N),cycles(F)
    assert len(nodes) == 52 and len(faces) == 86
    R, FL = [0]*len(darts),[0]*len(darts)
    root = [0]*52
    for cycle in nodes:
        root[darts[cycle[0]][0]] = cycle[0]
        for k,d in enumerate(cycle):
            R[d] = k
    for cycle in faces:
        for d in cycle:
            FL[d] = min(cycle)
    previous = [[] for _ in darts]
    for d in range(len(darts)):
        for s in (d^1,N[d],F[d]):
            previous[s].append(d)
    D, SU = [-1]*len(darts),[0]*len(darts)
    D[0] = 0
    todo = deque([0])
    while todo:
        d = todo.popleft()
        for prev in previous[d]:
            if D[prev] == -1:
                D[prev],SU[prev] = D[d]+1,d
                todo.append(prev)
    assert min(D) == 0
    def count(predicate):
        out = [0]
        for d in range(len(darts)):
            out.append(out[-1]+int(predicate(d)))
        return out
    tables = dict(EN=[u for u,v in darts],N=N,F=F,R=R,FL=FL,CL=[0]*len(darts),D=D,SU=SU,
                  cR=count(lambda d:R[d] == 0),cF=count(lambda d:FL[d] == d),cC=count(lambda d:d == 0))
    assert [tables[x][-1] for x in ('cR','cF','cC')] == [52,86,1]
    return dict(edges=edges,tables=tables,root=root,vertices=52,edge_count=136,face_count=86,components=1)


def main():
    q = json.loads(json.dumps(build()))
    saved = json.loads((ROOT/'certificates/f52-planarity.json').read_text())
    for key in ('edges', 'tables', 'root', 'vertices', 'edge_count', 'face_count', 'components'):
        assert q[key] == saved[key], key
    print({k:q[k] for k in ('vertices','edge_count','face_count','components')})


if __name__ == '__main__':
    main()
