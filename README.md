# NP-Completeness of Recognizing Planar B₂-CPG Graphs

Paper and verification artifacts by Siyuan Tao, Chungong Yu, and Dongbo Bu.
The paper proves that recognizing planar B₂-CPG graphs is NP-complete even
for graphs of maximum degree at most 10. A B₂-CPG representation uses
interior-disjoint grid paths with at most two bends, with adjacency defined by
contact. The reduction uses a 52-vertex planar end-eating gadget.

- `paper/`: the self-contained LaTeX source and compiled paper. Figures use
  TikZ and the bibliography is embedded in the source.
- `lean/`: 310 proof modules and 19 required foundation modules, a Lean 4.33.0
  toolchain pin, and a Lake project with pinned public dependencies.
  `SourceFullTheorem.lean` combines target-graph planarity, simplicity, the
  degree bound, both directions of the reduction, and bounded coordinate
  certificate equivalence.
- `verification/`: seven standard-library Python checkers and three JSON
  certificates under `certificates/`. Checks run without modifying inputs.

The Lean development checks mathematical statements about the reduction and
its certificates. Bit complexity, machine-level running time, and the external
published results identified in the paper remain part of the written proof.
Python certificate checks and source agreement checks do not replace Lean
kernel checking.

## Reproduce the Python checks

Requires Python 3.10 or newer, with no third-party packages. From the repository
root, run:

```sh
python3 -B verification/f52_certificate.py
python3 -B verification/f52_planarity.py
python3 -B verification/f52_assembly.py
python3 -B verification/core_port_matching.py
python3 -B verification/cpg_segment_certificate.py
python3 -B verification/gadget_planarity_certificate.py
python3 -B verification/f52_lean_crosscheck.py
```

These check the coordinates and exposed point, the planar embedding, degree
and size formulas, port matching, continuous segment intersections (including
invalid-drawing controls), the saved rotation certificate, and agreement with
Lean literals. Assertions must stay enabled; do not use Python's `-O` flag.

## Reproduce the Lean proofs

Install [Elan](https://github.com/leanprover/elan) and ensure `lake` is on PATH.
The first run needs network access for the pinned toolchain and public
packages. Mathlib is pinned to `db584cd6d46c92f209a44c0f1c829460d327499d`.
From the repository root:

```sh
cd lean
lake exe cache get
lake build
lake env lean -DautoImplicit=false SourceFullTheorem.lean
```

The default build covers every included proof module and disables automatic
implicit variables. Source files contain explicit `#print axioms` checks.
Their reported dependencies must be limited to `propext`, `Classical.choice`,
and `Quot.sound`; admitted proofs are not acceptable. To repeat a fresh local
proof build while retaining downloaded dependencies:

```sh
lake clean
lake build
```

Packaging validation ran all seven Python checkers, checked local import
closure, and compiled the paper. The Lean build was not rerun during packaging
because the toolchain was unavailable; the historical checks described in the
paper should be reproduced using the commands above.

## Compile the paper

With [Tectonic](https://tectonic-typesetting.github.io/) installed, from the
repository root:

```sh
tectonic --outdir paper paper/planar-b2-cpg-paper.tex
mv paper/planar-b2-cpg-paper.pdf paper/planar-b2-cpg-arxiv.pdf
```

## Foundation attribution

The modules under `lean/Complexity/` are a required subset of
[RBarish-UTokyo/NPCompleteness-Lean4](https://github.com/RBarish-UTokyo/NPCompleteness-Lean4),
commit `3e603e795b44fedcf7d6dd65b7d1e30547ead925`, with compatibility adjustments
for Lean 4.33.0. Original source headers are retained. These modules are covered
by Apache-2.0; the exact license text is stored as the JSON `license` value in
`lean/Complexity/LICENSE.json`. Read it with:

```sh
python3 -c 'import json; print(json.load(open("lean/Complexity/LICENSE.json"))["license"])'
```

JSON Unicode escapes in that notice and the Lake manifest preserve their
original decoded values. No blanket license for the paper or the other proof
and script files is granted by the foundation's license.

## Citation

If you use this paper, Lean 4 formalization, or verification artifacts, please cite this repository (an arXiv citation will be added once the preprint is posted):

```bibtex
@misc{tao2026planar_b2_cpg,
  title        = {{NP}-Completeness of Recognizing Planar {$B_2$}-{CPG} Graphs},
  author       = {Tao, Siyuan and Yu, Chungong and Bu, Dongbo},
  year         = {2026},
  howpublished = {\url{https://github.com/tsyhahaha/planar-b2-cpg-np-completeness}},
  note         = {GitHub repository (preprint manuscript, Lean 4 formalization, and verification scripts)}
}
```
