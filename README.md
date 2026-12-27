# A rainbow-free coloring with two blue layers on a product of paths

Bowen Zuo and Xiaojuan Luo (corresponding author), East China University of Science and Technology. Version 1.0.0, 27 December 2026.

[Paper (PDF)](paper/note.pdf) · [LaTeX](paper/note.tex) · [Color array](counterexample.txt) · [Formal statement](lean/Box85.lean) · [Exact types](lean/Contract.lean)

On the 6 by 7 grid, color the four vertices with coordinate sum 0 or 2 blue, the opposite corner (5,6) green, and the rest red. No three differently colored vertices form an equal-leg triple for Manhattan distance. Only green can lie in a single sphere centered at a corner. This disproves the necessity direction of the single-sphere characterization posed in this note. The threshold results of [Rehm, Schulte and Warnberg, Theorem 5.4](https://ajc.maths.uq.edu.au/pdf/73/ajc_v73_p486.pdf) and [Ansaldi et al., Theorem 1.7](https://arxiv.org/abs/2612.22574v1) are consistent with the example.

## Verification

From a fresh checkout with Lean 4.36.0 (including Lake and leanchecker), Bash and Python 3, run the following from the repository root.

```sh
bash verify.sh
```

The script requires an empty build directory (no lean/.lake). It checks the array, builds all three modules, prints the definitions, theorem types and axioms, and replays each module. Lean uses Init and no third-party packages. The arithmetic proof is independent of the enumeration.

| Claim | Declaration | Exact type | Source and check |
|---|---|---|---|
| Explicit coloring | Box85.witness | Box85.InstanceFailure | [S](https://github.com/AlexZander-666/rainbow-free-path-boxes/blob/05d35107abb179e054e0038a52496b7917d97759/lean/Box85.lean) · [V](https://github.com/AlexZander-666/rainbow-free-path-boxes/blob/096a52a8465fd0eec6fac2fc7ce094d6e3a3ee48/evidence/run.json) |
| Failure of the universal equivalence | Box85.refutation | Box85.Failure | [S](https://github.com/AlexZander-666/rainbow-free-path-boxes/blob/05d35107abb179e054e0038a52496b7917d97759/lean/Box85.lean) · [V](https://github.com/AlexZander-666/rainbow-free-path-boxes/blob/096a52a8465fd0eec6fac2fc7ce094d6e3a3ee48/evidence/run.json) |

The [build transcript](evidence/build.log) includes all fifteen theorem types and their axiom reports. The [replay extract](evidence/kernel.log) covers Box85, Contract and Audit. Both main declarations use only propext, Classical.choice and Quot.sound. The proof of nonrepresentation excludes even containment for red and blue. The question concerns every dimension at least two, every integer side length at least three and every surjective three-coloring. Its negation needs only one example.

## Authorship and rights

Bowen Zuo provided the ideas, decisions and methods and coordinated the research. Xiaojuan Luo oversaw the research direction. AI assisted with writing code and preparing the manuscript. 由 Bowen Zuo 提供思路、决策和方法，AI 负责撰写代码等工作。

Copyright 2026 Bowen Zuo and Xiaojuan Luo. Original code is distributed under [Apache-2.0](LICENSE). The authors retain copyright in the paper and permit distribution of the unmodified paper with attribution. The code license does not cover the paper. No third-party papers or libraries are bundled.
