# Pretty good state transfer on odd paths in Lean 4

[![Verify proof](https://github.com/tengyunzhihuo/lean-odd-path-pgst/actions/workflows/verify.yml/badge.svg)](https://github.com/tengyunzhihuo/lean-odd-path-pgst/actions/workflows/verify.yml)

[Theorem](OddChain.lean#L1160) · [Proof outline](Proof-outline.md) · [Verification log](Verification.txt) · [中文说明](README.zh-CN.md)

**Can a fixed odd path transmit a quantum state arbitrarily well just by waiting?** Yes, when the two end edges have the same real transcendental weight and every interior edge has weight one. The proof uses non-Archimedean valuations to isolate pairs of eigenvalues.

## What Lean verifies

Let $n\ge 3$ be odd. Number the vertices $0,\ldots,n-1$ and let $A$ be the real symmetric adjacency matrix of the path, viewed over $\mathbb C$. Both end edges have weight $a$ transcendental over $\mathbb Q$. All other edges have weight one and all diagonal entries vanish. Then

$$
\forall\,\varepsilon>0,\quad \exists\,t>0,\qquad
\left|\left(e^{-itA}\right)_{n-1,0}\right|>1-\varepsilon.
$$

[OddPath.odd_order_pgst](OddChain.lean#L1160) writes out the matrix entry by entry. The time may depend on the accuracy, but the weights stay fixed. The theorem gives no upper bound on the waiting time and makes no claim of exact transfer.

## Prior work and scope

[Ballif, Kempton, Larsen, Sandall, Tamon and Wai](https://arxiv.org/html/2609.16549v1#S4) asked this question after proving an even-order result. [Zixuan He, Theorem 1 and Appendix A](https://worldresearchstate.com/research/papers/WRS-P001382/v/1/) previously proved a stronger result allowing nonzero mirror-symmetric real algebraic interior weights. That proof uses formal power series and Galois conjugation.

This repository gives an alternative argument for **unit interior weights** and a machine-checked Lean implementation. Both arguments exploit the special behavior of one eigenvalue pair when the end bonds degenerate. Here a valuation is chosen for each target frequency, and a recurrence separates that pair directly. We claim no priority for the theorem or for its formalization.

## Reproduce the check

Install [elan](https://github.com/leanprover/elan) and Git. The toolchain file selects Lean 4.22.0. The Lake manifest pins mathlib and its dependencies. In a fresh checkout, run

~~~sh
git clone https://github.com/tengyunzhihuo/lean-odd-path-pgst.git
cd lean-odd-path-pgst
lake exe cache get
lake env lean -t0 -DwarningAsError=true -j4 OddChain.lean
~~~

The first run downloads Lean and the mathlib cache. Both theorem reports should list exactly the standard Lean axioms shown below. The [CI workflow](.github/workflows/verify.yml) checks the reports and fails on warnings.

~~~text
'OddPath.odd_path_pgst' depends on axioms: [propext, Classical.choice, Quot.sound]
'OddPath.odd_order_pgst' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

The [local verification log](Verification.txt) records an earlier check of the identical source in a matching mathlib checkout. The local source is self-contained apart from mathlib imports.

## Reading the proof

| Part | Entry point |
| --- | --- |
| Reflection symmetry and eigenvectors | [eigen_mode](OddChain.lean#L959) |
| Recurrence and transcendence | [transcend_mode](OddChain.lean#L707) and [wave_mode](OddChain.lean#L741) |
| A valuation at a chosen eigenvalue | [place](OddChain.lean#L241) |
| Separating a pair and controlling integer relations | [unique_wave](OddChain.lean#L488) and [fibre_sum](OddChain.lean#L631) |
| Simultaneous approximation of phases | [kronecker](OddChain.lean#L165) and [hit_sign](OddChain.lean#L781) |
| Positive time and endpoint amplitude | [positive_time](OddChain.lean#L1027) and [odd_path_pgst](OddChain.lean#L1065) |

## Provenance

Published by [tengyunzhihuo](https://github.com/tengyunzhihuo) under the [MIT License](LICENSE). See [CITATION.cff](CITATION.cff) for citation metadata.

OpenAI Codex developed the proof argument, generated the Lean implementation and documentation, and ran verification under human direction. The user selected the problem and requested an audit, formal verification, and a prior-work search. The earlier preprint by He was identified during that search after the local proof was completed. Lean checks the formal statement against its definitions. Assessing the correspondence with the research question still requires mathematical reading. This software has not undergone peer review.
