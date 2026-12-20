# Almost-linear upper bounds for halving lines and planar $k$-sets

[![Lean](https://github.com/FireflySentinel/halving-lines/actions/workflows/lean.yml/badge.svg)](https://github.com/FireflySentinel/halving-lines/actions/workflows/lean.yml)

**Theorem.** For even $n$, let $h(n)$ be the maximum number of halving lines determined by $n$ points in the plane with no three collinear. Then $h(n)=n^{1+o(1)}$. More generally, for every $\varepsilon>0$ the number of $k$-sets is $O_\varepsilon(n k^\varepsilon)$ uniformly for $1\le k\le n/2$. Complementation gives the bound for larger $k$.

## Lean formalization

The [challenge](lean/Challenge.lean) states all three theorems of the [paper](paper/halving_lines.tex) using the [geometric definitions](lean/HalvingDefinitions.lean).

| Theorem | Lean declaration | Proof |
| --- | --- | --- |
| 1.2 · Halving lines | `Halving.h_exponent` | [Main.lean](lean/Halving/Main.lean) |
| 1.3 · Planar $k$-sets | `Halving.kSets_upper` | [KSets.lean](lean/Halving/KSets.lean) |
| 1.4 · Packing | `Halving.packing_theorem` | [PaperPacking.lean](lean/Halving/PaperPacking.lean) |

Build the formalization and compare the proofs with the challenge by running the following commands.

```
cd lean
lake exe cache get
lake build
lake comparator --config comparator.json
```
