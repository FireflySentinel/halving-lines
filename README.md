# Planar $k$-sets and halving lines: the exponent is one

[![Lean](https://github.com/FireflySentinel/halving-lines/actions/workflows/lean.yml/badge.svg)](https://github.com/FireflySentinel/halving-lines/actions/workflows/lean.yml)

**Theorem.** Let $h(n)$ be the maximum number of halving lines of a set of $n$ points in the plane with no three on a line. Then $h(n)=n^{1+o(1)}$, that is, $\eta=\lim_{n\to\infty}\log h(n)/\log n=1$. More generally, for every $\varepsilon>0$ and every rank $k$, the number of lines spanned by $n$ points in general position with exactly $k$ of the points on one side is $O_\varepsilon(n^{1+\varepsilon})$, uniformly in $k$.

Paper: [`paper/halving_lines.pdf`](paper/halving_lines.pdf). Zenodo: [10.5281/zenodo.25221085](https://doi.org/10.5281/zenodo.25221085) (all versions).

## Lean formalization

The Lean 4 formalization is in `lean/`. To build it:

```
cd lean
lake exe cache get && lake build
```

The files in `lean/Halving/OAI/` are copied from `lean/OAI/Combinatorics/HalvingLines/` in https://github.com/openai/math (Apache License 2.0) and adapted to this toolchain; they give the comparison statements `halvingCount` and `switchCount` used in `Halving.halving_near_linear` and `Halving.switch_near_linear`.
