# Planar $k$-sets and halving lines: the exponent is one

[![Lean](https://github.com/FireflySentinel/halving-lines/actions/workflows/lean.yml/badge.svg)](https://github.com/FireflySentinel/halving-lines/actions/workflows/lean.yml)

**Theorem.** For even $n$, let $h(n)$ be the maximum number of halving lines determined by $n$ points in the plane with no three collinear. Then $h(n)=n^{1+o(1)}$. More generally, for every $\varepsilon>0$ the number of $k$-sets is $O_\varepsilon(n k^\varepsilon)$ uniformly for $1\le k\le n/2$. Complementation gives the bound for larger $k$.

[Paper](paper/halving_lines.pdf) · [LaTeX source](paper/halving_lines.tex) · [Zenodo](https://doi.org/10.5281/zenodo.25221085)

## Lean formalization

The Lean 4 formalization is in `lean/`. To build it:

```
cd lean
lake exe cache get && lake build
```

The files in `lean/Halving/OAI/` are copied from `lean/OAI/Combinatorics/HalvingLines/` in https://github.com/openai/math (Apache License 2.0) and adapted to this toolchain; they give the comparison statements `halvingCount` and `switchCount` used in `Halving.halving_near_linear` and `Halving.switch_near_linear`.
