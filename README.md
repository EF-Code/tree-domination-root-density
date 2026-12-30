# On the Density of Domination Roots of Trees

Emmanuel Francis · 31 December 2026

This repository contains a proof of the real and complex domination-root density theorem for finite trees, answering the tree-specific question posed by Iain Beaton and Jason I. Brown in [On the real roots of domination polynomials](https://doi.org/10.55016/ojs/cdm.v16i3.72075), Section 3.

For every finite nonempty tree $T$, let $D(T,x)$ be its domination polynomial. As $T$ varies, the closure of its real domination roots is the nonpositive real axis, and the closure of its complex domination roots is the entire complex plane.

- [Manuscript (PDF)](manuscript/main.pdf)
- [LaTeX source](manuscript/main.tex)
- [Combined Lean theorem](TreeRootDensity/MainTheorem.lean)
- [Kernel axiom audit and reproducibility receipt](verification/README.md)

## Verification

The main density statements are kernel-checked for actual finite Mathlib simple graphs satisfying `SimpleGraph.IsTree`, with the domination polynomial defined as the sum of $x^{|S|}$ over all dominating vertex subsets. The theorem `TreeRootDensityTheorem.tree_domination_root_density` proves both exact closures. It does not assume the graph correspondence or the density assertions.

The only axioms reported are `propext`, `Classical.choice`, and `Quot.sound`. The quantitative approximation-rate corollary and the diameter observation in the manuscript are analytic consequences, not separate formalized claims. Independent mathematical review is pending.

## Reproduce

Install Elan and run:

```sh
lake exe cache get
lake build
```

The toolchain and Mathlib commit are pinned. The build includes the terminal theorem's `#print axioms` audit. Diagnostics in `diagnostics/` are supporting checks only, not premises of the proof.

## Scope and disclosure

This result does not settle the separate tree domination polynomial unimodality conjecture. Substantial AI assistance (ChatGPT) was used in discovery, proof development, checking, formalization and manuscript preparation. The human author is responsible for the claims; independent review is welcome.
