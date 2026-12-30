# Verification receipt

- Lean toolchain: `leanprover/lean4:v4.37.0-rc1`.
- Mathlib revision: `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.
- The four source modules were replayed from scratch into a fresh project output directory, against the pinned Mathlib build, without reusing any project-generated .olean.
- Both closure equalities are proved by `TreeRootDensityTheorem.tree_domination_root_density`. Its axiom audit is recorded in `MainTheorem.log`.

The statement's real roots range over finite Mathlib simple graphs with `IsTree`. The complex roots use the same graph predicate and finite sum over dominating subsets evaluated over the complex numbers. The explicit construction is established as a tree by connectivity and a bijection between nonroot vertices and edges, and the branch recurrence is justified by splitting finite configurations.

For the complex existence argument, Lean formalizes the locally uniform scaled limit via joint filters and compactness, a simple zero of the limiting function, and a maximum-modulus argument. Thus neither Rouché's theorem nor an unproved complex root-existence axiom is needed.

The proofs use only the ordinary Lean axioms `propext`, `Classical.choice`, and `Quot.sound`; independent peer review is pending. Diagnostics do not occur as assumptions of the Lean theorem.

The quantitative rate and diameter observations in the manuscript are not separate machine-verified statements.
