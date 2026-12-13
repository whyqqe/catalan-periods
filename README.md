# Algebraic Independence of Catalan's Constant and Pi under the Period Orbit Bound

**Hanyong Wang · 13 December 2026 · Preprint v1**

[Read the paper](CatalanPeriods.pdf) · [LaTeX source](CatalanPeriods.tex) · [Lean 4 source](CatalanPeriods.lean) · [Local axiom report](verification.txt)

## Result and status

Assuming the [period orbit bound, Theorem 7.3](https://github.com/openai/math/blob/main/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/paper.pdf) and the [realization comparisons](https://github.com/openai/math/blob/main/preprints/Algebraic-independence-of-odd-zeta-values-December-11-2026/paper.pdf) cited in the paper, the note derives algebraic independence of Catalan's constant and π over the algebraic numbers. It does not claim priority or independent review of the external results.

At the fourth root of unity i, a fourth-power map splits the marked Kummer quotient of the [Dupont–Fresán dilogarithm](https://arxiv.org/abs/2305.00789). The resulting extension has period matrix

$$
\begin{pmatrix}1 & \operatorname{Li}_2(i) \\ 0 & (2\pi i)^2\end{pmatrix},
\qquad \operatorname{Li}_2(i)=-\pi^2/48+iG.
$$

Sections 2–5 of the paper construct this extension, give a smooth affine presentation, detect nonsplitting in dyadic cohomology and compute the orbit. See [Eskandari, Murty and Nemoto](https://arxiv.org/abs/2510.20648) for an earlier geometric treatment of the Catalan motive.

## What Lean verifies

The file proves a **conditional implication**. It has no proof placeholders and declares no custom axioms. Its main theorem takes explicit arguments. An unconditional theorem would additionally require constructing the data and proving the orbit statement inside Lean.

| Declaration in `CatalanPeriods` | Meaning |
| --- | --- |
| `catalan_pos`, `dilogI_eq`, `no_rational_slope` | Positivity, the evaluated series and the rational slope obstruction |
| `Realization` | External input containing a free integral coordinate, the Hodge implication, infinite diagonal image and a finite reduction test |
| `nonsplit`, `exists_translation`, `dense_of_nonsplit` | Dyadic denominator clearing, a nonzero translation, and density by polynomial interpolation |
| `OrbitBound` | External input propagating polynomial relations along the affine orbit once density has been proved |
| `independent_periods`, `generators`, `independent_of_periods` | Orbit interpolation and change of generators |
| `independent`, `independent_real`, `transcendental_catalan` | Conditional independence over the algebraic numbers, its real formulation over the rationals, and transcendence |

Section 6 explains how the mathematical inputs specialize to this interface. The geometric and comparison results remain outside the Lean development. The [OpenAI scope statement](https://github.com/openai/math/blob/main/lean/docs/382.md) also explicitly excludes the general monodromy theorem from the Comparator statements.

## Reproduce

Use Lean 4.33.1 with the locked Mathlib revision. From the root, with elan and Git available, run

```sh
lake exe cache get
lake build
lake env lean CatalanPeriods.lean
```

The last command displays the seven `#print axioms` reports. Each should list only `propext`, `Classical.choice` and `Quot.sound`. The two hypotheses of the final theorems are parameters, so their mathematical validity cannot be inferred from these reports. For the preprint run

```sh
pdflatex -halt-on-error CatalanPeriods.tex
pdflatex -halt-on-error CatalanPeriods.tex
```

The bibliography is embedded in the source. OpenAI Codex assisted with the literature search, derivations, drafting, and Lean implementation.
