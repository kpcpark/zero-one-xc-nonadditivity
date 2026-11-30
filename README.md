# Non-Additivity of Extension Complexity for 0/1-Polytopes and Zero-Density Additivity

Companion Lean 4.36.0 formalization, exact symbolic/rational verifier (`fractions.Fraction`, `numpy`, `scipy`, `sympy`, `pytest`), and self-contained full-proof manuscript for:

> **Non-Additivity of Extension Complexity for 0/1-Polytopes and Zero-Density Additivity**
> Yoon-Jong Lee (2026)
> Resolving Section 7.3, Question 3 (Part A and partially Part B) of Minhao Liu, *Unbounded savings in the extension complexity of Cartesian products* ([`arXiv:2611.33631v2`](https://arxiv.org/abs/2611.33631)).

- **Repository:** [`kpcpark/zero-one-xc-nonadditivity`](https://github.com/kpcpark/zero-one-xc-nonadditivity)
- **Version DOI (v1.0.0):** [`https://doi.org/10.5281/zenodo.24687463`](https://doi.org/10.5281/zenodo.24687463)
- **Concept DOI (All versions):** [`https://doi.org/10.5281/zenodo.24687462`](https://doi.org/10.5281/zenodo.24687462)

---

## 1. Main Theorems Formalized

1. **Part A — Resolution of Question 3 (Part A) across All High Dimensions and Asymptotic Powers:**
   - **Bipartite TU Binary Lifting & Inductive Cube-Wedge Transfer (`Theorem A1`):** Every bipartite `[0,1]`-box polyhedron $Q_{01} \subseteq [0,1]^{D_0}$ with strict interior and single-tight facet witnesses admits a pivot-eliminated full-dimensional model $Q_{01}^{\mathrm{full}} \subseteq \mathbb{R}^{D_{\mathrm{full}}}$ and $2D_0$-fold cube-wedged $0/1$ polytope $\widehat{Q_{01}^{\mathrm{full}}}$ preserving strict interior, single-tight irredundant facets, Property ($\ast$), and exact additive shifts $`\mathrm{xc}(\widehat{P}) = \mathrm{rk}_+(M_I) + 2k`$ and $`\mathrm{xc}(\widehat{P} \times \widehat{P}) = \mathrm{rk}_+(M_I \otimes_1 M_I) + 4k`$ (`theorem_A1_cubeWedged_xc`, `theorem_A1_cubeWedged_xc_sq`).
   - **Liu Graph Realization & Sharpened $\ell_1$-Proposition 9 (`Theorem A2`):** Explicit $12$-node, $24$-edge bipartite graph $G$, exact rank-14/27 factorizations of $M_{01}(L)$ and $M_{01}(L) \otimes_1 M_{01}(L)$ via Proposition 10 and Lemma 7, all $L \ge 2$ irredundancy witnesses, and a sharpened $\ell_1$-norm block-splitting proof (`prop9_liuSBlock_lb`) closing $d \in \{1,2\}$ for **all $L \ge 8000$** (`theorem_A2_liu_M01_exact_ranks`).
   - **Strict $0/1$ Non-Additivity (`Theorem A3` & Corollaries):** For all $L \ge 8000$, $P_{01}(L) \subseteq \mathbb{R}^{138L+336}$ is a full-dimensional $0/1$ polytope with $184L + 488$ irredundant facets, $\mathrm{xc}(P_{01}(L)) = 184L + 478$, and $\mathrm{xc}(P_{01}(L) \times P_{01}(L)) = 368L + 955 = 2\,\mathrm{xc}(P_{01}(L)) - 1$. At $L = 8000$, this yields $P_{01}(8000) \subseteq \mathbb{R}^{1,104,336}$ with $\mathrm{xc} = 1,472,478$ and $\mathrm{xc}(P \times P) = 2,944,955$. Unit-cube prism lifting yields full-dimensional $0/1$ non-additivity in **every** ambient dimension $N \ge 1,104,336$ (`corollary_A3_every_dimension`), and iterated Cartesian powers yield $\mathrm{xc}(P_{01}(L)^n) \le n\,\mathrm{xc}(P_{01}(L)) - \lfloor n/2 \rfloor$ and $\mathrm{xc}^\infty(P_{01}(L)) \le \mathrm{xc}(P_{01}(L)) - 1/2 < \mathrm{xc}(P_{01}(L))$ (`corollary_A3_powers_and_asymptotic`).

2. **Part B — Zero-Density ($\beta$) Additivity & Structural Geometry:**
   - **Universal $\beta$-Additivity & Dual Free Sums (`Theorem B1(a)` / `Corollary B1(a)` / `dual_free_sum_additivity`):** Whenever zero densities satisfy $\beta(A) + \beta(B) \ge 1$, $`\mathrm{rk}_+(A \otimes_1 B) = \mathrm{rk}_+(A) + \mathrm{rk}_+(B)`$; equivalently $`\mathrm{xc}(P \times Q) = \mathrm{xc}(P) + \mathrm{xc}(Q)`$ and, for polar duals, $`\mathrm{xc}(Q_1 \oplus Q_2) = \mathrm{xc}(Q_1) + \mathrm{xc}(Q_2)`$. Complemented by parameterized subadditivity bounds for $`\beta(A) + \beta(B) \le 1`$ (`theorem_B1b_parameterized_lb`, yielding $`\mathrm{xc}(\Delta(5,2)^2) \ge 15`$ when $`\mathrm{rk}_+ = 9`$) and $\beta(A \otimes_1 B) = \min(\beta(A), \beta(B))$.
   - **Geometric Classifications & Counterexamples:** Antipodally facet-covered polytopes, hypercubes, cross-polytopes, balanced hypersimplices $\Delta(2k,k)$, and facet-covered bipyramids satisfy $\beta \ge 1/2$ ($\beta(\mathrm{bipyr}(\Delta_2)) = 2/3$); the centrally symmetric regular hexagon satisfies $\beta = 1/3 < 1/2$; and Liu's matrices $W_2(\Lambda)$, $M_{(2,n)}$, and Property-($\ast$) wedged $U_n$ satisfy exact self-additivity as special cases of $\beta = 1/2$ (complementing Tiwary–Weltge–Zenklusen 2017 on pyramids).

3. **Explicit Open Boundaries Retained:** Ambient dimensions $N < 1,104,336$, single-pair $0/1$ savings beyond $\delta = 1$ / constant-ratio savings, general non-balanced matroid polytopes (`Q3 Part B`), and Liu's universal infimum (`Q2`) remain open.

---

## 2. Repository Layout

| Path | Description | Scope |
| :--- | :--- | :--- |
| `ZeroOneXCNonadditivity.lean` | Barrel entry module & `main_zero_one_xc_summary` (`82` lines) | Top-level API |
| `ZeroOneXCNonadditivity/ProductNonnegRank.lean` | Nonnegative rank, `1`-product, polytopes, Farkas/Yannakakis, `[0,1]` prisms (`1,730` lines, `53` thm/lem) | Foundations |
| `ZeroOneXCNonadditivity/BetaAdditivity.lean` | `zeroDensity`, `Thm B1(a)/(b)`, geometric classes, `W_2`, `M_{(2,n)}`, wedged `U_n` (`1,317` lines, `38` thm/lem) | Part B |
| `ZeroOneXCNonadditivity/TUZeroOneTransfer.lean` | `BipartiteBinarySpec`, `fullDimRep`, `cubeWedgedPolytope`, `Thm A1` (`2,001` lines, `72` thm/lem) | Part A Step 1 |
| `ZeroOneXCNonadditivity/BTULiuGraph.lean` | Liu 12-node/24-edge graph, unary lifts, Prop 10 / Lemma 7, `L >= 2` facets (`1,350` lines, `65` thm/lem) | Part A Step 2 |
| `ZeroOneXCNonadditivity/BTULiuBounds.lean` | Sharpened $\ell_1$-Proposition 9 ($d \in \{1,2\}$, $L \ge 8000$) & `Thm A2` (`1,175` lines, `35` thm/lem) | Part A Step 3 |
| `ZeroOneXCNonadditivity/ZeroOneSubadditivity.lean` | `P01Polytope`, `Thm A3`, concrete `L=8000`, `Cor A3` all `N` & powers (`607` lines, `32` thm/lem) | Part A Main |
| `scripts/check_axioms.lean` | `#print axioms` audit over 27 main Part A & Part B theorems | Kernel check |
| `verify/zero_one_xc_verify.py` | Exact `fractions.Fraction` + `numpy`/`scipy` (`HiGHS`)/`sympy` oracle (`1,742` lines) | Audit |
| `verify/run_verify.py` & `verify/test_zero_one_xc_verify.py` | Standalone runner & 8 deterministic `pytest` checks (`max_abs_error = 0`) | Tests |
| `paper/Main.tex` | Self-contained full-proof manuscript with AI disclosure & open boundaries | Paper |

*(Total Lean codebase: `8,180` implementation lines across the 6 modules plus the `82`-line barrel `ZeroOneXCNonadditivity.lean`; `295` `theorem`/`lemma` declarations across the 6 modules, `296` total including the barrel entry; internal namespace `Phase6Mathlib.ZeroOneXC` preserved verbatim inside the six library modules for line-level traceability.)*

---

## 3. Quick Reproduction

### Lean 4.36.0 Kernel & Axiom Verification
Requires [elan / Lean 4.36.0](https://github.com/leanprover/elan) matching `lean-toolchain` and pinned Mathlib4 (`lake-manifest.json`):
```bash
lake exe cache get
lake build
lake env lean scripts/check_axioms.lean
```
All `27` audited main theorems depend strictly on `[propext, Classical.choice, Quot.sound]` with zero `sorry` placeholders and zero custom or reduction-bool axioms.

### Python Exact Rational & Symbolic Verification
Requires Python 3.10+ with `numpy`, `scipy`, `sympy`, and `pytest` (`verify/requirements.txt`). Note that floating-point `scipy.optimize.linprog` (`HiGHS`) is used only as a primal/dual search heuristic; all certified ranks, $\beta$-bounds, $c_2/c_3$ monotonicity checks, and witness identities are re-checked with exact `fractions.Fraction` / `sympy` arithmetic (`max_abs_error == "0"`):
```bash
pip install -r verify/requirements.txt
python verify/run_verify.py
pytest verify/test_zero_one_xc_verify.py -v
```

### Manuscript Compilation
```bash
pdflatex paper/Main.tex
pdflatex paper/Main.tex
```

---

## 4. AI-Assistance and Methodology Disclosure

In the interest of complete scholarly transparency regarding attribution: exploratory proof design, numerical and rational verification probes in Python, the Lean 4.36.0 + Mathlib4 formalization, and the drafting of the manuscript text (`paper/Main.tex`) were predominantly AI-assisted under the direction of the author. The human author selected Section 7.3 Question 3 of `arXiv:2611.33631v2`, defined mathematical correctness standards and verification requirements, audited every exported theorem statement and proof hypothesis against the primary literature, and enforced scope boundaries and publication review throughout. **All mathematical claims and theorems presented in `paper/Main.tex` are independently and deterministically verified** by the Lean 4.36.0 kernel (typechecking against `mathlib4 v4.36.0` using only `propext`, `Classical.choice`, and `Quot.sound`, with zero `sorry`s) and the standalone exact `fractions.Fraction` / `sympy` verification suite (`max_abs_error = 0`).

---

## 5. Citation

- **Repository:** `https://github.com/kpcpark/zero-one-xc-nonadditivity`
- **Version DOI (v1.0.0):** `https://doi.org/10.5281/zenodo.24687463`
- **Concept DOI (All versions):** `https://doi.org/10.5281/zenodo.24687462`
- **Primary Open-Problem Source:** Minhao Liu, *Unbounded savings in the extension complexity of Cartesian products*, `arXiv:2611.33631v2` (2026).

```bibtex
@misc{Lee2026ZeroOneXC,
  author       = {Lee, Yoon-Jong},
  title        = {Non-Additivity of Extension Complexity for 0/1-Polytopes and Zero-Density Additivity},
  year         = {2026},
  howpublished = {Zenodo preprint and Lean 4 formalization},
  doi          = {10.5281/zenodo.24687463},
  url          = {https://github.com/kpcpark/zero-one-xc-nonadditivity}
}
```
