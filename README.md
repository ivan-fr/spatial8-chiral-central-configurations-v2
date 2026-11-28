# Chirality and Complete Asymmetry in the Spatial 8-Body Problem: Fifty-Six Machine-Certified Equal-Mass Central Configurations, Formal Perturbation Lower Bounds, and the Cube--Antiprism Twist Theorem

[![Verification CI](https://github.com/ivan-fr/spatial8-chiral-central-configurations-v2/actions/workflows/ci.yml/badge.svg)](https://github.com/ivan-fr/spatial8-chiral-central-configurations-v2/actions/workflows/ci.yml)

**Machine-verified formal proofs in Lean 4.36.0 + Mathlib4 (21 audited theorems)**, **homotopy-free polynomial certification via `pandsysroots v0.34.0`**, and **independent 250-digit `mpmath` verification** proving the existence of **strict chirality ($C_2$ and $C_1$) and complete asymmetry ($C_1$)** in the equal-mass spatial Newtonian $N$-body problem at **$N = 8$** — establishing an unconditional upper bound $\le 8$ on the 3D equal-mass chirality threshold (and exact onset at $N = 8$ conditional on the completeness of the 20 known equal-mass spatial 7-body classes).

---

## Key Discoveries & Formally Proved Theorems

### 1. Strict Chirality ($C_2$, $C_1$) and Complete Asymmetry ($C_1$) at Spatial $N = 8$

In the **planar** equal-mass $N$-body problem, Moczurad and Zgliczynski (2019) proved that every central configuration for $N \le 7$ has reflectional symmetry and that totally asymmetric equal-mass central configurations appear at **$N = 8$**.

In the **spatial (3D)** equal-mass $N$-body problem, Moczurad and Zgliczynski (2020) proved complete classifications for $N = 4$ ($1$ class), $N = 5$ ($4$ classes), and $N = 6$ ($9$ classes) — all rigorously achiral — and all $20$ machine-certified equal-mass spatial $7$-body classes known to date are also achiral (completeness at $N = 7$ remains an open numerical conjecture). At **$N = 8$**, we formally certify two strictly chiral equal-mass spatial central configurations:

- **`P27` ($C_1$, $|O(3)| = |SO(3)| = 1$, Morse index $4$, $U\sqrt{I} \approx 57.5730222267$):** **Totally asymmetric AND strictly chiral!** Its eight centroid-distance-squared values $\|q_i\|^2/I$ are pairwise strictly distinct (minimum adjacent gap $> 9.15 \times 10^{-4}$). Formally proved in Lean 4 (`p27_asymmetric_and_chiral`): **trivial full $O(3)$ point group `IsAsymmetric8` AND strict chirality `IsChiral8`**.
- **`P35` ($C_2$, $|O(3)| = |SO(3)| = 2$, Morse index $5$, $U\sqrt{I} \approx 58.8552289904$):** **Purely rotational chiral ($C_2$)!** Its eight $\|q_i\|^2/I$ values split into four strictly separated orbit pairs (minimum inter-pair gap $> 9.46 \times 10^{-3}$). Formally proved in Lean 4 (`p35_strictly_chiral`): **strict chirality `IsChiral8`** via exact elimination of all $2^4 = 16$ orbit-preserving candidate bijections.

### 2. Fifty-Six Machine-Certified Equal-Mass Spatial 8-Body Central Configurations & Formal Perturbation Lower Bounds (`Lean 4`)

In [`lean/Spatial8/FiftySixEqualMassCertified.lean`](lean/Spatial8/FiftySixEqualMassCertified.lean), we formally prove (`fifty_six_equal_mass_3D_8body_central_configurations`) the existence of **56 pairwise non-similar** (modulo uniform scaling $s > 0$, arbitrary orthogonal isometries $O(3)$, translations, and arbitrary body relabelings $S_8$), **strictly three-dimensional** (`Strictly3D8`), and **17-dimensionally nondegenerate** equal-mass spatial 8-body Newtonian central configurations (`P01`--`P56`) satisfying all 24 exact Cartesian equations (`IsNewtonian8CC`), separated by all $\binom{56}{2} = 1{,}540$ rational spectral cut witnesses (`allCuts56Valid_eq_true`).

In [`lean/Spatial8/Perturbation693528.lean`](lean/Spatial8/Perturbation693528.lean), rather than invoking the implicit function theorem only in prose, we **formally prove all four mass-perturbation lower bounds directly inside Lean 4.36.0** (using weighted 17-to-24 reconstruction, a $(3/4)$-contractive Banach–Krawczyk continuation, kernel-verified DFS stabilizer bounds across 11,187 interval checks, open persistence of chirality, and universal 2-to-1 reflection doubling `labeled_SO3_double_of_O3`). In an explicit open neighborhood of $(1,\dots,1)$:

1. **$\ge 56$ unlabeled $O(3)$-similarity classes** (`perturbation_56_unlabeled_O3_and_chiral_near_equal_mass`), with `P27(m)` remaining totally asymmetric & strictly chiral and `P35(m)` remaining strictly chiral.
2. **$\ge 58$ unlabeled oriented $SO(3)$-similarity classes** (`perturbation_58_unlabeled_SO3_near_equal_mass`), consisting of the 54 achiral classes plus the two mirror enantiomorphic pairs $\{\texttt{P27}^+, \texttt{P27}^-\}$ and $\{\texttt{P35}^+, \texttt{P35}^-\}$ — **breaking the 1:1 unlabeled $SO(3):O(3)$ ratio**.
3. **$\ge 693{,}528$ labeled configurations $\bmod\,O(3)$** (`perturbation_693528_labeled_O3_near_equal_mass`), summing $\sum_{k=1}^{56} 8! / |G_k^{O(3)}| = 693{,}528$.
4. **$\ge 1{,}387{,}056 = 2 \times 693{,}528$ labeled oriented configurations $\bmod\,SO(3)$** (`perturbation_1387056_labeled_SO3_near_equal_mass`), including **both** chiral enantiomorphs `±P27` ($2 \times 40{,}320 = 80{,}640$) and `±P35` ($2 \times 20{,}160 = 40{,}320$) — correcting the single-handedness sum $1{,}326{,}576$ from v1 and formally proving the universal 2:1 labeled ratio (`labeled_SO3_double_of_O3`).

*Honest scope note:* Our Lean 4 theorems formally prove the lower bounds $\ge 56$ ($\bmod\,O(3)$), $\ge 58$ ($\bmod\,SO(3)$), $\ge 693{,}528$ labeled ($\bmod\,O(3)$), and $\ge 1{,}387{,}056$ labeled ($\bmod\,SO(3)$) (and our 400,000-start numerical census discovered no 57th $O(3)$-class). A rigorous global upper-bound completeness proof ("exactly 56") in 17 dimensions remains an open problem, as does completeness of the 20 spatial $N = 7$ classes.

### 3. Exact Cube ($O_h$) vs Square Antiprism ($D_{4d}$) Twist & Energy Theorem (`Lean 4`)

In [`lean/Spatial8/CubeAntiprismTwist.lean`](lean/Spatial8/CubeAntiprismTwist.lean), we formally prove without any numerical approximations or `sorry`:

1. **Regular Cube 24-equation reconstruction & $D_{4h}$ uniqueness (`regular_cube_is_cc`, `regular_cube_unique_d4h`):** Across all $h > 0$, $h_{\text{cube}} = 1/\sqrt{2}$ is the unique equal-mass square-prism central configuration.
2. **Unique Square Antiprism, strictly flatter than the cube (`square_antiprism_exists_unique`):** Across all $h > 0$, there is a unique equal-mass square-antiprism central configuration with height $h_{\text{anti}}^* \in (0.676, 0.677) < 1/\sqrt{2}$ (to 250 digits: $h_{\text{anti}}^* = 0.676694817399777497\dots$).
3. **Exact twist instability vs stability (`cube_twist_unstable`, `antiprism_twist_stable`):**
   $$\left.\frac{\partial^2 U}{\partial \theta^2}\right|_{\text{Cube}} = 4\!\left(-\frac{1}{2\sqrt{2}} + \frac{3}{16} + \frac{1}{6\sqrt{6}}\right) \approx -0.392048 < 0, \qquad \left.\frac{\partial^2 U}{\partial \theta^2}\right|_{\text{Antiprism}} \approx +0.476840 > 0.$$
4. **Strict scale-invariant energy ordering (`antiprism_energy_lt_cube`):**
   $$U\sqrt{I}(\text{Square Antiprism}) < 55.72 < 55.83 < U\sqrt{I}(\text{Regular Cube}).$$

### 4. Homotopy-Free Polynomial Subsystem Certification (`pandsysroots v0.34.0`)

[`src/main.rs`](src/main.rs) executes 12 homotopy-free polynomial benchmarks via `pandsysroots v0.34.0` across four 8-body spatial families (`max24err <= 6.22e-15`; reference wall-clock times measured on an Apple M5 10-core CPU with `rustc --release` — timings depend on hardware, while all root certification counts are deterministic):

- **8/12 benchmarks achieve 100% COMPLETE complex root certification:**
  - Square Prism $D_{4h}$ equal mass: **`12/12` COMPLETE** (`0.002s`, Cube `P03`).
  - Square Antiprism $D_{4d}$ equal mass: **`12/12` COMPLETE** (`0.001s`, Global Min `P01`).
  - Dual Nested Tetrahedra $T_d$ at $m \in \{1, 0.2, 5\}$: **`16/16` COMPLETE** on all three (`0.001--0.004s`, Cube `P03` at $m=1$).
  - Aligned Nested Tetrahedra $T_d$ at $m \in \{1, 0.2, 5\}$: **`16/16` COMPLETE** on all three (`0.001--0.004s`, Nested Tet `P53` at $m=1$, $\rho^* \approx 0.4444786409$).
- **4/12 Hexagon + 2 Poles ($C_{6v}$) benchmarks** (partial affine bound `102/120`, `0.35--0.41s`): certify the `1 <-> 5` saddle-node cliff across $m^*_{C_{6v}} \approx 1.1520980623$, recovering `P07`, `P31`, and `P32` at equal mass $m = 1$, plus an asymmetric mass slice $(0.8, 0.3)$ yielding 5 distinct shapes.

---

## Repository Structure

```
.
|-- Cargo.toml                         # Rust crate depending on pandsysroots 0.34.0
|-- src/main.rs                        # 12 homotopy-free 8-body polynomial benchmarks
|-- verify_250digits.py                # Independent 250-digit mpmath verification
|-- lean/
|   |-- lean-toolchain                 # leanprover/lean4:v4.36.0
|   |-- lakefile.toml                  # Lean 4 package Spatial8
|   |-- Spatial8.lean                  # Root library import
|   `-- Spatial8/
|       |-- NewtonianModel8.lean       # 24-eq model, 17-to-24 reconstruction, IsChiral8, IsAsymmetric8
|       |-- BanachEngine.lean          # Generic d-dim Newton-Banach contraction & nondegeneracy
|       |-- CubeAntiprismTwist.lean    # Exact Cube vs Square Antiprism uniqueness, twist & energy
|       |-- Gauge17Cert.lean           # Pure-Int 17-DOF cert engine, AreSimilar8 cuts, chirality proofs
|       |-- CertsBatch1.lean..8.lean   # 8 parallel batches certifying all 56 polyhedra (P01..P56)
|       |-- FiftySixEqualMassCertified.lean  # Master 56-polyhedra theorem, 1,540 cuts, P27 & P35 theorems
|       |-- Perturbation693528.lean    # Formal perturbation theorems: 56 O(3), 58 SO(3), 693,528 O(3), 1,387,056 SO(3)
|       `-- Audit.lean                 # #print axioms audit of all 21 core theorems
|-- paper/
|   |-- Spatial8_Chiral_Central_Configurations.tex  # Pure-7-bit-ASCII AMS LaTeX preprint
|   `-- Spatial8_Chiral_Central_Configurations.pdf  # Compiled PDF
`-- .github/workflows/ci.yml           # 4-tier CI (Lean 4, Rust, Python 250-digit, LaTeX)
```

---

## Reproducing All Four Verification Tiers

```bash
# 1. Lean 4.36.0 formal proofs & 21-theorem axiom audit (zero sorry/admit/native_decide)
cd lean && lake exe cache get && lake build Spatial8 && lake env lean Spatial8/Audit.lean

# 2. Rust pandsysroots v0.34.0 homotopy-free 12-benchmark suite
cargo run --release

# 3. Independent 250-digit mpmath verification
python3 verify_250digits.py

# 4. Pure-7-bit-ASCII LaTeX preprint build
cd paper && tectonic Spatial8_Chiral_Central_Configurations.tex
```

## License

MIT License (see [`LICENSE`](LICENSE)).
