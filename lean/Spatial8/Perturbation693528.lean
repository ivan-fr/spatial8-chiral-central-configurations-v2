import Spatial8.FiftySixEqualMassCertified
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Formal Perturbation Theorems Near Equal Masses:
# 56 Unlabeled O(3), 58 Unlabeled SO(3), 693,528 Labeled O(3), and 1,387,056 Labeled SO(3)

Formalizes all perturbative lower bounds near equal masses directly inside Lean 4.36.0's kernel
(zero `sorry`, zero `admit`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`):

1. Defines exact labeled similarity relations `AreLabeledSimilarO3` (modulo uniform scaling,
   arbitrary orthogonal isometries `O(3)`, and translations, with fixed body labels) and
   `AreLabeledSimilarSO3` (proper rotations `SO(3)` preserving orientation), proves both
   faithfully capture rigid `O(3)` / `SO(3)` similarity actions, and proves the universal
   2-to-1 reflection doubling theorem `labeled_SO3_double_of_O3` for strictly 3D configurations.
2. Generalizes the 17-DOF gauge model (`gauge17PosM`, `force8M`, `gauge17FM`, `gauge17JacM`)
   and exact 17-to-24 Newtonian reconstruction (`gauge17_reconstruction_24eq_M`) to arbitrary
   positive mass vectors `m : Fin 8 → ℝ`.
3. Proves a kernel-verified analytic continuation / implicit-function theorem
   (`continue_cert_near_equal_mass`) from each certified equal-mass root `C : Gauge17Cert`
   via a `(3/4)`-contractive Banach–Krawczyk fixed-point argument (`banach_krawczyk_fin_34`).
4. Certifies via fast DFS backtracking in `decide +kernel` (11,187 interval comparisons total
   across all 56 polyhedra, split into 8 batches of 7) the exact stabilizer upper bounds
   `|Stab_O3(P_k)| ≤ |G_k|` for all `P01..P56`, using the already-certified `ndB` boxes.
5. Proves persistence of `IsAsymmetric8` (for `P27`) and `IsChiral8` (for both `P27` and `P35`)
   throughout an open mass neighborhood of `(1, ..., 1)`, and establishes all four main formal
   perturbation theorems:
   - `perturbation_56_unlabeled_O3_and_chiral_near_equal_mass`: ≥ 56 unlabeled O(3)-classes,
     with `P27(m)` totally asymmetric & strictly chiral and `P35(m)` strictly chiral.
   - `perturbation_58_unlabeled_SO3_near_equal_mass`: ≥ 58 unlabeled SO(3)-classes (including
     both chiral enantiomorphs `±P27(m)` and `±P35(m)`), breaking the 1:1 unlabeled ratio.
   - `perturbation_693528_labeled_O3_near_equal_mass`: ≥ 693,528 labeled CCs mod O(3).
   - `perturbation_1387056_labeled_SO3_near_equal_mass`: ≥ 1,387,056 (= 2 × 693,528) labeled
     CCs mod SO(3), restoring the exact universal 2:1 labeled ratio by including both chiral
     enantiomorphs `reflect3 ∘ P27` and `reflect3 ∘ P35`.
-/

open scoped BigOperators
open Set

namespace Spatial8

/-! ## Section 1: Exact Labeled Similarity (`O(3)` and `SO(3)`), Equivariance & 2-to-1 Doubling -/

/-- Two labeled 8-body 3D configurations are similar modulo uniform scaling `s > 0`,
arbitrary orthogonal isometries `O(3)` (rotations and reflections), and translations
(with **fixed** body labels) if their pairwise squared distances match up to `s`. -/
def AreLabeledSimilarO3 (p q : Fin 8 → Fin 3 → ℝ) : Prop :=
  ∃ s : ℝ, 0 < s ∧ ∀ i j : Fin 8, distSq (p i) (p j) = s * distSq (q i) (q j)

/-- Two labeled 8-body 3D configurations are oriented-similar modulo uniform scaling `s > 0`,
proper rotations `SO(3)`, and translations (with **fixed** body labels) if their pairwise
squared distances scale by `s` and all signed tetrahedron volumes scale by `(√s)^3`. -/
def AreLabeledSimilarSO3 (p q : Fin 8 → Fin 3 → ℝ) : Prop :=
  ∃ s : ℝ, 0 < s ∧
    (∀ i j : Fin 8, distSq (p i) (p j) = s * distSq (q i) (q j)) ∧
    (∀ a b c d : Fin 8,
      tetDet6 (p a) (p b) (p c) (p d) = (Real.sqrt s) ^ 3 * tetDet6 (q a) (q b) (q c) (q d))

lemma areLabeledSimilarO3_refl (q : Fin 8 → Fin 3 → ℝ) : AreLabeledSimilarO3 q q :=
  ⟨1, one_pos, fun _ _ => by simp⟩

lemma areLabeledSimilarO3_symm {p q : Fin 8 → Fin 3 → ℝ} (h : AreLabeledSimilarO3 p q) :
    AreLabeledSimilarO3 q p := by
  rcases h with ⟨s, hs, hd⟩
  exact ⟨s⁻¹, inv_pos.mpr hs, fun i j => by rw [hd i j, inv_mul_cancel_left₀ hs.ne']⟩

lemma areLabeledSimilarO3_trans {p q r : Fin 8 → Fin 3 → ℝ}
    (h1 : AreLabeledSimilarO3 p q) (h2 : AreLabeledSimilarO3 q r) :
    AreLabeledSimilarO3 p r := by
  rcases h1 with ⟨s1, hs1, hd1⟩
  rcases h2 with ⟨s2, hs2, hd2⟩
  exact ⟨s1 * s2, mul_pos hs1 hs2, fun i j => by rw [hd1 i j, hd2 i j, mul_assoc]⟩

lemma areLabeledSimilarSO3_refl (q : Fin 8 → Fin 3 → ℝ) : AreLabeledSimilarSO3 q q :=
  ⟨1, one_pos, fun _ _ => by simp, fun _ _ _ _ => by simp⟩

lemma areLabeledSimilarSO3_symm {p q : Fin 8 → Fin 3 → ℝ} (h : AreLabeledSimilarSO3 p q) :
    AreLabeledSimilarSO3 q p := by
  rcases h with ⟨s, hs, hd, ht⟩
  refine ⟨s⁻¹, inv_pos.mpr hs, fun i j => by rw [hd i j, inv_mul_cancel_left₀ hs.ne'], fun a b c d => ?_⟩
  rw [ht a b c d, Real.sqrt_inv, inv_pow]
  have hsq : (Real.sqrt s) ^ 3 ≠ 0 := by positivity
  rw [inv_mul_cancel_left₀ hsq]

lemma areLabeledSimilarSO3_trans {p q r : Fin 8 → Fin 3 → ℝ}
    (h1 : AreLabeledSimilarSO3 p q) (h2 : AreLabeledSimilarSO3 q r) :
    AreLabeledSimilarSO3 p r := by
  rcases h1 with ⟨s1, hs1, hd1, ht1⟩
  rcases h2 with ⟨s2, hs2, hd2, ht2⟩
  refine ⟨s1 * s2, mul_pos hs1 hs2, fun i j => by rw [hd1 i j, hd2 i j, mul_assoc], fun a b c d => ?_⟩
  rw [ht1 a b c d, ht2 a b c d, Real.sqrt_mul hs1.le, mul_pow, mul_assoc]

lemma areSimilar8_trans {p q r : Fin 8 → Fin 3 → ℝ}
    (h1 : AreSimilar8 p q) (h2 : AreSimilar8 q r) : AreSimilar8 p r := by
  rcases h1 with ⟨s1, σ1, hs1, hd1⟩
  rcases h2 with ⟨s2, σ2, hs2, hd2⟩
  refine ⟨s1 * s2, σ2.trans σ1, mul_pos hs1 hs2, fun i j => ?_⟩
  simp only [Equiv.trans_apply]
  rw [hd1 (σ2 i) (σ2 j), hd2 i j, mul_assoc]

lemma areSimilar8_of_directlySimilar8 {p q : Fin 8 → Fin 3 → ℝ} (h : AreDirectlySimilar8 p q) :
    AreSimilar8 p q := by
  rcases h with ⟨s, R, t, σ, hs, ⟨hO, _⟩, hmap⟩
  refine ⟨s ^ 2, σ, sq_pos_of_pos hs, fun i j => ?_⟩
  have hi : p (σ i) = fun d => s * mulVec3 R (q i) d + t d := funext (hmap i)
  have hj : p (σ j) = fun d => s * mulVec3 R (q j) d + t d := funext (hmap j)
  rw [hi, hj, distSq_apply_orth hO s t (q i) (q j)]

lemma areSimilar8_reflect3_left (q : Fin 8 → Fin 3 → ℝ) :
    AreSimilar8 (fun i => reflect3 (q i)) q :=
  ⟨1, Equiv.refl _, one_pos, fun i j => by simp [distSq_reflect3]⟩

lemma areSimilar8_of_labeledO3 {p q : Fin 8 → Fin 3 → ℝ} (h : AreLabeledSimilarO3 p q) :
    AreSimilar8 p q := by
  rcases h with ⟨s, hs, hd⟩
  exact ⟨s, Equiv.refl _, hs, fun i j => hd i j⟩

lemma areLabeledSimilarO3_of_SO3 {p q : Fin 8 → Fin 3 → ℝ} (h : AreLabeledSimilarSO3 p q) :
    AreLabeledSimilarO3 p q := by
  rcases h with ⟨s, hs, hd, _⟩
  exact ⟨s, hs, hd⟩

lemma areDirectlySimilar8_symm {p q : Fin 8 → Fin 3 → ℝ} (h : AreDirectlySimilar8 p q) :
    AreDirectlySimilar8 q p := by
  rcases h with ⟨s, R, t, σ, hs, ⟨hO, hdetR⟩, hmap⟩
  -- For `R ∈ SO(3)`, `Rᵀ R = I` and `det R = 1`, hence `R Rᵀ = I` and `det Rᵀ = 1`.
  let RM : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of R
  have hRtR : RM.transpose * RM = 1 := by
    ext a b
    simp only [RM, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
    exact hO a b
  have hRRt : RM * RM.transpose = 1 := mul_eq_one_comm.mp hRtR
  let RT : Fin 3 → Fin 3 → ℝ := fun a b => R b a
  have hORT : IsOrthogonal3 RT := by
    intro a b
    have h := congrFun (congrFun hRRt a) b
    simpa [RM, RT, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply] using h
  have hdetRT : det3 RT = 1 := by
    have : det3 RT = det3 R := by unfold det3 RT; ring
    rw [this, hdetR]
  have hmul_cancel : ∀ v : Fin 3 → ℝ, ∀ a : Fin 3, mulVec3 RT (mulVec3 R v) a = v a := by
    intro v a
    have h := congrFun (congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M.mulVec v) hRtR) a
    rw [Matrix.one_mulVec] at h
    have heq : (RM.transpose * RM).mulVec v a = mulVec3 RT (mulVec3 R v) a := by
      simp only [RM, RT, mulVec3, Matrix.mulVec, dotProduct, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_three]
      ring
    rwa [← heq]
  refine ⟨s⁻¹, RT, fun a => -(s⁻¹ * mulVec3 RT t a), σ.symm, inv_pos.mpr hs, ⟨hORT, hdetRT⟩, fun i d => ?_⟩
  have h1 : p i = fun c => s * mulVec3 R (q (σ.symm i)) c + t c := by
    ext c; have hm := hmap (σ.symm i) c; simpa using hm
  have hlin : mulVec3 RT (p i) d = s * mulVec3 RT (mulVec3 R (q (σ.symm i))) d + mulVec3 RT t d := by
    rw [h1]; unfold mulVec3; simp only [Fin.sum_univ_three]; ring
  rw [hlin, hmul_cancel (q (σ.symm i)) d]
  have hs0 : s ≠ 0 := hs.ne'
  field_simp [hs0]
  ring

private lemma distSq_rigid (q : Fin 8 → Fin 3 → ℝ) (c : ℝ)
    (R : Matrix (Fin 3) (Fin 3) ℝ) (hR : R.transpose * R = 1) (t : Fin 3 → ℝ) (i j : Fin 8) :
    distSq (fun d => c * R.mulVec (q i) d + t d) (fun d => c * R.mulVec (q j) d + t d) =
      c ^ 2 * distSq (q i) (q j) := by
  have hvec : ∀ d : Fin 3, (c * R.mulVec (q i) d + t d) - (c * R.mulVec (q j) d + t d) =
      c * R.mulVec (fun k => q i k - q j k) d := by
    intro d; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
  unfold distSq; simp_rw [hvec]
  have horth : ∀ v : Fin 3 → ℝ, ∑ d : Fin 3, (R.mulVec v d) ^ 2 = ∑ d : Fin 3, (v d) ^ 2 := by
    intro v
    have hdot : dotProduct (R.mulVec v) (R.mulVec v) = dotProduct v ((R.transpose * R).mulVec v) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
      ring
    rw [hR, Matrix.one_mulVec] at hdot
    simpa [dotProduct, sq] using hdot
  have hscale : ∑ d : Fin 3, (c * R.mulVec (fun k => q i k - q j k) d) ^ 2 =
      c ^ 2 * ∑ d : Fin 3, (R.mulVec (fun k => q i k - q j k) d) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by ring
  rw [hscale, horth]

/-- Faithfulness: every rigid similarity `p i = c • R(q i) + t` with `c > 0`, `R ∈ O(3)`
satisfies `AreLabeledSimilarO3 p q`. -/
theorem areLabeledSimilarO3_of_rigid (q : Fin 8 → Fin 3 → ℝ) (c : ℝ) (hc : 0 < c)
    (R : Matrix (Fin 3) (Fin 3) ℝ) (hR : R.transpose * R = 1) (t : Fin 3 → ℝ) :
    AreLabeledSimilarO3 (fun i d => c * R.mulVec (q i) d + t d) q :=
  ⟨c ^ 2, sq_pos_of_pos hc, fun i j => distSq_rigid q c R hR t i j⟩

/-- Faithfulness: every oriented rigid similarity `p i = c • R(q i) + t` with `c > 0`,
`R ∈ SO(3)` (`Rᵀ R = 1` and `det R = 1`) satisfies `AreLabeledSimilarSO3 p q`. -/
theorem areLabeledSimilarSO3_of_rigid (q : Fin 8 → Fin 3 → ℝ) (c : ℝ) (hc : 0 < c)
    (R : Matrix (Fin 3) (Fin 3) ℝ) (hR : R.transpose * R = 1) (hdet : R.det = 1) (t : Fin 3 → ℝ) :
    AreLabeledSimilarSO3 (fun i d => c * R.mulVec (q i) d + t d) q := by
  refine ⟨c ^ 2, sq_pos_of_pos hc, fun i j => distSq_rigid q c R hR t i j, fun a b c' d => ?_⟩
  rw [Real.sqrt_sq hc.le]
  have hdet_eq : R.det =
      R 0 0 * (R 1 1 * R 2 2 - R 1 2 * R 2 1)
      - R 0 1 * (R 1 0 * R 2 2 - R 1 2 * R 2 0)
      + R 0 2 * (R 1 0 * R 2 1 - R 1 1 * R 2 0) := by
    rw [Matrix.det_fin_three]; ring
  have hmul : tetDet6 (fun k => c * R.mulVec (q a) k + t k)
                      (fun k => c * R.mulVec (q b) k + t k)
                      (fun k => c * R.mulVec (q c') k + t k)
                      (fun k => c * R.mulVec (q d) k + t k) =
      c ^ 3 * (R 0 0 * (R 1 1 * R 2 2 - R 1 2 * R 2 1)
               - R 0 1 * (R 1 0 * R 2 2 - R 1 2 * R 2 0)
               + R 0 2 * (R 1 0 * R 2 1 - R 1 1 * R 2 0)) *
        tetDet6 (q a) (q b) (q c') (q d) := by
    simp only [tetDet6, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring
  rw [hmul, ← hdet_eq, hdet, mul_one]

/-- Permuting body labels by `σ ∈ S_8` turns a central configuration for `m ∘ σ.symm`
into a central configuration for `m`. -/
lemma isNewtonian8CC_comp_perm {q : Fin 8 → Fin 3 → ℝ} {m : Fin 8 → ℝ} {lam : ℝ}
    (σ : Equiv.Perm (Fin 8))
    (hcc : IsNewtonian8CC q (fun i => m (σ.symm i)) lam) :
    IsNewtonian8CC (fun i => q (σ i)) m lam := by
  rcases hcc with ⟨hlam, hcf, heq⟩
  refine ⟨hlam, fun i j hij => hcf (σ i) (σ j) (fun h => hij (σ.injective h)), fun i d => ?_⟩
  have hi := heq (σ i) d
  have hsum1 : (∑ j : Fin 8, if j = σ i then 0 else m (σ.symm j) * (q (σ i) d - q j d) * invCube (distSq (q (σ i)) (q j))) =
      (∑ j : Fin 8, if j = i then 0 else m j * (q (σ i) d - q (σ j) d) * invCube (distSq (q (σ i)) (q (σ j)))) := by
    rw [← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [σ.injective.eq_iff, Equiv.symm_apply_apply]
  have hsum2 : (∑ k : Fin 8, m (σ.symm k) * q k d) = ∑ k : Fin 8, m k * q (σ k) d := by
    rw [← Equiv.sum_comp σ]; refine Finset.sum_congr rfl fun k _ => by simp
  have hsum3 : (∑ k : Fin 8, m (σ.symm k)) = ∑ k : Fin 8, m k := by
    rw [← Equiv.sum_comp σ]; refine Finset.sum_congr rfl fun k _ => by simp
  rw [hsum1, hsum2, hsum3] at hi
  exact hi

/-- Reflecting `q ↦ reflect3 ∘ q` preserves all 24 weighted Cartesian Newtonian equations for the
**exact same** mass vector `m` and multiplier `lam`! -/
lemma isNewtonian8CC_reflect3 {q : Fin 8 → Fin 3 → ℝ} {m : Fin 8 → ℝ} {lam : ℝ}
    (hcc : IsNewtonian8CC q m lam) :
    IsNewtonian8CC (fun i => reflect3 (q i)) m lam := by
  rcases hcc with ⟨hlam, hcf, heq⟩
  refine ⟨hlam, fun i j hij => by rw [distSq_reflect3]; exact hcf i j hij, fun i d => ?_⟩
  have hid := heq i d
  simp_rw [distSq_reflect3]
  fin_cases d
  · simpa [reflect3] using heq i 0
  · simpa [reflect3] using heq i 1
  · have hid2 := heq i 2
    simp only [reflect3]
    have h1 : (∑ j : Fin 8, if j = i then (0 : ℝ) else m j * (-q i 2 - -q j 2) * invCube (distSq (q i) (q j))) =
        -(∑ j : Fin 8, if j = i then (0 : ℝ) else m j * (q i 2 - q j 2) * invCube (distSq (q i) (q j))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    have h2 : (∑ k : Fin 8, m k * -q k 2) = -(∑ k : Fin 8, m k * q k 2) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [h1, h2, hid2]
    ring

lemma strictly3D8_comp_perm {q : Fin 8 → Fin 3 → ℝ} (σ : Equiv.Perm (Fin 8))
    (h3d : Strictly3D8 q) : Strictly3D8 (fun i => q (σ i)) := by
  rcases h3d with ⟨a, b, c, d, hdet⟩
  exact ⟨σ.symm a, σ.symm b, σ.symm c, σ.symm d, by simpa using hdet⟩

lemma strictly3D8_reflect3 {q : Fin 8 → Fin 3 → ℝ} (h3d : Strictly3D8 q) :
    Strictly3D8 (fun i => reflect3 (q i)) := by
  rcases h3d with ⟨a, b, c, d, hdet⟩
  exact ⟨a, b, c, d, by rw [tetDet6_reflect3]; exact neg_ne_zero.mpr hdet⟩

/-- **Universal 2-to-1 Reflection Doubling Theorem (`labeled_SO3_double_of_O3`):**
For ANY strictly 3D configuration `q`, `q` and its mirror image `reflect3 ∘ q` are NEVER
labeled-`SO(3)`-similar (reflection flips the sign of `tetDet6 ≠ 0`), while `reflect3 ∘ q`
remains a valid central configuration for the exact same mass vector `m`. Consequently, any
family of `N` strictly 3D central configurations pairwise non-labeled-`O(3)`-similar yields
`2 * N` strictly 3D central configurations pairwise non-labeled-`SO(3)`-similar! -/
theorem labeled_SO3_double_of_O3 {N : ℕ} {m : Fin 8 → ℝ}
    (q : Fin N → Fin 8 → Fin 3 → ℝ) (lam : Fin N → ℝ)
    (hcc : ∀ a : Fin N, IsNewtonian8CC (q a) m (lam a))
    (h3d : ∀ a : Fin N, Strictly3D8 (q a))
    (hsep : ∀ a b : Fin N, a ≠ b → ¬ AreLabeledSimilarO3 (q a) (q b)) :
    ∃ (q' : Fin (2 * N) → Fin 8 → Fin 3 → ℝ) (lam' : Fin (2 * N) → ℝ),
      (∀ a : Fin (2 * N), IsNewtonian8CC (q' a) m (lam' a)) ∧
      (∀ a : Fin (2 * N), Strictly3D8 (q' a)) ∧
      (∀ a b : Fin (2 * N), a ≠ b → ¬ AreLabeledSimilarSO3 (q' a) (q' b)) := by
  let q' : Fin (2 * N) → Fin 8 → Fin 3 → ℝ := fun idx =>
    if h : idx.val < N then q ⟨idx.val, h⟩
    else fun i => reflect3 (q ⟨idx.val - N, by omega⟩ i)
  let lam' : Fin (2 * N) → ℝ := fun idx =>
    if h : idx.val < N then lam ⟨idx.val, h⟩ else lam ⟨idx.val - N, by omega⟩
  have hO3_refl_left : ∀ p r : Fin 8 → Fin 3 → ℝ,
      AreLabeledSimilarO3 (fun i => reflect3 (p i)) r → AreLabeledSimilarO3 p r := by
    rintro p r ⟨s, hs, hd⟩
    exact ⟨s, hs, fun i j => by have := hd i j; rwa [distSq_reflect3] at this⟩
  have hO3_refl_right : ∀ p r : Fin 8 → Fin 3 → ℝ,
      AreLabeledSimilarO3 p (fun i => reflect3 (r i)) → AreLabeledSimilarO3 p r := by
    rintro p r ⟨s, hs, hd⟩
    exact ⟨s, hs, fun i j => by have := hd i j; rwa [distSq_reflect3] at this⟩
  have hnot_self_refl : ∀ p : Fin 8 → Fin 3 → ℝ, Strictly3D8 p →
      ¬ AreLabeledSimilarSO3 p (fun i => reflect3 (p i)) := by
    rintro p ⟨a, b, c, d, hdet⟩ ⟨s, hs, _, htet⟩
    have ht := htet a b c d
    rw [tetDet6_reflect3] at ht
    have hpos : 0 < (Real.sqrt s) ^ 3 := by positivity
    have hmul : (1 + (Real.sqrt s) ^ 3) * tetDet6 (p a) (p b) (p c) (p d) = 0 := by linarith
    exact hdet ((mul_eq_zero.mp hmul).resolve_left (by linarith))
  refine ⟨q', lam', ?_, ?_, ?_⟩
  · intro idx; dsimp only [q', lam']; split_ifs with h
    · exact hcc ⟨idx.val, h⟩
    · exact isNewtonian8CC_reflect3 (hcc ⟨idx.val - N, by omega⟩)
  · intro idx; dsimp only [q']; split_ifs with h
    · exact h3d ⟨idx.val, h⟩
    · exact strictly3D8_reflect3 (h3d ⟨idx.val - N, by omega⟩)
  · intro a b hne hsim
    dsimp only [q'] at hsim
    split_ifs at hsim with ha hb hb
    · have hne' : (⟨a.val, ha⟩ : Fin N) ≠ ⟨b.val, hb⟩ :=
        fun h => hne (Fin.ext (congrArg (fun x : Fin N => x.val) h))
      exact hsep _ _ hne' (areLabeledSimilarO3_of_SO3 hsim)
    · by_cases heq : a.val = b.val - N
      · have hfin : (⟨a.val, ha⟩ : Fin N) = ⟨b.val - N, by omega⟩ := Fin.ext heq
        rw [hfin] at hsim
        exact hnot_self_refl _ (h3d ⟨b.val - N, by omega⟩) hsim
      · have hne' : (⟨a.val, ha⟩ : Fin N) ≠ ⟨b.val - N, by omega⟩ := fun h => heq (congrArg Fin.val h)
        exact hsep _ _ hne' (hO3_refl_right _ _ (areLabeledSimilarO3_of_SO3 hsim))
    · by_cases heq : a.val - N = b.val
      · have hfin : (⟨a.val - N, by omega⟩ : Fin N) = ⟨b.val, hb⟩ := Fin.ext heq
        rw [hfin] at hsim
        exact hnot_self_refl _ (h3d ⟨b.val, hb⟩) (areLabeledSimilarSO3_symm hsim)
      · have hne' : (⟨a.val - N, by omega⟩ : Fin N) ≠ ⟨b.val, hb⟩ := fun h => heq (congrArg Fin.val h)
        exact hsep _ _ hne' (hO3_refl_left _ _ (areLabeledSimilarO3_of_SO3 hsim))
    · have hne' : (⟨a.val - N, by omega⟩ : Fin N) ≠ ⟨b.val - N, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; exact hne (Fin.ext (by omega))
      exact hsep _ _ hne' (hO3_refl_left _ _ (hO3_refl_right _ _ (areLabeledSimilarO3_of_SO3 hsim)))

/-! ## Section 2: `(3/4)`-Contractive Banach Engine & Weighted 17-DOF Model -/

/-- If `‖I - A * M‖_∞ ≤ 3/4`, then `M` is injective (`M v = 0 → v = 0`). -/
theorem matrix_injective_of_contraction_34 {d : ℕ}
    (A M : Fin d → Fin d → ℝ)
    (hcontr : ∀ i : Fin d,
      ∑ j : Fin d, |(if i = j then (1 : ℝ) else 0) - ∑ k : Fin d, A i k * M k j| ≤ 3 / 4)
    (v : Fin d → ℝ) (hMv : ∀ k : Fin d, ∑ j : Fin d, M k j * v j = 0) :
    v = 0 := by
  have hv_le : ∀ i : Fin d, |v i| ≤ (3 / 4 : ℝ) * dist v 0 := by
    intro i
    have h0 : ∑ k : Fin d, A i k * (∑ j : Fin d, M k j * v j) = 0 := by
      apply Finset.sum_eq_zero; intro k _; rw [hMv k, mul_zero]
    have hrew : v i = ∑ j : Fin d, ((if i = j then (1 : ℝ) else 0) - ∑ k : Fin d, A i k * M k j) * v j := by
      have h1 : ∑ j : Fin d, (if i = j then (1 : ℝ) else 0) * v j = v i := by simp
      have h2 : ∑ j : Fin d, (∑ k : Fin d, A i k * M k j) * v j = 0 := by
        rw [← h0]; simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]; rw [Finset.sum_comm]
      have hsub : ∑ j : Fin d, ((if i = j then (1 : ℝ) else 0) - ∑ k : Fin d, A i k * M k j) * v j =
          (∑ j : Fin d, (if i = j then (1 : ℝ) else 0) * v j) -
          (∑ j : Fin d, (∑ k : Fin d, A i k * M k j) * v j) := by
        rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro j _; ring
      rw [hsub, h1, h2, sub_zero]
    rw [hrew]
    calc |∑ j : Fin d, ((if i = j then (1 : ℝ) else 0) - ∑ k : Fin d, A i k * M k j) * v j|
        ≤ ∑ j : Fin d, |((if i = j then (1 : ℝ) else 0) - ∑ k : Fin d, A i k * M k j) * v j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin d, |(if i = j then (1 : ℝ) else 0) - ∑ k : Fin d, A i k * M k j| * |v j| := by
          apply Finset.sum_congr rfl; intro j _; exact abs_mul _ _
      _ ≤ ∑ j : Fin d, |(if i = j then (1 : ℝ) else 0) - ∑ k : Fin d, A i k * M k j| * dist v 0 := by
          apply Finset.sum_le_sum; intro j _
          have hvj : |v j| ≤ dist v 0 := by simpa using abs_sub_le_dist_pi v 0 j
          exact mul_le_mul_of_nonneg_left hvj (abs_nonneg _)
      _ = (∑ j : Fin d, |(if i = j then (1 : ℝ) else 0) - ∑ k : Fin d, A i k * M k j|) * dist v 0 := by
          rw [← Finset.sum_mul]
      _ ≤ (3 / 4 : ℝ) * dist v 0 := mul_le_mul_of_nonneg_right (hcontr i) dist_nonneg
  have hdist : dist v 0 ≤ (3 / 4 : ℝ) * dist v 0 := by
    apply dist_pi_le_of_forall (by positivity)
    intro i; simpa using hv_le i
  exact dist_eq_zero.mp (le_antisymm (by linarith) dist_nonneg)

/-- `(3/4)`-contractive Newton–Banach / Krawczyk fixed-point theorem on `closedBox x0 δ`. -/
theorem banach_krawczyk_fin_34 {d : ℕ}
    (F : (Fin d → ℝ) → (Fin d → ℝ))
    (J : (Fin d → ℝ) → Fin d → Fin d → ℝ)
    (x0 : Fin d → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (A B0 : Fin d → Fin d → ℝ)
    (hderiv : ∀ x ∈ closedBox x0 δ, ∀ y ∈ closedBox x0 δ, ∀ i : Fin d, ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s => F (fun j => x j + s * (y j - x j)) i)
        (∑ j : Fin d, J (fun j => x j + t * (y j - x j)) i j * (y j - x j)) t)
    (hcenter : ∀ i : Fin d, |∑ k : Fin d, A i k * F x0 k| ≤ δ / 4)
    (hcontr : ∀ x ∈ closedBox x0 δ, ∀ i : Fin d,
      ∑ j : Fin d, |(if i = j then (1 : ℝ) else 0) - ∑ k : Fin d, A i k * J x k j| ≤ 3 / 4)
    (hinv : ∀ i : Fin d,
      ∑ j : Fin d, |(if i = j then (1 : ℝ) else 0) - ∑ k : Fin d, B0 i k * A k j| ≤ 1 / 2) :
    ∃ x ∈ closedBox x0 δ, F x = 0 ∧ (∀ v : Fin d → ℝ, (∀ k : Fin d, ∑ j : Fin d, J x k j * v j = 0) → v = 0) := by
  let T : (Fin d → ℝ) → (Fin d → ℝ) := fun x i => x i - ∑ k : Fin d, A i k * F x k
  have hlip : ∀ x ∈ closedBox x0 δ, ∀ y ∈ closedBox x0 δ, dist (T y) (T x) ≤ (3 / 4 : ℝ) * dist y x := by
    intro x hx y hy
    apply dist_pi_le_of_forall (by positivity)
    intro i
    let g : ℝ → ℝ := fun s => T (fun j => x j + s * (y j - x j)) i
    have hg0 : g 0 = T x i := by simp [g, T]
    have hg1 : g 1 = T y i := by simp [g, T]
    have hg_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivAt g (∑ j : Fin d,
          ((if i = j then (1 : ℝ) else 0) - ∑ k : Fin d, A i k * J (fun l => x l + t * (y l - x l)) k j) *
          (y j - x j)) t := by
      intro t ht
      have hlin : HasDerivAt (fun s : ℝ => x i + s * (y i - x i)) (y i - x i) t := by
        simpa using ((hasDerivAt_id t).mul_const (y i - x i)).const_add (x i)
      have hsum : HasDerivAt (fun s : ℝ => ∑ k : Fin d, A i k * F (fun j => x j + s * (y j - x j)) k)
          (∑ k : Fin d, A i k * ∑ j : Fin d, J (fun l => x l + t * (y l - x l)) k j * (y j - x j)) t := by
        exact HasDerivAt.fun_sum fun k _ => (hderiv x hx y hy k t ht).const_mul (A i k)
      have hsub := hlin.sub hsum
      refine hsub.congr_deriv ?_
      have h1 : y i - x i = ∑ j : Fin d, (if i = j then (1 : ℝ) else 0) * (y j - x j) := by simp
      have h2 : ∑ k : Fin d, A i k * ∑ j : Fin d, J (fun l => x l + t * (y l - x l)) k j * (y j - x j) =
          ∑ j : Fin d, (∑ k : Fin d, A i k * J (fun l => x l + t * (y l - x l)) k j) * (y j - x j) := by
        simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]
      rw [h1, h2, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro j _; ring
    have hg_bound : ∀ t ∈ Icc (0 : ℝ) 1, ‖deriv g t‖ ≤ (3 / 4 : ℝ) * dist y x := by
      intro t ht
      rw [(hg_deriv t ht).deriv, Real.norm_eq_abs]
      have hpt : (fun l => x l + t * (y l - x l)) ∈ closedBox x0 δ :=
        closedBox_convex_seg hx hy ht.1 ht.2
      calc |∑ j : Fin d, ((if i = j then (1 : ℝ) else 0) -
              ∑ k : Fin d, A i k * J (fun l => x l + t * (y l - x l)) k j) * (y j - x j)|
          ≤ ∑ j : Fin d, |((if i = j then (1 : ℝ) else 0) -
              ∑ k : Fin d, A i k * J (fun l => x l + t * (y l - x l)) k j) * (y j - x j)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : Fin d, |(if i = j then (1 : ℝ) else 0) -
              ∑ k : Fin d, A i k * J (fun l => x l + t * (y l - x l)) k j| * |y j - x j| := by
            apply Finset.sum_congr rfl; intro j _; exact abs_mul _ _
        _ ≤ ∑ j : Fin d, |(if i = j then (1 : ℝ) else 0) -
              ∑ k : Fin d, A i k * J (fun l => x l + t * (y l - x l)) k j| * dist y x := by
            apply Finset.sum_le_sum; intro j _
            exact mul_le_mul_of_nonneg_left (abs_sub_le_dist_pi y x j) (abs_nonneg _)
        _ = (∑ j : Fin d, |(if i = j then (1 : ℝ) else 0) -
              ∑ k : Fin d, A i k * J (fun l => x l + t * (y l - x l)) k j|) * dist y x := by
            rw [← Finset.sum_mul]
        _ ≤ (3 / 4 : ℝ) * dist y x :=
            mul_le_mul_of_nonneg_right (hcontr _ hpt i) dist_nonneg
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun t ht => (hg_deriv t ht).differentiableAt)
      hg_bound (convex_Icc (0 : ℝ) 1) (by norm_num : (0 : ℝ) ∈ Icc (0 : ℝ) 1) (by norm_num : (1 : ℝ) ∈ Icc (0 : ℝ) 1)
    rw [hg1, hg0, Real.norm_eq_abs, sub_zero, Real.norm_eq_abs, abs_one, mul_one] at hmvt
    exact hmvt
  have hx0_mem : x0 ∈ closedBox x0 δ := fun i => by simp [hδ.le]
  have hself : ∀ x ∈ closedBox x0 δ, T x ∈ closedBox x0 δ := by
    intro x hx i
    have h1 : |T x i - T x0 i| ≤ (3 / 4 : ℝ) * dist x x0 :=
      le_trans (abs_sub_le_dist_pi (T x) (T x0) i) (hlip x0 hx0_mem x hx)
    have hdx : dist x x0 ≤ δ := dist_pi_le_of_forall hδ.le hx
    have h2 : |T x0 i - x0 i| ≤ δ / 4 := by
      have : T x0 i - x0 i = -(∑ k : Fin d, A i k * F x0 k) := by simp [T]
      rw [this, abs_neg]; exact hcenter i
    have htri : |T x i - x0 i| ≤ |T x i - T x0 i| + |T x0 i - x0 i| := by
      have : T x i - x0 i = (T x i - T x0 i) + (T x0 i - x0 i) := by ring
      rw [this]; exact abs_add_le _ _
    linarith
  let BType := {x : Fin d → ℝ // x ∈ closedBox x0 δ}
  have _ : CompleteSpace BType := (closedBox_isClosed x0 δ).completeSpace_coe
  let Tsub : BType → BType := fun x => ⟨T x.1, hself x.1 x.2⟩
  have hcontract : ContractingWith ⟨(3 / 4 : ℝ), by norm_num⟩ Tsub := by
    refine ⟨NNReal.coe_lt_coe.mp (show ((3 / 4 : ℝ) < 1) by norm_num), ?_⟩
    apply LipschitzWith.of_dist_le_mul
    intro x y
    exact hlip y.1 y.2 x.1 x.2
  have hfin : edist (⟨x0, hx0_mem⟩ : BType) (Tsub ⟨x0, hx0_mem⟩) ≠ ⊤ := edist_ne_top _ _
  rcases hcontract.exists_fixedPoint ⟨x0, hx0_mem⟩ hfin with ⟨⟨xstar, hxstar_mem⟩, hfix, _, _⟩
  have hAF : ∀ i : Fin d, ∑ k : Fin d, A i k * F xstar k = 0 := by
    intro i
    have hi : T xstar i = xstar i := congrFun (congrArg Subtype.val hfix) i
    dsimp [T] at hi
    linarith
  have hFzero : F xstar = 0 := matrix_injective_of_contraction B0 A hinv (F xstar) hAF
  have hnondeg : ∀ v : Fin d → ℝ, (∀ k : Fin d, ∑ j : Fin d, J xstar k j * v j = 0) → v = 0 :=
    matrix_injective_of_contraction_34 A (J xstar) (hcontr xstar hxstar_mem)
  exact ⟨xstar, hxstar_mem, hFzero, hnondeg⟩

/-- Mass-weighted gravitational force on body `i`, coordinate `d`. -/
noncomputable def force8M (q : Fin 8 → Fin 3 → ℝ) (m : Fin 8 → ℝ) (i : Fin 8) (d : Fin 3) : ℝ :=
  ∑ j : Fin 8, if j = i then 0 else m j * (q i d - q j d) * invCube (distSq (q i) (q j))

lemma force8M_one (q : Fin 8 → Fin 3 → ℝ) (i : Fin 8) (d : Fin 3) :
    force8M q (fun _ => 1) i d = force8 q i d := by
  unfold force8M force8; refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring

lemma sum_m_force8M_eq_zero (q : Fin 8 → Fin 3 → ℝ) (m : Fin 8 → ℝ) (d : Fin 3) :
    ∑ i : Fin 8, m i * force8M q m i d = 0 := by
  unfold force8M
  let term : Fin 8 → Fin 8 → ℝ := fun i j =>
    if j = i then 0 else m i * m j * (q i d - q j d) * invCube (distSq (q i) (q j))
  have hrew : ∀ i : Fin 8, m i * (∑ j : Fin 8, if j = i then 0 else m j * (q i d - q j d) * invCube (distSq (q i) (q j))) =
      ∑ j : Fin 8, term i j := by
    intro i; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : j = i <;> simp [term, h]; ring
  simp_rw [hrew]
  have hskew : ∀ i j : Fin 8, term i j + term j i = 0 := by
    intro i j; by_cases hij : j = i
    · subst hij; simp [term]
    · have hji : i ≠ j := Ne.symm hij
      simp only [term, hij, hji, ↓reduceIte, distSq_symm (q j) (q i)]; ring
  have h2 : (∑ i : Fin 8, ∑ j : Fin 8, term i j) + (∑ i : Fin 8, ∑ j : Fin 8, term i j) = 0 := by
    calc (∑ i : Fin 8, ∑ j : Fin 8, term i j) + (∑ i : Fin 8, ∑ j : Fin 8, term i j)
        = (∑ i : Fin 8, ∑ j : Fin 8, term i j) + (∑ j : Fin 8, ∑ i : Fin 8, term i j) := by rw [Finset.sum_comm]
      _ = ∑ i : Fin 8, ∑ j : Fin 8, (term i j + term j i) := by
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_add_distrib]
      _ = 0 := by simp [hskew]
  linarith

lemma sum_m_torque8M_eq_zero (q : Fin 8 → Fin 3 → ℝ) (m : Fin 8 → ℝ) (a b : Fin 3) :
    ∑ i : Fin 8, m i * (q i a * force8M q m i b - q i b * force8M q m i a) = 0 := by
  unfold force8M
  let term : Fin 8 → Fin 8 → ℝ := fun i j =>
    if j = i then 0 else m i * m j * (q i a * (q i b - q j b) - q i b * (q i a - q j a)) * invCube (distSq (q i) (q j))
  have hrew : ∀ i : Fin 8,
      m i * (q i a * (∑ j : Fin 8, if j = i then 0 else m j * (q i b - q j b) * invCube (distSq (q i) (q j)))
           - q i b * (∑ j : Fin 8, if j = i then 0 else m j * (q i a - q j a) * invCube (distSq (q i) (q j)))) =
      ∑ j : Fin 8, term i j := by
    intro i
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : j = i
    · simp [term, hij]
    · simp only [term, hij, ↓reduceIte]; ring
  simp_rw [hrew]
  have hskew : ∀ i j : Fin 8, term i j + term j i = 0 := by
    intro i j; by_cases hij : j = i
    · subst hij; simp [term]
    · have hji : i ≠ j := Ne.symm hij
      simp only [term, hij, hji, ↓reduceIte, distSq_symm (q j) (q i)]; ring
  have h2 : (∑ i : Fin 8, ∑ j : Fin 8, term i j) + (∑ i : Fin 8, ∑ j : Fin 8, term i j) = 0 := by
    calc (∑ i : Fin 8, ∑ j : Fin 8, term i j) + (∑ i : Fin 8, ∑ j : Fin 8, term i j)
        = (∑ i : Fin 8, ∑ j : Fin 8, term i j) + (∑ j : Fin 8, ∑ i : Fin 8, term i j) := by rw [Finset.sum_comm]
      _ = ∑ i : Fin 8, ∑ j : Fin 8, (term i j + term j i) := by
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_add_distrib]
      _ = 0 := by simp [hskew]
  linarith

lemma sum_m_dot_force8M_pos {q : Fin 8 → Fin 3 → ℝ} {m : Fin 8 → ℝ}
    (hm : ∀ i : Fin 8, 0 < m i)
    (hcf : ∀ i j : Fin 8, i ≠ j → 0 < distSq (q i) (q j)) :
    0 < ∑ i : Fin 8, ∑ d : Fin 3, m i * (q i d * force8M q m i d) := by
  let term : Fin 8 → Fin 8 → ℝ := fun i j =>
    if j = i then 0 else m i * m j * (∑ d : Fin 3, q i d * (q i d - q j d)) * invCube (distSq (q i) (q j))
  have hrew : ∀ i : Fin 8, ∑ d : Fin 3, m i * (q i d * force8M q m i d) = ∑ j : Fin 8, term i j := by
    intro i; unfold force8M
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : j = i
    · simp [term, hij]
    · simp only [term, hij, ↓reduceIte, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ => by ring
  simp_rw [hrew]
  have hsym : ∀ i j : Fin 8, term i j + term j i =
      if j = i then 0 else m i * m j * distSq (q i) (q j) * invCube (distSq (q i) (q j)) := by
    intro i j; by_cases hij : j = i
    · subst hij; simp [term]
    · have hji : i ≠ j := Ne.symm hij
      simp only [term, hij, hji, ↓reduceIte, distSq_symm (q j) (q i), distSq, Fin.sum_univ_three]; ring
  have h2 : 2 * (∑ i : Fin 8, ∑ j : Fin 8, term i j) =
      ∑ i : Fin 8, ∑ j : Fin 8, (if j = i then 0 else m i * m j * distSq (q i) (q j) * invCube (distSq (q i) (q j))) := by
    calc 2 * (∑ i : Fin 8, ∑ j : Fin 8, term i j)
        = (∑ i : Fin 8, ∑ j : Fin 8, term i j) + (∑ j : Fin 8, ∑ i : Fin 8, term i j) := by rw [Finset.sum_comm]; ring
      _ = ∑ i : Fin 8, ∑ j : Fin 8, (term i j + term j i) := by
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_add_distrib]
      _ = _ := by simp_rw [hsym]
  have hnonneg : ∀ i j : Fin 8, 0 ≤ if j = i then 0 else m i * m j * distSq (q i) (q j) * invCube (distSq (q i) (q j)) := by
    intro i j; split_ifs with h
    · exact le_rfl
    · have hmij : 0 < m i * m j := mul_pos (hm i) (hm j)
      have hd := hcf i j (Ne.symm h)
      have hic := invCube_pos hd
      positivity
  have h01 : 0 < m 0 * m 1 * distSq (q 0) (q 1) * invCube (distSq (q 0) (q 1)) := by
    have hm0 := hm 0; have hm1 := hm 1
    have hd := hcf 0 1 (by decide); have hic := invCube_pos hd; positivity
  have hle1 : (if (1 : Fin 8) = 0 then 0 else m 0 * m 1 * distSq (q 0) (q 1) * invCube (distSq (q 0) (q 1))) ≤
      ∑ j : Fin 8, (if j = (0 : Fin 8) then 0 else m 0 * m j * distSq (q 0) (q j) * invCube (distSq (q 0) (q j))) :=
    Finset.single_le_sum (f := fun j => if j = (0 : Fin 8) then 0 else m 0 * m j * distSq (q 0) (q j) * invCube (distSq (q 0) (q j)))
      (fun j _ => hnonneg 0 j) (Finset.mem_univ 1)
  have hle2 : (∑ j : Fin 8, if j = (0 : Fin 8) then 0 else m 0 * m j * distSq (q 0) (q j) * invCube (distSq (q 0) (q j))) ≤
      ∑ i : Fin 8, ∑ j : Fin 8, if j = i then 0 else m i * m j * distSq (q i) (q j) * invCube (distSq (q i) (q j)) :=
    Finset.single_le_sum (f := fun i => ∑ j : Fin 8, if j = i then 0 else m i * m j * distSq (q i) (q j) * invCube (distSq (q i) (q j)))
      (fun i _ => Finset.sum_nonneg fun j _ => hnonneg i j) (Finset.mem_univ 0)
  simp only [show (1 : Fin 8) ≠ 0 by decide, ↓reduceIte] at hle1
  linarith

/-- Mass-weighted 17-DOF gauge positions with center of mass identically at the origin. -/
noncomputable def gauge17PosM (m : Fin 8 → ℝ) (u : Fin 17 → ℝ) : Fin 8 → Fin 3 → ℝ
  | 0 => vec3 1 0 0
  | 1 => vec3 (u 0) (u 1) 0
  | 2 => vec3 (u 2) (u 3) (u 4)
  | 3 => vec3 (u 5) (u 6) (u 7)
  | 4 => vec3 (u 8) (u 9) (u 10)
  | 5 => vec3 (u 11) (u 12) (u 13)
  | 6 => vec3 (u 14) (u 15) (u 16)
  | 7 => vec3 (-(m 0 + m 1 * u 0 + m 2 * u 2 + m 3 * u 5 + m 4 * u 8 + m 5 * u 11 + m 6 * u 14) / m 7)
              (-(m 1 * u 1 + m 2 * u 3 + m 3 * u 6 + m 4 * u 9 + m 5 * u 12 + m 6 * u 15) / m 7)
              (-(m 2 * u 4 + m 3 * u 7 + m 4 * u 10 + m 5 * u 13 + m 6 * u 16) / m 7)

lemma gauge17PosM_one (u : Fin 17 → ℝ) (i : Fin 8) (d : Fin 3) :
    gauge17PosM (fun _ => 1) u i d = gauge17Pos u i d := by
  fin_cases i <;> fin_cases d <;> simp [gauge17PosM, gauge17Pos, vec3] <;> ring

lemma gauge17PosM_com_zero {m : Fin 8 → ℝ} (hm7 : m 7 ≠ 0) (u : Fin 17 → ℝ) (d : Fin 3) :
    ∑ i : Fin 8, m i * gauge17PosM m u i d = 0 := by
  fin_cases d <;> simp [Fin.sum_univ_eight, gauge17PosM, vec3] <;> field_simp [hm7] <;> ring

noncomputable def gauge17LamM (m : Fin 8 → ℝ) (u : Fin 17 → ℝ) : ℝ :=
  force8M (gauge17PosM m u) m 0 0

noncomputable def gauge17FM (m : Fin 8 → ℝ) (u : Fin 17 → ℝ) (k : Fin 17) : ℝ :=
  let bd := gauge17Var k
  force8M (gauge17PosM m u) m bd.1 bd.2 - gauge17LamM m u * gauge17PosM m u bd.1 bd.2

lemma gauge17LamM_one (u : Fin 17 → ℝ) : gauge17LamM (fun _ => 1) u = gauge17Lam u := by
  unfold gauge17LamM gauge17Lam
  rw [force8M_one]
  have hpos : gauge17PosM (fun _ => 1) u = gauge17Pos u := by
    ext i d; exact gauge17PosM_one u i d
  rw [hpos]

lemma gauge17FM_one (u : Fin 17 → ℝ) (k : Fin 17) : gauge17FM (fun _ => 1) u k = gauge17F u k := by
  unfold gauge17FM gauge17F; dsimp only
  rw [force8M_one, gauge17LamM_one]
  have hpos : gauge17PosM (fun _ => 1) u = gauge17Pos u := by
    ext i d; exact gauge17PosM_one u i d
  rw [hpos]

/-- Weighted 17-to-24 Cartesian Newtonian reconstruction for arbitrary positive masses `m`. -/
theorem gauge17_reconstruction_24eq_M (m : Fin 8 → ℝ) (hm : ∀ i : Fin 8, 0 < m i) (u : Fin 17 → ℝ)
    (hcf : ∀ i j : Fin 8, i ≠ j → 0 < distSq (gauge17PosM m u i) (gauge17PosM m u j))
    (hax : 1 - gauge17PosM m u 7 0 ≠ 0)
    (hdet2 : (1 - gauge17PosM m u 7 0) * (u 1 - gauge17PosM m u 7 1) +
        gauge17PosM m u 7 1 * (u 0 - gauge17PosM m u 7 0) ≠ 0)
    (hzero : ∀ k : Fin 17, gauge17FM m u k = 0) :
    IsNewtonian8CC (gauge17PosM m u) m (gauge17LamM m u) := by
  let q := gauge17PosM m u
  let lam := gauge17LamM m u
  let r : Fin 8 → Fin 3 → ℝ := fun i d => m i * (force8M q m i d - lam * q i d)
  have hm_ne : ∀ i : Fin 8, m i ≠ 0 := fun i => (hm i).ne'
  have hr0x : r 0 0 = 0 := by dsimp [r, lam, gauge17LamM, q, gauge17PosM, vec3]; ring
  have hr1x : r 1 0 = 0 := by dsimp [r]; rw [show force8M q m 1 0 - lam * q 1 0 = gauge17FM m u 0 from rfl, hzero 0, mul_zero]
  have hr1y : r 1 1 = 0 := by dsimp [r]; rw [show force8M q m 1 1 - lam * q 1 1 = gauge17FM m u 1 from rfl, hzero 1, mul_zero]
  have hr2 : ∀ d : Fin 3, r 2 d = 0 := fun d => by
    fin_cases d
    · dsimp [r]; rw [show force8M q m 2 0 - lam * q 2 0 = gauge17FM m u 2 from rfl, hzero 2, mul_zero]
    · dsimp [r]; rw [show force8M q m 2 1 - lam * q 2 1 = gauge17FM m u 3 from rfl, hzero 3, mul_zero]
    · dsimp [r]; rw [show force8M q m 2 2 - lam * q 2 2 = gauge17FM m u 4 from rfl, hzero 4, mul_zero]
  have hr3 : ∀ d : Fin 3, r 3 d = 0 := fun d => by
    fin_cases d
    · dsimp [r]; rw [show force8M q m 3 0 - lam * q 3 0 = gauge17FM m u 5 from rfl, hzero 5, mul_zero]
    · dsimp [r]; rw [show force8M q m 3 1 - lam * q 3 1 = gauge17FM m u 6 from rfl, hzero 6, mul_zero]
    · dsimp [r]; rw [show force8M q m 3 2 - lam * q 3 2 = gauge17FM m u 7 from rfl, hzero 7, mul_zero]
  have hr4 : ∀ d : Fin 3, r 4 d = 0 := fun d => by
    fin_cases d
    · dsimp [r]; rw [show force8M q m 4 0 - lam * q 4 0 = gauge17FM m u 8 from rfl, hzero 8, mul_zero]
    · dsimp [r]; rw [show force8M q m 4 1 - lam * q 4 1 = gauge17FM m u 9 from rfl, hzero 9, mul_zero]
    · dsimp [r]; rw [show force8M q m 4 2 - lam * q 4 2 = gauge17FM m u 10 from rfl, hzero 10, mul_zero]
  have hr5 : ∀ d : Fin 3, r 5 d = 0 := fun d => by
    fin_cases d
    · dsimp [r]; rw [show force8M q m 5 0 - lam * q 5 0 = gauge17FM m u 11 from rfl, hzero 11, mul_zero]
    · dsimp [r]; rw [show force8M q m 5 1 - lam * q 5 1 = gauge17FM m u 12 from rfl, hzero 12, mul_zero]
    · dsimp [r]; rw [show force8M q m 5 2 - lam * q 5 2 = gauge17FM m u 13 from rfl, hzero 13, mul_zero]
  have hr6 : ∀ d : Fin 3, r 6 d = 0 := fun d => by
    fin_cases d
    · dsimp [r]; rw [show force8M q m 6 0 - lam * q 6 0 = gauge17FM m u 14 from rfl, hzero 14, mul_zero]
    · dsimp [r]; rw [show force8M q m 6 1 - lam * q 6 1 = gauge17FM m u 15 from rfl, hzero 15, mul_zero]
    · dsimp [r]; rw [show force8M q m 6 2 - lam * q 6 2 = gauge17FM m u 16 from rfl, hzero 16, mul_zero]
  have hr_sum : ∀ d : Fin 3, ∑ i : Fin 8, r i d = 0 := by
    intro d
    have h1 : ∑ i : Fin 8, r i d = (∑ i : Fin 8, m i * force8M q m i d) - lam * (∑ i : Fin 8, m i * q i d) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ => by dsimp [r]; ring
    rw [h1, sum_m_force8M_eq_zero, gauge17PosM_com_zero (hm_ne 7) u d]; ring
  have hr7_eq : ∀ d : Fin 3, r 7 d = -(r 0 d + r 1 d) := by
    intro d; have h := hr_sum d
    rw [Fin.sum_univ_eight, hr2 d, hr3 d, hr4 d, hr5 d, hr6 d] at h; linarith
  have htorq : ∀ a b : Fin 3, ∑ i : Fin 8, (q i a * r i b - q i b * r i a) = 0 := by
    intro a b
    have h1 : ∑ i : Fin 8, (q i a * r i b - q i b * r i a) =
        ∑ i : Fin 8, m i * (q i a * force8M q m i b - q i b * force8M q m i a) := by
      refine Finset.sum_congr rfl fun i _ => by dsimp only [r]; ring
    rw [h1]; exact sum_m_torque8M_eq_zero q m a b
  have hq0 : q 0 0 = 1 ∧ q 0 1 = 0 ∧ q 0 2 = 0 := ⟨rfl, rfl, rfl⟩
  have hq1 : q 1 0 = u 0 ∧ q 1 1 = u 1 ∧ q 1 2 = 0 := ⟨rfl, rfl, rfl⟩
  have ht01 := htorq 0 1
  rw [Fin.sum_univ_eight, hr2 0, hr2 1, hr3 0, hr3 1, hr4 0, hr4 1, hr5 0, hr5 1, hr6 0, hr6 1,
      hr7_eq 0, hr7_eq 1, hr0x, hr1x, hr1y, hq0.1, hq0.2.1, hq1.1, hq1.2.1] at ht01
  have hr0y : r 0 1 = 0 := by
    have hmul : (1 - q 7 0) * r 0 1 = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left hax
  have ht02 := htorq 0 2
  rw [Fin.sum_univ_eight, hr2 0, hr2 2, hr3 0, hr3 2, hr4 0, hr4 2, hr5 0, hr5 2, hr6 0, hr6 2,
      hr7_eq 0, hr7_eq 2, hr0x, hr1x, hq0.1, hq0.2.2, hq1.1, hq1.2.2] at ht02
  have ht12 := htorq 1 2
  rw [Fin.sum_univ_eight, hr2 1, hr2 2, hr3 1, hr3 2, hr4 1, hr4 2, hr5 1, hr5 2, hr6 1, hr6 2,
      hr7_eq 1, hr7_eq 2, hr0y, hr1y, hq0.2.1, hq0.2.2, hq1.2.1, hq1.2.2] at ht12
  have hr0z : r 0 2 = 0 := by
    have hmul : ((1 - q 7 0) * (u 1 - q 7 1) + q 7 1 * (u 0 - q 7 0)) * r 0 2 = 0 := by
      linear_combination (u 1 - q 7 1) * ht02 - (u 0 - q 7 0) * ht12
    exact (mul_eq_zero.mp hmul).resolve_left hdet2
  have hr1z : r 1 2 = 0 := by
    have hmul : ((1 - q 7 0) * (u 1 - q 7 1) + q 7 1 * (u 0 - q 7 0)) * r 1 2 = 0 := by
      linear_combination q 7 1 * ht02 + (1 - q 7 0) * ht12
    exact (mul_eq_zero.mp hmul).resolve_left hdet2
  have hr_all : ∀ i : Fin 8, ∀ d : Fin 3, force8M q m i d = lam * q i d := by
    intro i d
    have hri : r i d = 0 := by
      fin_cases i
      · fin_cases d; exact hr0x; exact hr0y; exact hr0z
      · fin_cases d; exact hr1x; exact hr1y; exact hr1z
      · exact hr2 d
      · exact hr3 d
      · exact hr4 d
      · exact hr5 d
      · exact hr6 d
      · change r 7 d = 0; rw [hr7_eq d]
        fin_cases d
        · change -(r 0 0 + r 1 0) = 0; rw [hr0x, hr1x]; ring
        · change -(r 0 1 + r 1 1) = 0; rw [hr0y, hr1y]; ring
        · change -(r 0 2 + r 1 2) = 0; rw [hr0z, hr1z]; ring
    have hdiff : force8M q m i d - lam * q i d = 0 := (mul_eq_zero.mp hri).resolve_left (hm_ne i)
    linarith
  have hlam_pos : 0 < lam := by
    have hdot := sum_m_dot_force8M_pos hm hcf
    have hrew : ∑ i : Fin 8, ∑ d : Fin 3, m i * (q i d * force8M q m i d) =
        lam * ∑ i : Fin 8, ∑ d : Fin 3, m i * (q i d) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by rw [hr_all i d]; ring
    rw [hrew] at hdot
    have hnorm_pos : 0 < ∑ i : Fin 8, ∑ d : Fin 3, m i * (q i d) ^ 2 := by
      have h0 : m 0 ≤ ∑ d : Fin 3, m 0 * (q 0 d) ^ 2 := by
        simp [Fin.sum_univ_three, hq0.1, hq0.2.1, hq0.2.2]
      have hle : (∑ d : Fin 3, m 0 * (q 0 d) ^ 2) ≤ ∑ i : Fin 8, ∑ d : Fin 3, m i * (q i d) ^ 2 :=
        Finset.single_le_sum (f := fun i => ∑ d : Fin 3, m i * (q i d) ^ 2)
          (fun i _ => Finset.sum_nonneg fun d _ => mul_nonneg (hm i).le (sq_nonneg _)) (Finset.mem_univ 0)
      linarith [hm 0]
    exact pos_of_mul_pos_left hdot hnorm_pos.le
  refine ⟨hlam_pos, hcf, fun i d => ?_⟩
  have hcm : (∑ k : Fin 8, m k * q k d) / (∑ k : Fin 8, m k) = 0 := by
    rw [gauge17PosM_com_zero (hm_ne 7) u d, zero_div]
  rw [hcm, sub_zero]
  exact hr_all i d

/-- Mass-weighted linear sensitivity `∂(gauge17PosM m u i d) / ∂(u k)`. -/
noncomputable def posCoeffM (m : Fin 8 → ℝ) (i : Fin 8) (d : Fin 3) (k : Fin 17) : ℝ :=
  if i = 0 then 0
  else if i = 7 then (if (gauge17Var k).2 = d then -m (gauge17Var k).1 / m 7 else 0)
  else if gauge17Var k = (i, d) then 1 else 0

noncomputable def posConstM (m : Fin 8 → ℝ) (i : Fin 8) (d : Fin 3) : ℝ :=
  if d = 0 then (if i = 0 then 1 else if i = 7 then -m 0 / m 7 else 0) else 0

lemma posCoeffM_one (i : Fin 8) (d : Fin 3) (k : Fin 17) :
    posCoeffM (fun _ => 1) i d k = (posCoeff i d k : ℝ) := by
  unfold posCoeffM posCoeff
  split_ifs <;> norm_num

lemma gauge17PosM_eq_affine (m : Fin 8 → ℝ) (u : Fin 17 → ℝ) (i : Fin 8) (d : Fin 3) :
    gauge17PosM m u i d = posConstM m i d + ∑ k : Fin 17, posCoeffM m i d k * u k := by
  fin_cases i <;> fin_cases d <;>
    simp [gauge17PosM, vec3, posConstM, posCoeffM, gauge17Var, Fin.sum_univ_succ] <;> ring

noncomputable def diffCoeffM (m : Fin 8 → ℝ) (i j : Fin 8) (d : Fin 3) (k : Fin 17) : ℝ :=
  posCoeffM m i d k - posCoeffM m j d k

lemma diffCoeffM_one (i j : Fin 8) (d : Fin 3) (k : Fin 17) :
    diffCoeffM (fun _ => 1) i j d k = (diffCoeff i j d k : ℝ) := by
  unfold diffCoeffM diffCoeff; rw [posCoeffM_one, posCoeffM_one]; push_cast; rfl

noncomputable def dForce8M (q : Fin 8 → Fin 3 → ℝ) (m : Fin 8 → ℝ) (i : Fin 8) (d : Fin 3) (k : Fin 17) : ℝ :=
  ∑ j : Fin 8, if j = i then 0 else
    m j * ((diffCoeffM m i j d k) * invCube (distSq (q i) (q j))
    + (q i d - q j d) * dInvCube (distSq (q i) (q j)) *
        (2 * ∑ c : Fin 3, (q i c - q j c) * diffCoeffM m i j c k))

noncomputable def gauge17JacM (m : Fin 8 → ℝ) (u : Fin 17 → ℝ) (r k : Fin 17) : ℝ :=
  let q := gauge17PosM m u
  let bd := gauge17Var r
  dForce8M q m bd.1 bd.2 k - dForce8M q m 0 0 k * q bd.1 bd.2 - gauge17LamM m u * posCoeffM m bd.1 bd.2 k

lemma dForce8M_one (q : Fin 8 → Fin 3 → ℝ) (i : Fin 8) (d : Fin 3) (k : Fin 17) :
    dForce8M q (fun _ => 1) i d k = dForce8 q i d k := by
  unfold dForce8M dForce8
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : j = i
  · simp [h]
  · simp only [h, ↓reduceIte, one_mul, diffCoeffM_one]

lemma gauge17JacM_one (u : Fin 17 → ℝ) (r k : Fin 17) :
    gauge17JacM (fun _ => 1) u r k = gauge17Jac u r k := by
  unfold gauge17JacM gauge17Jac; dsimp only
  have hpos : gauge17PosM (fun _ => 1) u = gauge17Pos u := by
    ext i d; exact gauge17PosM_one u i d
  rw [hpos, dForce8M_one, dForce8M_one, gauge17LamM_one, posCoeffM_one]

lemma hasDerivAt_gauge17PosM_seg (m : Fin 8 → ℝ) (x y : Fin 17 → ℝ) (t : ℝ) (i : Fin 8) (d : Fin 3) :
    HasDerivAt (fun s => gauge17PosM m (fun l => x l + s * (y l - x l)) i d)
      (∑ k : Fin 17, posCoeffM m i d k * (y k - x k)) t := by
  have hfun : (fun s => gauge17PosM m (fun l => x l + s * (y l - x l)) i d) =
      fun s => posConstM m i d + ∑ k : Fin 17, posCoeffM m i d k * (x k + s * (y k - x k)) := by
    ext s; exact gauge17PosM_eq_affine m _ i d
  rw [hfun]
  have hsum : HasDerivAt (fun s => ∑ k : Fin 17, posCoeffM m i d k * (x k + s * (y k - x k)))
      (∑ k : Fin 17, posCoeffM m i d k * (y k - x k)) t := by
    refine HasDerivAt.fun_sum fun k _ => ?_
    have hl : HasDerivAt (fun s : ℝ => x k + s * (y k - x k)) (y k - x k) t := by
      simpa using ((hasDerivAt_id t).mul_const (y k - x k)).const_add (x k)
    exact hl.const_mul (posCoeffM m i d k)
  exact hsum.const_add (posConstM m i d)

lemma hasDerivAt_gauge17DiffM_seg (m : Fin 8 → ℝ) (x y : Fin 17 → ℝ) (t : ℝ) (i j : Fin 8) (d : Fin 3) :
    HasDerivAt (fun s => gauge17PosM m (fun l => x l + s * (y l - x l)) i d -
                         gauge17PosM m (fun l => x l + s * (y l - x l)) j d)
      (∑ k : Fin 17, diffCoeffM m i j d k * (y k - x k)) t := by
  have hsub := (hasDerivAt_gauge17PosM_seg m x y t i d).sub (hasDerivAt_gauge17PosM_seg m x y t j d)
  refine hsub.congr_deriv ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => by unfold diffCoeffM; ring

lemma hasDerivAt_gauge17DistSqM_seg (m : Fin 8 → ℝ) (x y : Fin 17 → ℝ) (t : ℝ) (i j : Fin 8) :
    let u := fun l => x l + t * (y l - x l)
    let q := gauge17PosM m u
    HasDerivAt (fun s => distSq (gauge17PosM m (fun l => x l + s * (y l - x l)) i)
                                (gauge17PosM m (fun l => x l + s * (y l - x l)) j))
      (∑ k : Fin 17, (2 * ∑ c : Fin 3, (q i c - q j c) * diffCoeffM m i j c k) * (y k - x k)) t := by
  intro u q; unfold distSq
  have hsum : HasDerivAt (fun s => ∑ c : Fin 3,
      (gauge17PosM m (fun l => x l + s * (y l - x l)) i c -
       gauge17PosM m (fun l => x l + s * (y l - x l)) j c) ^ 2)
      (∑ c : Fin 3, 2 * (q i c - q j c) * ∑ k : Fin 17, diffCoeffM m i j c k * (y k - x k)) t := by
    refine HasDerivAt.fun_sum fun c _ => ?_
    have hd := (hasDerivAt_gauge17DiffM_seg m x y t i j c).pow 2
    refine hd.congr_deriv ?_; dsimp only [q, u]; ring
  refine hsum.congr_deriv ?_
  have hrew : ∀ c : Fin 3, 2 * (q i c - q j c) * (∑ k : Fin 17, diffCoeffM m i j c k * (y k - x k)) =
      ∑ k : Fin 17, (2 * ((q i c - q j c) * diffCoeffM m i j c k)) * (y k - x k) := by
    intro c; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
  simp_rw [hrew]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum, Finset.sum_mul]

lemma hasDerivAt_force8M_seg (m : Fin 8 → ℝ) (x y : Fin 17 → ℝ) (t : ℝ)
    (hcf : ∀ i j : Fin 8, i ≠ j →
      0 < distSq (gauge17PosM m (fun l => x l + t * (y l - x l)) i)
                 (gauge17PosM m (fun l => x l + t * (y l - x l)) j))
    (i : Fin 8) (d : Fin 3) :
    HasDerivAt (fun s => force8M (gauge17PosM m (fun l => x l + s * (y l - x l))) m i d)
      (∑ k : Fin 17, dForce8M (gauge17PosM m (fun l => x l + t * (y l - x l))) m i d k * (y k - x k)) t := by
  let u := fun l => x l + t * (y l - x l)
  let q := gauge17PosM m u
  unfold force8M
  have hsum : HasDerivAt (fun s => ∑ j : Fin 8, if j = i then (0 : ℝ) else
      m j * (gauge17PosM m (fun l => x l + s * (y l - x l)) i d -
             gauge17PosM m (fun l => x l + s * (y l - x l)) j d) *
      invCube (distSq (gauge17PosM m (fun l => x l + s * (y l - x l)) i)
                      (gauge17PosM m (fun l => x l + s * (y l - x l)) j)))
      (∑ j : Fin 8, if j = i then (0 : ℝ) else
        (m j * ∑ k : Fin 17, diffCoeffM m i j d k * (y k - x k)) * invCube (distSq (q i) (q j)) +
        (m j * (q i d - q j d)) * (dInvCube (distSq (q i) (q j)) *
          ∑ k : Fin 17, (2 * ∑ c : Fin 3, (q i c - q j c) * diffCoeffM m i j c k) * (y k - x k))) t := by
    refine HasDerivAt.fun_sum fun j _ => ?_
    by_cases hji : j = i
    · simp only [hji, ↓reduceIte]; exact hasDerivAt_const t (0 : ℝ)
    · simp only [hji, ↓reduceIte]
      have hdiff := (hasDerivAt_gauge17DiffM_seg m x y t i j d).const_mul (m j)
      have hr2 := hasDerivAt_gauge17DistSqM_seg m x y t i j
      have hic : HasDerivAt (fun s => invCube (distSq (gauge17PosM m (fun l => x l + s * (y l - x l)) i)
                                                      (gauge17PosM m (fun l => x l + s * (y l - x l)) j)))
          (dInvCube (distSq (q i) (q j)) *
            ∑ k : Fin 17, (2 * ∑ c : Fin 3, (q i c - q j c) * diffCoeffM m i j c k) * (y k - x k)) t :=
        HasDerivAt.comp t (hasDerivAt_invCube_alt (hcf i j (Ne.symm hji))) hr2
      exact hdiff.mul hic
  refine hsum.congr_deriv ?_
  unfold dForce8M
  simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hji : j = i
  · simp [hji]
  · simp only [hji, ↓reduceIte]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by dsimp only [q, u]; ring

theorem gauge17M_hasDerivAt_seg (m : Fin 8 → ℝ) (x y : Fin 17 → ℝ) (t : ℝ)
    (hcf : ∀ i j : Fin 8, i ≠ j →
      0 < distSq (gauge17PosM m (fun l => x l + t * (y l - x l)) i)
                 (gauge17PosM m (fun l => x l + t * (y l - x l)) j))
    (r : Fin 17) :
    HasDerivAt (fun s => gauge17FM m (fun l => x l + s * (y l - x l)) r)
      (∑ k : Fin 17, gauge17JacM m (fun l => x l + t * (y l - x l)) r k * (y k - x k)) t := by
  let u := fun l => x l + t * (y l - x l)
  let bd := gauge17Var r
  have hf := hasDerivAt_force8M_seg m x y t hcf bd.1 bd.2
  have hlam := hasDerivAt_force8M_seg m x y t hcf 0 0
  have hpos := hasDerivAt_gauge17PosM_seg m x y t bd.1 bd.2
  have htot := hf.sub (hlam.mul hpos)
  refine htot.congr_deriv ?_
  unfold gauge17JacM gauge17LamM
  simp only [bd, u]
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => by ring

/-! ## Section 3: Continuity & Formal Mass-Perturbation Continuation Theorem -/

private lemma continuousAt_finset_sum' {α ι : Type*} [TopologicalSpace α] [DecidableEq ι]
    (s : Finset ι) {f : ι → α → ℝ} {a : α} (hf : ∀ i ∈ s, ContinuousAt (f i) a) :
    ContinuousAt (fun x => ∑ i ∈ s, f i x) a := by
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | @insert b t hbt ih =>
    have hrew : (fun x => ∑ i ∈ insert b t, f i x) = fun x => f b x + ∑ i ∈ t, f i x := by
      ext x; exact Finset.sum_insert hbt
    rw [hrew]
    exact (hf b (Finset.mem_insert_self b t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma continuousAt_posCoeffM_at (m0 : Fin 8 → ℝ) (u0 : Fin 17 → ℝ) (hm7 : m0 7 ≠ 0)
    (i : Fin 8) (d : Fin 3) (k : Fin 17) :
    ContinuousAt (fun p : (Fin 8 → ℝ) × (Fin 17 → ℝ) => posCoeffM p.1 i d k) (m0, u0) := by
  unfold posCoeffM
  split_ifs
  · exact continuousAt_const
  · exact ((continuous_apply (gauge17Var k).1).comp continuous_fst).continuousAt.neg.div
      (((continuous_apply (7 : Fin 8)).comp continuous_fst).continuousAt) hm7
  · exact continuousAt_const
  · exact continuousAt_const
  · exact continuousAt_const

private lemma continuousAt_diffCoeffM (m0 : Fin 8 → ℝ) (u0 : Fin 17 → ℝ) (hm7 : m0 7 ≠ 0)
    (i j : Fin 8) (d : Fin 3) (k : Fin 17) :
    ContinuousAt (fun p : (Fin 8 → ℝ) × (Fin 17 → ℝ) => diffCoeffM p.1 i j d k) (m0, u0) :=
  (continuousAt_posCoeffM_at m0 u0 hm7 i d k).sub (continuousAt_posCoeffM_at m0 u0 hm7 j d k)

private lemma continuousAt_gauge17PosM (m0 : Fin 8 → ℝ) (u0 : Fin 17 → ℝ) (hm7 : m0 7 ≠ 0)
    (i : Fin 8) (d : Fin 3) :
    ContinuousAt (fun p : (Fin 8 → ℝ) × (Fin 17 → ℝ) => gauge17PosM p.1 p.2 i d) (m0, u0) := by
  have hrew : (fun p : (Fin 8 → ℝ) × (Fin 17 → ℝ) => gauge17PosM p.1 p.2 i d) =
      fun p => posConstM p.1 i d + ∑ k : Fin 17, posCoeffM p.1 i d k * p.2 k := by
    ext p; exact gauge17PosM_eq_affine p.1 p.2 i d
  rw [hrew]
  have hc : ContinuousAt (fun p : (Fin 8 → ℝ) × (Fin 17 → ℝ) => posConstM p.1 i d) (m0, u0) := by
    unfold posConstM
    split_ifs
    · exact continuousAt_const
    · exact ((continuous_apply (0 : Fin 8)).comp continuous_fst).continuousAt.neg.div
        (((continuous_apply (7 : Fin 8)).comp continuous_fst).continuousAt) hm7
    · exact continuousAt_const
    · exact continuousAt_const
  refine hc.add (continuousAt_finset_sum' _ fun k _ => ?_)
  exact (continuousAt_posCoeffM_at m0 u0 hm7 i d k).mul
    ((continuous_apply k).comp continuous_snd).continuousAt

private lemma continuousAt_distSq_gauge17PosM (m0 : Fin 8 → ℝ) (u0 : Fin 17 → ℝ) (hm7 : m0 7 ≠ 0)
    (i j : Fin 8) :
    ContinuousAt (fun p : (Fin 8 → ℝ) × (Fin 17 → ℝ) => distSq (gauge17PosM p.1 p.2 i) (gauge17PosM p.1 p.2 j)) (m0, u0) := by
  unfold distSq
  exact continuousAt_finset_sum' _ fun d _ =>
    ((continuousAt_gauge17PosM m0 u0 hm7 i d).sub (continuousAt_gauge17PosM m0 u0 hm7 j d)).pow 2

private lemma continuousAt_rho8_gauge17PosM (m0 : Fin 8 → ℝ) (u0 : Fin 17 → ℝ) (hm7 : m0 7 ≠ 0)
    (i : Fin 8) :
    ContinuousAt (fun p : (Fin 8 → ℝ) × (Fin 17 → ℝ) => rho8 (gauge17PosM p.1 p.2) i) (m0, u0) := by
  unfold rho8
  exact continuousAt_finset_sum' _ fun j _ => continuousAt_distSq_gauge17PosM m0 u0 hm7 i j

private lemma continuousAt_invCube_distSq (m0 : Fin 8 → ℝ) (u0 : Fin 17 → ℝ) (hm7 : m0 7 ≠ 0)
    (i j : Fin 8) (hpos : 0 < distSq (gauge17PosM m0 u0 i) (gauge17PosM m0 u0 j)) :
    ContinuousAt (fun p : (Fin 8 → ℝ) × (Fin 17 → ℝ) =>
      invCube (distSq (gauge17PosM p.1 p.2 i) (gauge17PosM p.1 p.2 j))) (m0, u0) := by
  unfold invCube
  exact (continuousAt_distSq_gauge17PosM m0 u0 hm7 i j).rpow_const (Or.inl hpos.ne')

private lemma continuousAt_dInvCube_distSq (m0 : Fin 8 → ℝ) (u0 : Fin 17 → ℝ) (hm7 : m0 7 ≠ 0)
    (i j : Fin 8) (hpos : 0 < distSq (gauge17PosM m0 u0 i) (gauge17PosM m0 u0 j)) :
    ContinuousAt (fun p : (Fin 8 → ℝ) × (Fin 17 → ℝ) =>
      dInvCube (distSq (gauge17PosM p.1 p.2 i) (gauge17PosM p.1 p.2 j))) (m0, u0) := by
  unfold dInvCube
  exact (continuousAt_const.mul (continuousAt_invCube_distSq m0 u0 hm7 i j hpos)).div
    (continuousAt_distSq_gauge17PosM m0 u0 hm7 i j) hpos.ne'

private lemma continuousAt_force8M (m0 : Fin 8 → ℝ) (u0 : Fin 17 → ℝ) (hm7 : m0 7 ≠ 0)
    (hcf : ∀ i j : Fin 8, i ≠ j → 0 < distSq (gauge17PosM m0 u0 i) (gauge17PosM m0 u0 j))
    (i : Fin 8) (d : Fin 3) :
    ContinuousAt (fun p : (Fin 8 → ℝ) × (Fin 17 → ℝ) => force8M (gauge17PosM p.1 p.2) p.1 i d) (m0, u0) := by
  unfold force8M
  refine continuousAt_finset_sum' _ fun j _ => ?_
  by_cases hji : j = i
  · simp only [hji, ↓reduceIte]; exact continuousAt_const
  · simp only [hji, ↓reduceIte]
    exact ((((continuous_apply j).comp continuous_fst).continuousAt).mul
      ((continuousAt_gauge17PosM m0 u0 hm7 i d).sub (continuousAt_gauge17PosM m0 u0 hm7 j d))).mul
      (continuousAt_invCube_distSq m0 u0 hm7 i j (hcf i j (Ne.symm hji)))

private lemma continuousAt_dForce8M (m0 : Fin 8 → ℝ) (u0 : Fin 17 → ℝ) (hm7 : m0 7 ≠ 0)
    (hcf : ∀ i j : Fin 8, i ≠ j → 0 < distSq (gauge17PosM m0 u0 i) (gauge17PosM m0 u0 j))
    (i : Fin 8) (d : Fin 3) (k : Fin 17) :
    ContinuousAt (fun p : (Fin 8 → ℝ) × (Fin 17 → ℝ) => dForce8M (gauge17PosM p.1 p.2) p.1 i d k) (m0, u0) := by
  unfold dForce8M
  refine continuousAt_finset_sum' _ fun j _ => ?_
  by_cases hji : j = i
  · simp only [hji, ↓reduceIte]; exact continuousAt_const
  · simp only [hji, ↓reduceIte]
    have ht1 := (continuousAt_diffCoeffM m0 u0 hm7 i j d k).mul
      (continuousAt_invCube_distSq m0 u0 hm7 i j (hcf i j (Ne.symm hji)))
    have hdr2 := (continuousAt_const : ContinuousAt (fun _ : (Fin 8 → ℝ) × (Fin 17 → ℝ) => (2 : ℝ)) (m0, u0)).mul
      (continuousAt_finset_sum' (Finset.univ : Finset (Fin 3)) fun c _ =>
        ((continuousAt_gauge17PosM m0 u0 hm7 i c).sub (continuousAt_gauge17PosM m0 u0 hm7 j c)).mul
          (continuousAt_diffCoeffM m0 u0 hm7 i j c k))
    have ht2 := (((continuousAt_gauge17PosM m0 u0 hm7 i d).sub (continuousAt_gauge17PosM m0 u0 hm7 j d)).mul
      (continuousAt_dInvCube_distSq m0 u0 hm7 i j (hcf i j (Ne.symm hji)))).mul hdr2
    exact (((continuous_apply j).comp continuous_fst).continuousAt).mul (ht1.add ht2)

private lemma continuousAt_gauge17FM (m0 : Fin 8 → ℝ) (u0 : Fin 17 → ℝ) (hm7 : m0 7 ≠ 0)
    (hcf : ∀ i j : Fin 8, i ≠ j → 0 < distSq (gauge17PosM m0 u0 i) (gauge17PosM m0 u0 j))
    (r : Fin 17) :
    ContinuousAt (fun p : (Fin 8 → ℝ) × (Fin 17 → ℝ) => gauge17FM p.1 p.2 r) (m0, u0) := by
  unfold gauge17FM gauge17LamM
  exact (continuousAt_force8M m0 u0 hm7 hcf (gauge17Var r).1 (gauge17Var r).2).sub
    ((continuousAt_force8M m0 u0 hm7 hcf 0 0).mul
      (continuousAt_gauge17PosM m0 u0 hm7 (gauge17Var r).1 (gauge17Var r).2))

private lemma continuousAt_gauge17JacM (m0 : Fin 8 → ℝ) (u0 : Fin 17 → ℝ) (hm7 : m0 7 ≠ 0)
    (hcf : ∀ i j : Fin 8, i ≠ j → 0 < distSq (gauge17PosM m0 u0 i) (gauge17PosM m0 u0 j))
    (r k : Fin 17) :
    ContinuousAt (fun p : (Fin 8 → ℝ) × (Fin 17 → ℝ) => gauge17JacM p.1 p.2 r k) (m0, u0) := by
  unfold gauge17JacM gauge17LamM
  exact ((continuousAt_dForce8M m0 u0 hm7 hcf (gauge17Var r).1 (gauge17Var r).2 k).sub
    ((continuousAt_dForce8M m0 u0 hm7 hcf 0 0 k).mul
      (continuousAt_gauge17PosM m0 u0 hm7 (gauge17Var r).1 (gauge17Var r).2))).sub
    ((continuousAt_force8M m0 u0 hm7 hcf 0 0).mul
      (continuousAt_posCoeffM_at m0 u0 hm7 (gauge17Var r).1 (gauge17Var r).2 k))

private lemma continuousAt_tetDet6_gauge17PosM (m0 : Fin 8 → ℝ) (u0 : Fin 17 → ℝ) (hm7 : m0 7 ≠ 0)
    (a b c d : Fin 8) :
    ContinuousAt (fun p : (Fin 8 → ℝ) × (Fin 17 → ℝ) =>
      tetDet6 (gauge17PosM p.1 p.2 a) (gauge17PosM p.1 p.2 b)
              (gauge17PosM p.1 p.2 c) (gauge17PosM p.1 p.2 d)) (m0, u0) := by
  unfold tetDet6
  have h := fun i coord => continuousAt_gauge17PosM m0 u0 hm7 i coord
  exact ((((h b 0).sub (h a 0)).mul
      ((((h c 1).sub (h a 1)).mul ((h d 2).sub (h a 2))).sub
       (((h c 2).sub (h a 2)).mul ((h d 1).sub (h a 1))))).sub
    (((h b 1).sub (h a 1)).mul
      ((((h c 0).sub (h a 0)).mul ((h d 2).sub (h a 2))).sub
       (((h c 2).sub (h a 2)).mul ((h d 0).sub (h a 0)))))).add
    (((h b 2).sub (h a 2)).mul
      ((((h c 0).sub (h a 0)).mul ((h d 1).sub (h a 1))).sub
       (((h c 1).sub (h a 1)).mul ((h d 0).sub (h a 0)))))

private lemma list_all_finRange' {n : ℕ} {P : Fin n → Bool}
    (h : (List.finRange n).all P = true) (i : Fin n) : P i = true :=
  List.all_eq_true.mp h i (List.mem_finRange i)

private noncomputable def certA (C : Gauge17Cert) (i k : Fin 17) : ℝ :=
  (C.A_num i k : ℝ) / (C.DA : ℝ)

private noncomputable def certB0 (C : Gauge17Cert) (i k : Fin 17) : ℝ :=
  (C.B0_num i k : ℝ) / (C.DB : ℝ)

private noncomputable def contrRow (A : Fin 17 → Fin 17 → ℝ) (i : Fin 17) (u : Fin 17 → ℝ) : ℝ :=
  ∑ j : Fin 17, |(if i = j then (1 : ℝ) else 0) - ∑ k : Fin 17, A i k * gauge17Jac u k j|

private noncomputable def contrRowM (A : Fin 17 → Fin 17 → ℝ) (i : Fin 17)
    (z : (Fin 8 → ℝ) × (Fin 17 → ℝ)) : ℝ :=
  ∑ j : Fin 17, |(if i = j then (1 : ℝ) else 0) - ∑ k : Fin 17, A i k * gauge17JacM z.1 z.2 k j|

private lemma contrRowM_one (A : Fin 17 → Fin 17 → ℝ) (i : Fin 17) (u : Fin 17 → ℝ) :
    contrRowM A i (fun _ => 1, u) = contrRow A i u := by
  unfold contrRowM contrRow
  refine Finset.sum_congr rfl fun j _ => ?_
  have hinner : ∑ k : Fin 17, A i k * gauge17JacM (fun _ => 1) u k j =
      ∑ k : Fin 17, A i k * gauge17Jac u k j :=
    Finset.sum_congr rfl fun k _ => by rw [gauge17JacM_one]
  rw [hinner]

private lemma contrRow_eq (A : Fin 17 → Fin 17 → ℝ) (i : Fin 17) (u : Fin 17 → ℝ) :
    contrRow A i u = ∑ j : Fin 17, |(if i = j then (1 : ℝ) else 0) - ∑ k : Fin 17, A i k * gauge17Jac u k j| :=
  rfl

private lemma contrRowM_eq (A : Fin 17 → Fin 17 → ℝ) (i : Fin 17) (z : (Fin 8 → ℝ) × (Fin 17 → ℝ)) :
    contrRowM A i z = ∑ j : Fin 17, |(if i = j then (1 : ℝ) else 0) - ∑ k : Fin 17, A i k * gauge17JacM z.1 z.2 k j| :=
  rfl

attribute [irreducible] contrRow contrRowM

/-- Extract box contraction, inverse certificate, anchor nondegeneracy, and `tetDet6` nonvanishing
directly from `C.valid = true` at any `u ∈ closedBox C.x0 C.δ`. -/
private lemma gauge17Cert_box_props (C : Gauge17Cert) (hval : C.valid = true)
    {u : Fin 17 → ℝ} (hu : u ∈ closedBox (fun k => (C.x0 k : ℝ)) (C.δ : ℝ)) :
    (∀ i j : Fin 8, i ≠ j → 0 < distSq (gauge17Pos u i) (gauge17Pos u j)) ∧
    (1 - gauge17Pos u 7 0 ≠ 0) ∧
    ((1 - gauge17Pos u 7 0) * (u 1 - gauge17Pos u 7 1) +
      gauge17Pos u 7 1 * (u 0 - gauge17Pos u 7 0) ≠ 0) ∧
    (tetDet6 (gauge17Pos u C.tetIdx.1) (gauge17Pos u C.tetIdx.2.1)
      (gauge17Pos u C.tetIdx.2.2.1) (gauge17Pos u C.tetIdx.2.2.2) ≠ 0) ∧
    (∀ i : Fin 17, contrRow (certA C) i u ≤ 1 / 2) ∧
    (∀ i : Fin 17, ∑ j : Fin 17,
      |(if i = j then (1 : ℝ) else 0) - ∑ k : Fin 17, certB0 C i k * certA C k j| ≤ 1 / 2) := by
  unfold Gauge17Cert.valid at hval
  simp only [Bool.and_eq_true] at hval
  rcases hval with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hDA_b⟩, hDB_b⟩, _⟩, hDJ_b⟩, _⟩, hB_chk⟩,
    hlamB_sub⟩, hdLamB_sub⟩, hax_b⟩, hdet2_b⟩, htet_b⟩, _⟩, hJB_sub⟩, _⟩,
    _⟩, hcontr_b⟩, hinv_b⟩
  have hDA_nat : 0 < C.DA := of_decide_eq_true hDA_b
  have hDB_nat : 0 < C.DB := of_decide_eq_true hDB_b
  have hDJ_nat : 0 < C.DJ := of_decide_eq_true hDJ_b
  have hDA_pos : (0 : ℝ) < (C.DA : ℝ) := by exact_mod_cast hDA_nat
  have hDB_pos : (0 : ℝ) < (C.DB : ℝ) := by exact_mod_cast hDB_nat
  have hDJ_pos : (0 : ℝ) < (C.DJ : ℝ) := by exact_mod_cast hDJ_nat
  let qBI := gauge17PosIvl C.boxIvl
  let rBI := dist28Ivls qBI
  have hbox_mem : ∀ k : Fin 17, (C.boxIvl k).Mem (u k) := fun k => by
    have hk := abs_le.mp (hu k)
    simp only [Gauge17Cert.boxIvl, QIvl.Mem, Rat.cast_sub, Rat.cast_add]
    exact ⟨by linarith [hk.1], by linarith [hk.2]⟩
  have hq := fun a d => gauge17PosIvl_sound hbox_mem a d
  have hp_all : ∀ p : Fin 28,
      0 < (rBI p).lo ∧ 0 < (C.icB p).lo ∧ 0 < (C.icB p).hi ∧
      (C.icB p).lo ^ 2 * (rBI p).hi ^ 3 ≤ 1 ∧ 1 ≤ (C.icB p).hi ^ 2 * (rBI p).lo ^ 3 ∧
      (QIvl.dInvCubeOf (rBI p) (C.icB p)).subIvl (C.dicB p) = true := by
    intro p
    have h := list_all_finRange' hB_chk p
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
  have hcf : ∀ i j : Fin 8, i ≠ j → 0 < distSq (gauge17Pos u i) (gauge17Pos u j) := by
    intro i j hij
    have hne : pair28Idx i j ≠ none := fun h => hij ((pair28Idx_none_iff i j).mp h)
    cases hidx : pair28Idx i j with
    | none => exact absurd hidx hne
    | some p =>
      rw [pair28Idx_some_distSq (gauge17Pos u) i j p hidx]
      have hmem := distSqIvl_sound hq (pair28 p).1 (pair28 p).2
      have hlo : (0 : ℝ) < ((rBI p).lo : ℝ) := by exact_mod_cast (hp_all p).1
      exact lt_of_lt_of_le hlo hmem.1
  have hicB : ∀ p : Fin 28, (C.icB p).Mem (invCube (distSq (gauge17Pos u (pair28 p).1) (gauge17Pos u (pair28 p).2))) := by
    intro p; have ⟨h1, h2, h3, h4, h5, _⟩ := hp_all p
    exact QIvl.mem_invCube (distSqIvl_sound hq (pair28 p).1 (pair28 p).2) h1 h2 h3 h4 h5
  have hdicB : ∀ p : Fin 28, (C.dicB p).Mem (dInvCube (distSq (gauge17Pos u (pair28 p).1) (gauge17Pos u (pair28 p).2))) := by
    intro p; have ⟨h1, h2, _, _, _, h6⟩ := hp_all p
    exact (QIvl.mem_dInvCube (distSqIvl_sound hq (pair28 p).1 (pair28 p).2) (hicB p) h1 h2).of_subIvl h6
  have h1_mem : (QIvl.const 1).Mem (1 : ℝ) := by simpa using QIvl.mem_const 1
  have hax : 1 - gauge17Pos u 7 0 ≠ 0 :=
    QIvl.ne_zero_of_pos_or_neg (h1_mem.mem_sub (hq 7 0)) hax_b
  have hdet2 : (1 - gauge17Pos u 7 0) * (u 1 - gauge17Pos u 7 1) +
      gauge17Pos u 7 1 * (u 0 - gauge17Pos u 7 0) ≠ 0 := by
    have hmem := ((h1_mem.mem_sub (hq 7 0)).mem_mul ((hbox_mem 1).mem_sub (hq 7 1))).mem_add
      ((hq 7 1).mem_mul ((hbox_mem 0).mem_sub (hq 7 0)))
    exact QIvl.ne_zero_of_pos_or_neg hmem hdet2_b
  have htet : tetDet6 (gauge17Pos u C.tetIdx.1) (gauge17Pos u C.tetIdx.2.1)
      (gauge17Pos u C.tetIdx.2.2.1) (gauge17Pos u C.tetIdx.2.2.2) ≠ 0 :=
    QIvl.ne_zero_of_pos_or_neg
      (tetDet6Ivl_sound (hq C.tetIdx.1) (hq C.tetIdx.2.1) (hq C.tetIdx.2.2.1) (hq C.tetIdx.2.2.2)) htet_b
  have hlamB : C.lamB.Mem (force8 (gauge17Pos u) 0 0) :=
    (force8Ivl_sound hq hicB 0 0).of_subIvl hlamB_sub
  have hdLamB : ∀ k : Fin 17, (C.dLamB k).Mem (dForce8 (gauge17Pos u) 0 0 k) :=
    fun k => (dForce8Ivl_sound hq hicB hdicB 0 0 k).of_subIvl (list_all_finRange' hdLamB_sub k)
  have hJ_mem : ∀ r k : Fin 17,
      (C.J_lo r k : ℝ) ≤ gauge17Jac u r k * (C.DJ : ℝ) ∧ gauge17Jac u r k * (C.DJ : ℝ) ≤ (C.J_hi r k : ℝ) := by
    intro r k
    have hraw : (gauge17JacIvl qBI C.icB C.dicB C.lamB C.dLamB r k).Mem (gauge17Jac u r k) := by
      unfold gauge17JacIvl gauge17Jac gauge17Lam
      have ht1 := dForce8Ivl_sound hq hicB hdicB (gauge17Var r).1 (gauge17Var r).2 k
      have ht2 := (hdLamB k).mem_mul (hq (gauge17Var r).1 (gauge17Var r).2)
      have ht3 : (if posCoeff (gauge17Var r).1 (gauge17Var r).2 k = 0 then QIvl.const 0
          else C.lamB.scale (posCoeff (gauge17Var r).1 (gauge17Var r).2 k)).Mem
          (force8 (gauge17Pos u) 0 0 * (posCoeff (gauge17Var r).1 (gauge17Var r).2 k : ℝ)) := by
        split_ifs with h0
        · rw [h0]; exact (QIvl.mem_const 0).congr (by simp)
        · exact (hlamB.mem_scale (posCoeff (gauge17Var r).1 (gauge17Var r).2 k)).congr (by ring)
      exact (ht1.mem_sub ht2).mem_sub ht3
    exact hraw.of_subIntScaled hDJ_nat (list_all_finRange' (list_all_finRange' hJB_sub r) k)
  have hcontr : ∀ i : Fin 17, contrRow (certA C) i u ≤ 1 / 2 := by
    intro i
    rw [contrRow_eq]
    let S_AJ : ℤ := (C.DA : ℤ) * (C.DJ : ℤ)
    have hS_pos : (0 : ℝ) < (S_AJ : ℝ) := by
      simp only [S_AJ, Int.cast_mul, Int.cast_natCast]; exact mul_pos hDA_pos hDJ_pos
    let errJ : Fin 17 → ℤ := fun j =>
      intAbsMax ((if i = j then S_AJ else 0) - ∑ k : Fin 17, intScaleHi (C.A_num i k) (C.J_lo k j) (C.J_hi k j))
                ((if i = j then S_AJ else 0) - ∑ k : Fin 17, intScaleLo (C.A_num i k) (C.J_lo k j) (C.J_hi k j))
    have hterm : ∀ j : Fin 17,
        |(if i = j then (1 : ℝ) else 0) - ∑ k : Fin 17, certA C i k * gauge17Jac u k j| * (S_AJ : ℝ) ≤ (errJ j : ℝ) := by
      intro j
      have hprod : ∀ k : Fin 17,
          (intScaleLo (C.A_num i k) (C.J_lo k j) (C.J_hi k j) : ℝ) ≤
            (C.A_num i k : ℝ) * (gauge17Jac u k j * (C.DJ : ℝ)) ∧
          (C.A_num i k : ℝ) * (gauge17Jac u k j * (C.DJ : ℝ)) ≤
            (intScaleHi (C.A_num i k) (C.J_lo k j) (C.J_hi k j) : ℝ) :=
        fun k => intScale_bounds (hJ_mem k j).1 (hJ_mem k j).2
      have hrew : ((if i = j then (1 : ℝ) else 0) - ∑ k : Fin 17, certA C i k * gauge17Jac u k j) * (S_AJ : ℝ) =
          ((if i = j then S_AJ else 0 : ℤ) : ℝ) - ∑ k : Fin 17, (C.A_num i k : ℝ) * (gauge17Jac u k j * (C.DJ : ℝ)) := by
        have hdiag : (if i = j then (1 : ℝ) else 0) * (S_AJ : ℝ) = ((if i = j then S_AJ else 0 : ℤ) : ℝ) := by
          split_ifs <;> simp
        have hsum : (∑ k : Fin 17, certA C i k * gauge17Jac u k j) * (S_AJ : ℝ) =
            ∑ k : Fin 17, (C.A_num i k : ℝ) * (gauge17Jac u k j * (C.DJ : ℝ)) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => ?_
          simp only [certA, S_AJ, Int.cast_mul, Int.cast_natCast]; field_simp [hDA_pos.ne']
        rw [sub_mul, hdiag, hsum]
      rw [← abs_of_pos hS_pos, ← abs_mul, hrew]
      refine abs_le_intAbsMax ?_ ?_
      · simp only [Int.cast_sub, Int.cast_sum]
        linarith [Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => (hprod k).2]
      · simp only [Int.cast_sub, Int.cast_sum]
        linarith [Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => (hprod k).1]
    have hleZ : 2 * (∑ j : Fin 17, errJ j) ≤ S_AJ := of_decide_eq_true (list_all_finRange' hcontr_b i)
    have hleR : 2 * (∑ j : Fin 17, (errJ j : ℝ)) ≤ (S_AJ : ℝ) := by
      have h0 : ((2 * (∑ j : Fin 17, errJ j) : ℤ) : ℝ) ≤ (S_AJ : ℝ) := by exact_mod_cast hleZ
      simpa only [Int.cast_mul, Int.cast_ofNat, Int.cast_sum] using h0
    have hsum_le : (∑ j : Fin 17, |(if i = j then (1 : ℝ) else 0) - ∑ k : Fin 17, certA C i k * gauge17Jac u k j|) * (S_AJ : ℝ) ≤
        ∑ j : Fin 17, (errJ j : ℝ) := by
      rw [Finset.sum_mul]; exact Finset.sum_le_sum fun j _ => hterm j
    have hmul : (∑ j : Fin 17, |(if i = j then (1 : ℝ) else 0) - ∑ k : Fin 17, certA C i k * gauge17Jac u k j|) * (S_AJ : ℝ) ≤
        (1 / 2 : ℝ) * (S_AJ : ℝ) := by linarith
    exact le_of_mul_le_mul_right hmul hS_pos
  have hinv : ∀ i : Fin 17, ∑ j : Fin 17,
      |(if i = j then (1 : ℝ) else 0) - ∑ k : Fin 17, certB0 C i k * certA C k j| ≤ 1 / 2 := by
    intro i
    let S_BA : ℤ := (C.DB : ℤ) * (C.DA : ℤ)
    have hS_pos : (0 : ℝ) < (S_BA : ℝ) := by
      simp only [S_BA, Int.cast_mul, Int.cast_natCast]; exact mul_pos hDB_pos hDA_pos
    let errB : Fin 17 → ℤ := fun j =>
      intAbsMax ((if i = j then S_BA else 0) - ∑ k : Fin 17, C.B0_num i k * C.A_num k j)
                ((if i = j then S_BA else 0) - ∑ k : Fin 17, C.B0_num i k * C.A_num k j)
    have hterm : ∀ j : Fin 17,
        |(if i = j then (1 : ℝ) else 0) - ∑ k : Fin 17, certB0 C i k * certA C k j| * (S_BA : ℝ) ≤ (errB j : ℝ) := by
      intro j
      have hrew : ((if i = j then (1 : ℝ) else 0) - ∑ k : Fin 17, certB0 C i k * certA C k j) * (S_BA : ℝ) =
          (((if i = j then S_BA else 0) - ∑ k : Fin 17, C.B0_num i k * C.A_num k j : ℤ) : ℝ) := by
        have hdiag : (if i = j then (1 : ℝ) else 0) * (S_BA : ℝ) = ((if i = j then S_BA else 0 : ℤ) : ℝ) := by
          split_ifs <;> simp
        have hsum : (∑ k : Fin 17, certB0 C i k * certA C k j) * (S_BA : ℝ) =
            ∑ k : Fin 17, (C.B0_num i k : ℝ) * (C.A_num k j : ℝ) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => ?_
          simp only [certB0, certA, S_BA, Int.cast_mul, Int.cast_natCast]; field_simp [hDB_pos.ne', hDA_pos.ne']
        rw [sub_mul, hdiag, hsum]; simp only [Int.cast_sub, Int.cast_sum, Int.cast_mul]
      rw [← abs_of_pos hS_pos, ← abs_mul, hrew]
      exact abs_le_intAbsMax le_rfl le_rfl
    have hleZ : 2 * (∑ j : Fin 17, errB j) ≤ S_BA := of_decide_eq_true (list_all_finRange' hinv_b i)
    have hleR : 2 * (∑ j : Fin 17, (errB j : ℝ)) ≤ (S_BA : ℝ) := by
      have h0 : ((2 * (∑ j : Fin 17, errB j) : ℤ) : ℝ) ≤ (S_BA : ℝ) := by exact_mod_cast hleZ
      simpa only [Int.cast_mul, Int.cast_ofNat, Int.cast_sum] using h0
    have hsum_le : (∑ j : Fin 17, |(if i = j then (1 : ℝ) else 0) - ∑ k : Fin 17, certB0 C i k * certA C k j|) * (S_BA : ℝ) ≤
        ∑ j : Fin 17, (errB j : ℝ) := by
      rw [Finset.sum_mul]; exact Finset.sum_le_sum fun j _ => hterm j
    have hmul : (∑ j : Fin 17, |(if i = j then (1 : ℝ) else 0) - ∑ k : Fin 17, certB0 C i k * certA C k j|) * (S_BA : ℝ) ≤
        (1 / 2 : ℝ) * (S_BA : ℝ) := by linarith
    exact le_of_mul_le_mul_right hmul hS_pos
  exact ⟨hcf, hax, hdet2, htet, hcontr, hinv⟩

private lemma pair28_ne (p : Fin 28) : (pair28 p).1 ≠ (pair28 p).2 := by
  fin_cases p <;> decide

private lemma continuousAt_contrRowM (A : Fin 17 → Fin 17 → ℝ) (m0 : Fin 8 → ℝ) (u0 : Fin 17 → ℝ)
    (hm7 : m0 7 ≠ 0)
    (hcf : ∀ i j : Fin 8, i ≠ j → 0 < distSq (gauge17PosM m0 u0 i) (gauge17PosM m0 u0 j))
    (i : Fin 17) :
    ContinuousAt (contrRowM A i) (m0, u0) := by
  have hfun : contrRowM A i = fun z =>
      ∑ j : Fin 17, |(if i = j then (1 : ℝ) else 0) - ∑ k : Fin 17, A i k * gauge17JacM z.1 z.2 k j| := by
    ext z; exact contrRowM_eq A i z
  rw [hfun]
  refine continuousAt_finset_sum' _ fun j _ => ?_
  exact (continuousAt_const.sub (continuousAt_finset_sum' _ fun k _ =>
    continuousAt_const.mul (continuousAt_gauge17JacM m0 u0 hm7 hcf k j))).abs

private lemma eventually_contrRowM (A : Fin 17 → Fin 17 → ℝ) (ustar : Fin 17 → ℝ)
    (hcf1 : ∀ i j : Fin 8, i ≠ j → 0 < distSq (gauge17PosM (fun _ => 1) ustar i) (gauge17PosM (fun _ => 1) ustar j))
    (hcontr0 : ∀ i : Fin 17, contrRow A i ustar ≤ 1 / 2) :
    ∀ᶠ z in nhds ((fun _ : Fin 8 => (1 : ℝ)), ustar), ∀ i : Fin 17, contrRowM A i z ≤ 3 / 4 := by
  rw [Filter.eventually_all]
  intro i
  have hlt : contrRowM A i (fun _ => 1, ustar) < 3 / 4 := by
    rw [contrRowM_one]
    have hstep : ∀ x : ℝ, x ≤ 1 / 2 → x < 3 / 4 := fun x hx => by linarith
    exact hstep _ (hcontr0 i)
  exact ((continuousAt_contrRowM A (fun _ => 1) ustar (by norm_num) hcf1 i).eventually (gt_mem_nhds hlt)).mono fun z hz => hz.le

private lemma continue_cert_nhds_R0 (C : Gauge17Cert) (ustar : Fin 17 → ℝ)
    (hcf0 : ∀ i j : Fin 8, i ≠ j → 0 < distSq (gauge17Pos ustar i) (gauge17Pos ustar j))
    (hax0 : 1 - gauge17Pos ustar 7 0 ≠ 0)
    (hdet20 : (1 - gauge17Pos ustar 7 0) * (ustar 1 - gauge17Pos ustar 7 1) +
      gauge17Pos ustar 7 1 * (ustar 0 - gauge17Pos ustar 7 0) ≠ 0)
    (htet0 : tetDet6 (gauge17Pos ustar C.tetIdx.1) (gauge17Pos ustar C.tetIdx.2.1)
      (gauge17Pos ustar C.tetIdx.2.2.1) (gauge17Pos ustar C.tetIdx.2.2.2) ≠ 0)
    (hcontr0 : ∀ i : Fin 17, contrRow (certA C) i ustar ≤ 1 / 2) :
    ∃ R0 : ℝ, 0 < R0 ∧
      ∀ {z : (Fin 8 → ℝ) × (Fin 17 → ℝ)}, dist z (fun _ => 1, ustar) < R0 →
        (∀ p : Fin 28, 0 < distSq (gauge17PosM z.1 z.2 (pair28 p).1) (gauge17PosM z.1 z.2 (pair28 p).2)) ∧
        (1 - gauge17PosM z.1 z.2 7 0 ≠ 0) ∧
        ((1 - gauge17PosM z.1 z.2 7 0) * (z.2 1 - gauge17PosM z.1 z.2 7 1) +
          gauge17PosM z.1 z.2 7 1 * (z.2 0 - gauge17PosM z.1 z.2 7 0) ≠ 0) ∧
        (tetDet6 (gauge17PosM z.1 z.2 C.tetIdx.1) (gauge17PosM z.1 z.2 C.tetIdx.2.1)
          (gauge17PosM z.1 z.2 C.tetIdx.2.2.1) (gauge17PosM z.1 z.2 C.tetIdx.2.2.2) ≠ 0) ∧
        (∀ i : Fin 17, contrRowM (certA C) i z ≤ 3 / 4) := by
  let m1 : Fin 8 → ℝ := fun _ => 1
  have hm1_7 : m1 7 ≠ 0 := by simp [m1]
  have hpos_eq : gauge17PosM m1 ustar = gauge17Pos ustar := by
    ext i d; exact gauge17PosM_one ustar i d
  have hcf1 : ∀ i j : Fin 8, i ≠ j → 0 < distSq (gauge17PosM m1 ustar i) (gauge17PosM m1 ustar j) := by
    rw [hpos_eq]; exact hcf0
  have hev_cf : ∀ᶠ z in nhds (m1, ustar), ∀ p : Fin 28,
      0 < distSq (gauge17PosM z.1 z.2 (pair28 p).1) (gauge17PosM z.1 z.2 (pair28 p).2) := by
    rw [Filter.eventually_all]; intro p
    exact (continuousAt_distSq_gauge17PosM m1 ustar hm1_7 (pair28 p).1 (pair28 p).2).eventually
      (lt_mem_nhds (hcf1 _ _ (pair28_ne p)))
  have hev_ax : ∀ᶠ z in nhds (m1, ustar), 1 - gauge17PosM z.1 z.2 7 0 ≠ 0 := by
    have h0 : 1 - gauge17PosM m1 ustar 7 0 ≠ 0 := by rw [hpos_eq]; exact hax0
    exact (continuousAt_const.sub (continuousAt_gauge17PosM m1 ustar hm1_7 7 0)).eventually (isOpen_ne.mem_nhds h0)
  have hev_det2 : ∀ᶠ z in nhds (m1, ustar),
      (1 - gauge17PosM z.1 z.2 7 0) * (z.2 1 - gauge17PosM z.1 z.2 7 1) +
      gauge17PosM z.1 z.2 7 1 * (z.2 0 - gauge17PosM z.1 z.2 7 0) ≠ 0 := by
    have h0 : (1 - gauge17PosM m1 ustar 7 0) * (ustar 1 - gauge17PosM m1 ustar 7 1) +
        gauge17PosM m1 ustar 7 1 * (ustar 0 - gauge17PosM m1 ustar 7 0) ≠ 0 := by
      rw [hpos_eq]; exact hdet20
    have hc : ContinuousAt (fun z : (Fin 8 → ℝ) × (Fin 17 → ℝ) =>
        (1 - gauge17PosM z.1 z.2 7 0) * (z.2 1 - gauge17PosM z.1 z.2 7 1) +
        gauge17PosM z.1 z.2 7 1 * (z.2 0 - gauge17PosM z.1 z.2 7 0)) (m1, ustar) :=
      ((continuousAt_const.sub (continuousAt_gauge17PosM m1 ustar hm1_7 7 0)).mul
        (((continuous_apply (1 : Fin 17)).comp continuous_snd).continuousAt.sub
          (continuousAt_gauge17PosM m1 ustar hm1_7 7 1))).add
        ((continuousAt_gauge17PosM m1 ustar hm1_7 7 1).mul
          (((continuous_apply (0 : Fin 17)).comp continuous_snd).continuousAt.sub
            (continuousAt_gauge17PosM m1 ustar hm1_7 7 0)))
    exact hc.eventually (isOpen_ne.mem_nhds h0)
  have hev_tet : ∀ᶠ z in nhds (m1, ustar),
      tetDet6 (gauge17PosM z.1 z.2 C.tetIdx.1) (gauge17PosM z.1 z.2 C.tetIdx.2.1)
              (gauge17PosM z.1 z.2 C.tetIdx.2.2.1) (gauge17PosM z.1 z.2 C.tetIdx.2.2.2) ≠ 0 := by
    have h0 : tetDet6 (gauge17PosM m1 ustar C.tetIdx.1) (gauge17PosM m1 ustar C.tetIdx.2.1)
              (gauge17PosM m1 ustar C.tetIdx.2.2.1) (gauge17PosM m1 ustar C.tetIdx.2.2.2) ≠ 0 := by
      rw [hpos_eq]; exact htet0
    exact (continuousAt_tetDet6_gauge17PosM m1 ustar hm1_7 C.tetIdx.1 C.tetIdx.2.1 C.tetIdx.2.2.1 C.tetIdx.2.2.2).eventually
      (isOpen_ne.mem_nhds h0)
  have hev_contr : ∀ᶠ z in nhds (m1, ustar), ∀ i : Fin 17, contrRowM (certA C) i z ≤ 3 / 4 :=
    eventually_contrRowM (certA C) ustar hcf1 hcontr0
  have hev_all := hev_cf.and (hev_ax.and (hev_det2.and (hev_tet.and hev_contr)))
  rw [Metric.eventually_nhds_iff] at hev_all
  rcases hev_all with ⟨R0, hR0_pos, hR0⟩
  exact ⟨R0, hR0_pos, fun {z} hz => hR0 hz⟩

private lemma continue_cert_nhds_R1 (C : Gauge17Cert) (ustar : Fin 17 → ℝ) (r : ℝ) (hr_pos : 0 < r)
    (hu_cc : IsNewtonian8CC (gauge17Pos ustar) (fun _ => 1) (gauge17Lam ustar))
    (hcf1 : ∀ i j : Fin 8, i ≠ j → 0 < distSq (gauge17PosM (fun _ => 1) ustar i) (gauge17PosM (fun _ => 1) ustar j)) :
    ∃ R1 : ℝ, 0 < R1 ∧
      ∀ {m : Fin 8 → ℝ}, dist m (fun _ => 1) < R1 →
        ∀ i : Fin 17, |∑ k : Fin 17, certA C i k * gauge17FM m ustar k| ≤ r / 4 := by
  let m1 : Fin 8 → ℝ := fun _ => 1
  have hm1_7 : m1 7 ≠ 0 := by simp [m1]
  have hF0_zero : ∀ k : Fin 17, gauge17FM m1 ustar k = 0 := by
    intro k
    rw [gauge17FM_one]
    have hcc_eq := hu_cc.2.2 (gauge17Var k).1 (gauge17Var k).2
    have hcm : (∑ j : Fin 8, (1 : ℝ) * gauge17Pos ustar j (gauge17Var k).2) / (∑ _j : Fin 8, (1 : ℝ)) = 0 := by
      simp only [one_mul, gauge17Pos_com_zero, zero_div]
    rw [hcm, sub_zero] at hcc_eq
    unfold gauge17F force8
    have hrew : (∑ j : Fin 8, if j = (gauge17Var k).1 then 0 else
        (gauge17Pos ustar (gauge17Var k).1 (gauge17Var k).2 - gauge17Pos ustar j (gauge17Var k).2) *
          invCube (distSq (gauge17Pos ustar (gauge17Var k).1) (gauge17Pos ustar j))) =
        gauge17Lam ustar * gauge17Pos ustar (gauge17Var k).1 (gauge17Var k).2 := by
      simpa only [one_mul] using hcc_eq
    linarith
  have hcont_AF : ∀ i : Fin 17, ContinuousAt (fun m : Fin 8 → ℝ => ∑ k : Fin 17, certA C i k * gauge17FM m ustar k) m1 := by
    intro i
    refine continuousAt_finset_sum' _ fun k _ => continuousAt_const.mul ?_
    have h1 := continuousAt_gauge17FM m1 ustar hm1_7 hcf1 k
    have h2 : ContinuousAt (fun m : Fin 8 → ℝ => (m, ustar)) m1 :=
      (continuous_id.prodMk continuous_const).continuousAt
    exact ContinuousAt.comp (f := fun m : Fin 8 → ℝ => (m, ustar)) h1 h2
  have hev_AF : ∀ᶠ m in nhds m1, ∀ i : Fin 17, |∑ k : Fin 17, certA C i k * gauge17FM m ustar k| ≤ r / 4 := by
    rw [Filter.eventually_all]
    intro i
    have hval0 : |∑ k : Fin 17, certA C i k * gauge17FM m1 ustar k| < r / 4 := by
      simp [hF0_zero]; linarith
    exact ((hcont_AF i).abs.eventually (gt_mem_nhds hval0)).mono fun m hm => hm.le
  rw [Metric.eventually_nhds_iff] at hev_AF
  rcases hev_AF with ⟨R1, hR1_pos, hR1⟩
  exact ⟨R1, hR1_pos, fun {m} hm => hR1 hm⟩

/-- **Formal Mass-Perturbation Continuation Theorem (`continue_cert_near_equal_mass`):**
Every Lean-certified equal-mass configuration `C : Gauge17Cert` (`C.valid = true`) admits an
exact equal-mass root `u* ∈ closedBox C.x0 C.δ` that continues analytically to a strictly 3D,
17D-nondegenerate central configuration `u(m)` satisfying all 24 weighted Cartesian Newtonian
equations for every mass vector `m` sufficiently close to `(1, ..., 1)`, with `dist u(m) u* ≤ ε`
for arbitrarily small `ε > 0`. -/
theorem continue_cert_near_equal_mass (C : Gauge17Cert) (hval : C.valid = true) :
    ∃ ustar : Fin 17 → ℝ,
      ustar ∈ closedBox (fun k => (C.x0 k : ℝ)) (C.δ : ℝ) ∧
      ∀ ε > 0, ∃ η > 0, η ≤ 1 / 2 ∧
        ∀ m : Fin 8 → ℝ, (∀ i : Fin 8, |m i - 1| < η) →
          ∃ u : Fin 17 → ℝ,
            dist u ustar ≤ ε ∧
            IsNewtonian8CC (gauge17PosM m u) m (gauge17LamM m u) ∧
            Strictly3D8 (gauge17PosM m u) ∧
            (∀ v : Fin 17 → ℝ, (∀ r : Fin 17, ∑ k : Fin 17, gauge17JacM m u r k * v k = 0) → v = 0) := by
  rcases certify_gauge17_root C hval with ⟨ustar, hu_box, hu_cc, _, _⟩
  refine ⟨ustar, hu_box, fun ε hε => ?_⟩
  have ⟨hcf0, hax0, hdet20, htet0, hcontr0, hinv0⟩ := gauge17Cert_box_props C hval hu_box
  let m1 : Fin 8 → ℝ := fun _ => 1
  have hm1_7 : m1 7 ≠ 0 := by simp [m1]
  have hpos_eq : gauge17PosM m1 ustar = gauge17Pos ustar := by
    ext i d; exact gauge17PosM_one ustar i d
  have hcf1 : ∀ i j : Fin 8, i ≠ j → 0 < distSq (gauge17PosM m1 ustar i) (gauge17PosM m1 ustar j) := by
    rw [hpos_eq]; exact hcf0
  rcases continue_cert_nhds_R0 C ustar hcf0 hax0 hdet20 htet0 hcontr0 with ⟨R0, hR0_pos, hR0⟩
  let r : ℝ := min (ε / 2) (R0 / 2)
  have hr_pos : 0 < r := lt_min (half_pos hε) (half_pos hR0_pos)
  have hr_le_eps : r ≤ ε := le_trans (min_le_left _ _) (by linarith)
  have hr_lt_R0 : r < R0 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  rcases continue_cert_nhds_R1 C ustar r hr_pos hu_cc hcf1 with ⟨R1, hR1_pos, hR1⟩
  let η : ℝ := min (1 / 2) (min R0 R1)
  have hη_pos : 0 < η := lt_min (by norm_num) (lt_min hR0_pos hR1_pos)
  have hη_half : η ≤ 1 / 2 := min_le_left _ _
  have hη_R0 : η ≤ R0 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hη_R1 : η ≤ R1 := le_trans (min_le_right _ _) (min_le_right _ _)
  refine ⟨η, hη_pos, hη_half, fun m hm_ball => ?_⟩
  have hm_dist : dist m m1 < η := by
    rw [dist_pi_lt_iff hη_pos]
    intro i; simpa [m1, Real.dist_eq] using hm_ball i
  have hm_lt_R0 : dist m m1 < R0 := lt_of_lt_of_le hm_dist hη_R0
  have hm_lt_R1 : dist m m1 < R1 := lt_of_lt_of_le hm_dist hη_R1
  have hm_pos : ∀ i : Fin 8, 0 < m i := by
    intro i
    have h1 : |m i - 1| < 1 / 2 := lt_of_lt_of_le (hm_ball i) hη_half
    linarith [(abs_lt.mp h1).1]
  have hbox_R0 : ∀ u ∈ closedBox ustar r, dist (m, u) (m1, ustar) < R0 := by
    intro u hu
    rw [Prod.dist_eq, max_lt_iff]
    refine ⟨hm_lt_R0, lt_of_le_of_lt (dist_pi_le_of_forall hr_pos.le hu) hr_lt_R0⟩
  have hcf_box : ∀ u ∈ closedBox ustar r, ∀ i j : Fin 8, i ≠ j →
      0 < distSq (gauge17PosM m u i) (gauge17PosM m u j) := by
    intro u hu i j hij
    have hne : pair28Idx i j ≠ none := fun h => hij ((pair28Idx_none_iff i j).mp h)
    cases hidx : pair28Idx i j with
    | none => exact absurd hidx hne
    | some p =>
      rw [pair28Idx_some_distSq (gauge17PosM m u) i j p hidx]
      exact (hR0 (hbox_R0 u hu)).1 p
  have hderiv : ∀ x ∈ closedBox ustar r, ∀ y ∈ closedBox ustar r, ∀ i : Fin 17, ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s => gauge17FM m (fun j => x j + s * (y j - x j)) i)
        (∑ j : Fin 17, gauge17JacM m (fun j => x j + t * (y j - x j)) i j * (y j - x j)) t := by
    intro x hx y hy i t ht
    exact gauge17M_hasDerivAt_seg m x y t (hcf_box _ (closedBox_convex_seg hx hy ht.1 ht.2)) i
  have hcenter : ∀ i : Fin 17, |∑ k : Fin 17, certA C i k * gauge17FM m ustar k| ≤ r / 4 := hR1 hm_lt_R1
  have hcontr : ∀ u ∈ closedBox ustar r, ∀ i : Fin 17,
      ∑ j : Fin 17, |(if i = j then (1 : ℝ) else 0) - ∑ k : Fin 17, certA C i k * gauge17JacM m u k j| ≤ 3 / 4 :=
    fun u hu i => by rw [← contrRowM_eq (certA C) i (m, u)]; exact (hR0 (hbox_R0 u hu)).2.2.2.2 i
  rcases banach_krawczyk_fin_34 (gauge17FM m) (gauge17JacM m) ustar r hr_pos
      (certA C) (certB0 C) hderiv hcenter hcontr hinv0 with
    ⟨u, hu_box_r, hu_zero, hu_nondeg⟩
  have hprops := hR0 (hbox_R0 u hu_box_r)
  have hcc_m := gauge17_reconstruction_24eq_M m hm_pos u (hcf_box u hu_box_r)
    hprops.2.1 hprops.2.2.1 (fun k => congrFun hu_zero k)
  have h3d_m : Strictly3D8 (gauge17PosM m u) :=
    ⟨C.tetIdx.1, C.tetIdx.2.1, C.tetIdx.2.2.1, C.tetIdx.2.2.2, hprops.2.2.2.1⟩
  exact ⟨u, le_trans (dist_pi_le_of_forall hr_pos.le hu_box_r) hr_le_eps, hcc_m, h3d_m, hu_nondeg⟩

/-! ## Section 4: Fast Kernel-Certified `O(3)` Stabilizer Upper Bounds & Orbit Counting -/

/-- Exact normalized squared distance `2 * distSq (q i) (q j) / totalDistSq8 q`. -/
noncomputable def normDistPair8 (q : Fin 8 → Fin 3 → ℝ) (i j : Fin 8) : ℝ :=
  2 * distSq (q i) (q j) / totalDistSq8 q

lemma normDistPair8_eq_of_labeledO3 {p q : Fin 8 → Fin 3 → ℝ}
    (h : AreLabeledSimilarO3 p q) (hq_pos : 0 < totalDistSq8 q) (i j : Fin 8) :
    normDistPair8 p i j = normDistPair8 q i j := by
  rcases h with ⟨s, hs, hd⟩
  have htot : totalDistSq8 p = s * totalDistSq8 q := by
    unfold totalDistSq8; simp_rw [hd, ← Finset.mul_sum]
  unfold normDistPair8
  rw [hd i j, htot]
  have hs0 : s ≠ 0 := hs.ne'
  have hq0 : totalDistSq8 q ≠ 0 := hq_pos.ne'
  field_simp [hs0, hq0]

/-- Rational interval overlap test (`a ∩ b ≠ ∅`). -/
def ndOverlap8 (a b : QIvl) : Bool :=
  decide (a.lo ≤ b.hi) && decide (b.lo ≤ a.hi)

/-- Check if pair `(i, j)` and pair `(a, b)` have overlapping normalized distance intervals. -/
def pairCompat8 (ndB : Fin 28 → QIvl) (i j a b : Fin 8) : Bool :=
  match pair28Idx i j, pair28Idx a b with
  | some p, some q => ndOverlap8 (ndB p) (ndB q)
  | none, none => true
  | _, _ => false

/-- Check if `v` can be appended at index `k` to partial injection `chosen`. -/
def canExtend8 (ndB : Fin 28 → QIvl) (chosen : List (Fin 8)) (k : Fin 8) (v : Fin 8) : Bool :=
  !(chosen.contains v) &&
    (chosen.zipIdx).all (fun (ci, idx) =>
      if h : idx < 8 then pairCompat8 ndB ⟨idx, h⟩ k ci v else true)

/-- Fast DFS backtracking enumerator of all permutations `σ ∈ S_8` compatible with `ndB`. -/
def dfsCompat8 (ndB : Fin 28 → QIvl) : (step : ℕ) → List (Fin 8) → List (List (Fin 8))
  | 0, chosen => [chosen]
  | step + 1, chosen =>
    let kNat := 7 - step
    if hk : kNat < 8 then
      let k : Fin 8 := ⟨kNat, hk⟩
      (List.finRange 8).flatMap fun v =>
        if canExtend8 ndB chosen k v then
          dfsCompat8 ndB step (chosen ++ [v])
        else []
    else []

def compatPermsList8 (ndB : Fin 28 → QIvl) : List (List (Fin 8)) :=
  dfsCompat8 ndB 8 []

/-- Exact `O(3)` symmetry group orders `|G_k|` of `P01..P56`. -/
def symOrderO3_56 : Fin 56 → ℕ :=
  ![16, 8, 48, 8, 2, 4, 24, 10, 20, 4, 2, 2, 6, 6,
    2, 4, 4, 4, 12, 4, 4, 2, 4, 2, 6, 2, 1, 2,
    6, 2, 12, 12, 16, 4, 2, 2, 2, 2, 2, 14, 4, 2,
    2, 2, 12, 2, 2, 2, 4, 12, 4, 2, 24, 2, 6, 4]

theorem sum_orbit_O3_56 : ∑ k : Fin 56, 40320 / symOrderO3_56 k = 693528 := by
  rw [Fin.sum_univ_def]
  decide +kernel

theorem sum_orbit_SO3_56_double : 2 * 693528 = 1387056 := by decide

def checkStabBatch (start : ℕ) : Bool :=
  (List.finRange 7).all fun offset =>
    if h : start + offset.val < 56 then
      let k : Fin 56 := ⟨start + offset.val, h⟩
      decide ((compatPermsList8 (cert56 k).ndB).length ≤ symOrderO3_56 k)
    else true

private theorem stabO3_batch1 : checkStabBatch 0 = true := by decide +kernel
private theorem stabO3_batch2 : checkStabBatch 7 = true := by decide +kernel
private theorem stabO3_batch3 : checkStabBatch 14 = true := by decide +kernel
private theorem stabO3_batch4 : checkStabBatch 21 = true := by decide +kernel
private theorem stabO3_batch5 : checkStabBatch 28 = true := by decide +kernel
private theorem stabO3_batch6 : checkStabBatch 35 = true := by decide +kernel
private theorem stabO3_batch7 : checkStabBatch 42 = true := by decide +kernel
private theorem stabO3_batch8 : checkStabBatch 49 = true := by decide +kernel

/-- Kernel-verified `O(3)` stabilizer upper bounds for all 56 polyhedra (11,187 total DFS checks). -/
theorem all56_stab_O3_bounds (k : Fin 56) :
    (compatPermsList8 (cert56 k).ndB).length ≤ symOrderO3_56 k := by
  have hbatch : ∀ (start : ℕ), checkStabBatch start = true →
      start ≤ k.val → k.val < start + 7 →
      (compatPermsList8 (cert56 k).ndB).length ≤ symOrderO3_56 k := by
    intro start hb hlo hhi
    let off : Fin 7 := ⟨k.val - start, by omega⟩
    have h := list_all_finRange' hb off
    have hlt : start + off.val < 56 := by dsimp [off]; omega
    simp only [hlt, ↓reduceDIte] at h
    have hkeq : (⟨start + off.val, hlt⟩ : Fin 56) = k := Fin.ext (by dsimp [off]; omega)
    rw [hkeq] at h
    exact of_decide_eq_true h
  by_cases h1 : k.val < 7
  · exact hbatch 0 stabO3_batch1 (by omega) h1
  · by_cases h2 : k.val < 14
    · exact hbatch 7 stabO3_batch2 (by omega) h2
    · by_cases h3 : k.val < 21
      · exact hbatch 14 stabO3_batch3 (by omega) h3
      · by_cases h4 : k.val < 28
        · exact hbatch 21 stabO3_batch4 (by omega) h4
        · by_cases h5 : k.val < 35
          · exact hbatch 28 stabO3_batch5 (by omega) h5
          · by_cases h6 : k.val < 42
            · exact hbatch 35 stabO3_batch6 (by omega) h6
            · by_cases h7 : k.val < 49
              · exact hbatch 42 stabO3_batch7 (by omega) h7
              · exact hbatch 49 stabO3_batch8 (by omega) (by omega)

private def permPrefix8 (σ : Equiv.Perm (Fin 8)) : (m : ℕ) → List (Fin 8)
  | 0 => []
  | m + 1 => if h : m < 8 then permPrefix8 σ m ++ [σ ⟨m, h⟩] else permPrefix8 σ m

private lemma permPrefix8_length (σ : Equiv.Perm (Fin 8)) (m : ℕ) (hm : m ≤ 8) :
    (permPrefix8 σ m).length = m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hlt : m < 8 := by omega
    simp [permPrefix8, hlt, ih (by omega)]

private lemma permPrefix8_getElem (σ : Equiv.Perm (Fin 8)) (m : ℕ) (hm : m ≤ 8) (i : ℕ) (hi : i < m) :
    (permPrefix8 σ m)[i]'(by rw [permPrefix8_length σ m hm]; exact hi) = σ ⟨i, by omega⟩ := by
  induction m with
  | zero => omega
  | succ m ih =>
    have hlt : m < 8 := by omega
    simp only [permPrefix8, hlt, ↓reduceDIte]
    by_cases him : i < m
    · rw [List.getElem_append_left (by rw [permPrefix8_length σ m (by omega)]; exact him)]
      exact ih (by omega) him
    · have hieq : i = m := by omega
      subst hieq
      rw [List.getElem_append_right (by rw [permPrefix8_length σ i (by omega)])]
      simp [permPrefix8_length σ i (by omega)]

private lemma mem_permPrefix8_iff (σ : Equiv.Perm (Fin 8)) (m : ℕ) (hm : m ≤ 8) (v : Fin 8) :
    v ∈ permPrefix8 σ m ↔ ∃ i : Fin 8, i.val < m ∧ σ i = v := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨idx, hidx, hv⟩
    rw [permPrefix8_length σ m hm] at hidx
    rw [permPrefix8_getElem σ m hm idx hidx] at hv
    exact ⟨⟨idx, by omega⟩, hidx, hv⟩
  · rintro ⟨i, hi, rfl⟩
    refine ⟨i.val, by rw [permPrefix8_length σ m hm]; exact hi, ?_⟩
    exact permPrefix8_getElem σ m hm i.val hi

private lemma permPrefix8_zipIdx_mem (σ : Equiv.Perm (Fin 8)) (m : ℕ) (hm : m ≤ 8)
    (ci : Fin 8) (idx : ℕ) (hmem : (ci, idx) ∈ (permPrefix8 σ m).zipIdx) :
    ∃ h8 : idx < 8, idx < m ∧ ci = σ ⟨idx, h8⟩ := by
  have hget : (permPrefix8 σ m)[idx]? = some ci := by
    simpa only [Nat.zero_add, Nat.sub_zero] using (List.mem_zipIdx_iff_getElem?.mp hmem)
  have hlen : idx < (permPrefix8 σ m).length := by
    by_contra hge
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget
    exact Option.some_ne_none ci hget.symm
  have hltm : idx < m := by rwa [permPrefix8_length σ m hm] at hlen
  have h8 : idx < 8 := by omega
  rw [List.getElem?_eq_getElem hlen] at hget
  injection hget with hci
  rw [permPrefix8_getElem σ m hm idx hltm] at hci
  exact ⟨h8, hltm, hci.symm⟩

private lemma dfsCompat8_mem_of_perm (ndB : Fin 28 → QIvl) (σ : Equiv.Perm (Fin 8))
    (hcomp : ∀ a b : Fin 8, pairCompat8 ndB a b (σ a) (σ b) = true) :
    ∀ step : ℕ, step ≤ 8 → permPrefix8 σ 8 ∈ dfsCompat8 ndB step (permPrefix8 σ (8 - step)) := by
  intro step
  induction step with
  | zero => intro _; simp [dfsCompat8]
  | succ step ih =>
    intro hle
    have hk : 7 - step < 8 := by omega
    have hsub : 8 - (step + 1) = 7 - step := by omega
    have hsub2 : 8 - step = (7 - step) + 1 := by omega
    simp only [dfsCompat8, hk, ↓reduceDIte, List.mem_flatMap]
    refine ⟨σ ⟨7 - step, hk⟩, List.mem_finRange _, ?_⟩
    have hcan : canExtend8 ndB (permPrefix8 σ (8 - (step + 1))) ⟨7 - step, hk⟩ (σ ⟨7 - step, hk⟩) = true := by
      unfold canExtend8
      rw [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true]
      constructor
      · by_contra hne
        have htrue : (permPrefix8 σ (8 - (step + 1))).contains (σ ⟨7 - step, hk⟩) = true :=
          Bool.eq_true_of_not_eq_false hne
        have hmem : σ ⟨7 - step, hk⟩ ∈ permPrefix8 σ (8 - (step + 1)) := List.contains_iff_mem.mp htrue
        rcases (mem_permPrefix8_iff σ (8 - (step + 1)) (by omega) _).mp hmem with ⟨i, hi, heq⟩
        have := σ.injective heq
        have : i.val = 7 - step := congrArg Fin.val this
        omega
      · rintro ⟨ci, idx⟩ hmem
        have ⟨hidx8, _, hci⟩ := permPrefix8_zipIdx_mem σ (8 - (step + 1)) (by omega) ci idx hmem
        simp only [hidx8, ↓reduceDIte, hci]
        exact hcomp ⟨idx, hidx8⟩ ⟨7 - step, hk⟩
    simp only [hcan, ↓reduceIte]
    have hpref : permPrefix8 σ (8 - (step + 1)) ++ [σ ⟨7 - step, hk⟩] = permPrefix8 σ (8 - step) := by
      rw [hsub, hsub2]; simp [permPrefix8, hk]
    rw [hpref]
    exact ih (by omega)

lemma mem_compatPermsList8_of_perm (ndB : Fin 28 → QIvl) (σ : Equiv.Perm (Fin 8))
    (hcomp : ∀ a b : Fin 8, pairCompat8 ndB a b (σ a) (σ b) = true) :
    permPrefix8 σ 8 ∈ compatPermsList8 ndB := by
  simpa [compatPermsList8, permPrefix8] using dfsCompat8_mem_of_perm ndB σ hcomp 8 le_rfl

lemma permPrefix8_injective : Function.Injective (fun σ : Equiv.Perm (Fin 8) => permPrefix8 σ 8) := by
  intro σ1 σ2 heq
  ext i
  have h1 := permPrefix8_getElem σ1 8 le_rfl i.val i.isLt
  have h2 := permPrefix8_getElem σ2 8 le_rfl i.val i.isLt
  have hget : (permPrefix8 σ1 8)[i.val]'(by rw [permPrefix8_length σ1 8 le_rfl]; exact i.isLt) =
      (permPrefix8 σ2 8)[i.val]'(by rw [permPrefix8_length σ2 8 le_rfl]; exact i.isLt) := by
    congr 1
  rw [h1, h2] at hget
  exact congrArg Fin.val hget

/-- Cardinality of compatible `O(3)` permutations is bounded by `symOrderO3_56 k`. -/
lemma card_compat_O3_le_56 (k : Fin 56) :
    ((Finset.univ : Finset (Equiv.Perm (Fin 8))).filter fun σ =>
      ∀ a b : Fin 8, pairCompat8 (cert56 k).ndB a b (σ a) (σ b) = true).card ≤ symOrderO3_56 k := by
  calc ((Finset.univ : Finset (Equiv.Perm (Fin 8))).filter fun σ =>
          ∀ a b : Fin 8, pairCompat8 (cert56 k).ndB a b (σ a) (σ b) = true).card
      = (((Finset.univ : Finset (Equiv.Perm (Fin 8))).filter fun σ =>
          ∀ a b : Fin 8, pairCompat8 (cert56 k).ndB a b (σ a) (σ b) = true).image
          (fun σ => permPrefix8 σ 8)).card :=
        (Finset.card_image_of_injective _ permPrefix8_injective).symm
    _ ≤ (compatPermsList8 (cert56 k).ndB).toFinset.card := by
        refine Finset.card_le_card fun L hL => ?_
        rcases Finset.mem_image.mp hL with ⟨σ, hσ, rfl⟩
        exact List.mem_toFinset.mpr (mem_compatPermsList8_of_perm _ σ (Finset.mem_filter.mp hσ).2)
    _ ≤ (compatPermsList8 (cert56 k).ndB).length := List.toFinset_card_le _
    _ ≤ symOrderO3_56 k := all56_stab_O3_bounds k

/-- Greedy orbit-counting lemma: if every `x ∈ T` is related by a symmetric relation `R` to at
most `d` elements of `T`, then `T` contains an `R`-independent subset `S ⊆ T` with `T.card ≤ S.card * d`. -/
lemma exists_independent_subset_of_deg_le {α : Type*} [DecidableEq α]
    (R : α → α → Prop) [DecidableRel R] (hrefl : ∀ x, R x x) (hsym : ∀ x y, R x y → R y x)
    (d : ℕ) (T : Finset α) (hdeg : ∀ x ∈ T, (T.filter (R x)).card ≤ d) :
    ∃ S : Finset α, S ⊆ T ∧ (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ R x y) ∧ T.card ≤ S.card * d := by
  classical
  induction hn : T.card using Nat.strong_induction_on generalizing T with
  | _ n ih =>
    by_cases hT : T = ∅
    · subst hT; refine ⟨∅, Finset.Subset.refl _, by simp, ?_⟩; simp at hn; omega
    · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hT
      let rem := T.filter (fun y => ¬ R x y)
      have hx_not_rem : x ∉ rem := by simp [rem, hrefl x]
      have hrem_sub : rem ⊆ T := Finset.filter_subset _ _
      have hrem_lt : rem.card < n := by
        rw [← hn]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hrem_sub, fun h => hx_not_rem (h ▸ hx)⟩)
      have hdeg_rem : ∀ y ∈ rem, (rem.filter (R y)).card ≤ d := fun y hy =>
        le_trans (Finset.card_le_card (Finset.filter_subset_filter _ hrem_sub)) (hdeg y (hrem_sub hy))
      rcases ih rem.card hrem_lt rem hdeg_rem rfl with ⟨S, hS_sub, hS_ind, hS_card⟩
      refine ⟨insert x S, Finset.insert_subset hx (hS_sub.trans hrem_sub), ?_, ?_⟩
      · intro a ha b hb hne
        rcases Finset.mem_insert.mp ha with rfl | haS
        · rcases Finset.mem_insert.mp hb with rfl | hbS
          · exact absurd rfl hne
          · exact (Finset.mem_filter.mp (hS_sub hbS)).2
        · rcases Finset.mem_insert.mp hb with rfl | hbS
          · intro hba; exact (Finset.mem_filter.mp (hS_sub haS)).2 (hsym _ _ hba)
          · exact hS_ind a haS b hbS hne
      · have hx_not_S : x ∉ S := fun h => hx_not_rem (hS_sub h)
        have hdisj : Disjoint (T.filter (R x)) rem :=
          Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
        have hunion : T.filter (R x) ∪ rem = T := by
          ext y; simp only [Finset.mem_union, Finset.mem_filter, rem]; tauto
        have hsplit : T.card = (T.filter (R x)).card + rem.card := by
          calc T.card = (T.filter (R x) ∪ rem).card := congrArg Finset.card hunion.symm
            _ = (T.filter (R x)).card + rem.card := Finset.card_union_of_disjoint hdisj
        rw [Finset.card_insert_of_notMem hx_not_S, Nat.succ_mul]
        have hd_x := hdeg x hx
        omega

/-! ## Section 5: Open Persistence of Asymmetry (`P27`) and Chirality (`P27`, `P35`) -/

private lemma cramer3_zero_of_tetDet6_ne_zero' {p0 p1 p2 p3 : Fin 3 → ℝ}
    (hdet : tetDet6 p0 p1 p2 p3 ≠ 0) {n0 n1 n2 : ℝ}
    (h1 : n0 * (p1 0 - p0 0) + n1 * (p1 1 - p0 1) + n2 * (p1 2 - p0 2) = 0)
    (h2 : n0 * (p2 0 - p0 0) + n1 * (p2 1 - p0 1) + n2 * (p2 2 - p0 2) = 0)
    (h3 : n0 * (p3 0 - p0 0) + n1 * (p3 1 - p0 1) + n2 * (p3 2 - p0 2) = 0) :
    n0 = 0 ∧ n1 = 0 ∧ n2 = 0 := by
  have hid0 : n0 * tetDet6 p0 p1 p2 p3 = 0 := by
    unfold tetDet6
    linear_combination
      ((p2 1 - p0 1) * (p3 2 - p0 2) - (p2 2 - p0 2) * (p3 1 - p0 1)) * h1
      - ((p1 1 - p0 1) * (p3 2 - p0 2) - (p1 2 - p0 2) * (p3 1 - p0 1)) * h2
      + ((p1 1 - p0 1) * (p2 2 - p0 2) - (p1 2 - p0 2) * (p2 1 - p0 1)) * h3
  have hid1 : n1 * tetDet6 p0 p1 p2 p3 = 0 := by
    unfold tetDet6
    linear_combination
      -((p2 0 - p0 0) * (p3 2 - p0 2) - (p2 2 - p0 2) * (p3 0 - p0 0)) * h1
      + ((p1 0 - p0 0) * (p3 2 - p0 2) - (p1 2 - p0 2) * (p3 0 - p0 0)) * h2
      - ((p1 0 - p0 0) * (p2 2 - p0 2) - (p1 2 - p0 2) * (p2 0 - p0 0)) * h3
  have hid2 : n2 * tetDet6 p0 p1 p2 p3 = 0 := by
    unfold tetDet6
    linear_combination
      ((p2 0 - p0 0) * (p3 1 - p0 1) - (p2 1 - p0 1) * (p3 0 - p0 0)) * h1
      - ((p1 0 - p0 0) * (p3 1 - p0 1) - (p1 1 - p0 1) * (p3 0 - p0 0)) * h2
      + ((p1 0 - p0 0) * (p2 1 - p0 1) - (p1 1 - p0 1) * (p2 0 - p0 0)) * h3
  exact ⟨(mul_eq_zero.mp hid0).resolve_right hdet,
         (mul_eq_zero.mp hid1).resolve_right hdet,
         (mul_eq_zero.mp hid2).resolve_right hdet⟩

/-- Pure open criterion for `IsAsymmetric8 q ∧ IsChiral8 q`: nonzero `totalDistSq8`,
nondegenerate tetrahedron, and pairwise distinct `rho8 q i`. -/
lemma asymmetric_and_chiral_of_distinct_rho {q : Fin 8 → Fin 3 → ℝ}
    (htot_pos : 0 < totalDistSq8 q)
    {a b c0 d0 : Fin 8} (hdet : tetDet6 (q a) (q b) (q c0) (q d0) ≠ 0)
    (hrho_inj : ∀ i j : Fin 8, i ≠ j → rho8 q i ≠ rho8 q j) :
    IsAsymmetric8 q ∧ IsChiral8 q := by
  have hsigma_id : ∀ (σ : Equiv.Perm (Fin 8)), (∀ i : Fin 8, rho8 q (σ i) = rho8 q i) → σ = 1 := by
    intro σ hrho; exact Equiv.ext fun i => by by_contra hne; exact hrho_inj (σ i) i hne (hrho i)
  constructor
  · intro s R t σ hs hO hmap
    have hdist : ∀ i j : Fin 8, distSq (q (σ i)) (q (σ j)) = s ^ 2 * distSq (q i) (q j) := by
      intro i j
      have hi : q (σ i) = fun d => s * mulVec3 R (q i) d + t d := funext (hmap i)
      have hj : q (σ j) = fun d => s * mulVec3 R (q j) d + t d := funext (hmap j)
      rw [hi, hj]; exact distSq_apply_orth hO s t (q i) (q j)
    have ⟨hs1, _, hrho⟩ := distSq_perm_forces_scale_one_and_rho8 hs htot_pos hdist
    have hσ1 : σ = 1 := hsigma_id σ hrho
    have hfix : ∀ i d, q i d = mulVec3 R (q i) d + t d := by
      intro i d; have h := hmap i d; rw [hσ1, hs1] at h; simpa using h
    have hR : ∀ r c : Fin 3, R r c = if r = c then 1 else 0 := by
      intro r
      have hdiff : ∀ k : Fin 8,
          (R r 0 - if r = 0 then 1 else 0) * (q k 0 - q a 0) +
          (R r 1 - if r = 1 then 1 else 0) * (q k 1 - q a 1) +
          (R r 2 - if r = 2 then 1 else 0) * (q k 2 - q a 2) = 0 := by
        intro k; fin_cases r
        · have hk := hfix k 0; have ha := hfix a 0
          unfold mulVec3 at hk ha; rw [Fin.sum_univ_three] at hk ha
          change (R 0 0 - 1) * (q k 0 - q a 0) + (R 0 1 - 0) * (q k 1 - q a 1) + (R 0 2 - 0) * (q k 2 - q a 2) = 0
          linarith
        · have hk := hfix k 1; have ha := hfix a 1
          unfold mulVec3 at hk ha; rw [Fin.sum_univ_three] at hk ha
          change (R 1 0 - 0) * (q k 0 - q a 0) + (R 1 1 - 1) * (q k 1 - q a 1) + (R 1 2 - 0) * (q k 2 - q a 2) = 0
          linarith
        · have hk := hfix k 2; have ha := hfix a 2
          unfold mulVec3 at hk ha; rw [Fin.sum_univ_three] at hk ha
          change (R 2 0 - 0) * (q k 0 - q a 0) + (R 2 1 - 0) * (q k 1 - q a 1) + (R 2 2 - 1) * (q k 2 - q a 2) = 0
          linarith
      have ⟨h0, h1, h2⟩ := cramer3_zero_of_tetDet6_ne_zero' hdet (hdiff b) (hdiff c0) (hdiff d0)
      intro c; fin_cases c
      · change R r 0 = if r = 0 then 1 else 0; linarith
      · change R r 1 = if r = 1 then 1 else 0; linarith
      · change R r 2 = if r = 2 then 1 else 0; linarith
    have ht : ∀ d : Fin 3, t d = 0 := by
      intro d; fin_cases d
      · have ha := hfix a 0; unfold mulVec3 at ha; rw [Fin.sum_univ_three, hR 0 0, hR 0 1, hR 0 2] at ha
        simp at ha; change t 0 = 0; linarith
      · have ha := hfix a 1; unfold mulVec3 at ha; rw [Fin.sum_univ_three, hR 1 0, hR 1 1, hR 1 2] at ha
        simp at ha; change t 1 = 0; linarith
      · have ha := hfix a 2; unfold mulVec3 at ha; rw [Fin.sum_univ_three, hR 2 0, hR 2 1, hR 2 2] at ha
        simp at ha; change t 2 = 0; linarith
    exact ⟨hs1, hR, ht, hσ1⟩
  · rintro ⟨s, R, t, σ, hs, ⟨hO, hdetR⟩, hmap⟩
    have hdist : ∀ i j : Fin 8, distSq (q (σ i)) (q (σ j)) = s ^ 2 * distSq (q i) (q j) := by
      intro i j
      have hi : q (σ i) = fun d => s * mulVec3 R (reflect3 (q i)) d + t d := funext (hmap i)
      have hj : q (σ j) = fun d => s * mulVec3 R (reflect3 (q j)) d + t d := funext (hmap j)
      rw [hi, hj, distSq_apply_orth hO s t (reflect3 (q i)) (reflect3 (q j)), distSq_reflect3]
    have ⟨hs1, _, hrho⟩ := distSq_perm_forces_scale_one_and_rho8 hs htot_pos hdist
    have hσ1 : σ = 1 := hsigma_id σ hrho
    have hfa : q a = fun d => s * mulVec3 R (reflect3 (q a)) d + t d := by have := funext (hmap a); rwa [hσ1] at this
    have hfb : q b = fun d => s * mulVec3 R (reflect3 (q b)) d + t d := by have := funext (hmap b); rwa [hσ1] at this
    have hfc : q c0 = fun d => s * mulVec3 R (reflect3 (q c0)) d + t d := by have := funext (hmap c0); rwa [hσ1] at this
    have hfd : q d0 = fun d => s * mulVec3 R (reflect3 (q d0)) d + t d := by have := funext (hmap d0); rwa [hσ1] at this
    have hvol : tetDet6 (q a) (q b) (q c0) (q d0) = -(tetDet6 (q a) (q b) (q c0) (q d0)) := by
      conv_lhs => rw [hfa, hfb, hfc, hfd]
      rw [tetDet6_apply_lin_add, tetDet6_reflect3, hs1, hdetR]; ring
    exact hdet (by linarith)

/-- Pure open criterion for `IsChiral8 q` around a `C_2`-paired configuration (`P35`):
every inter-pair `rho8` is distinct, and every one of the 16 orbit-preserving masks either breaks
a pairwise distance or has strictly positive product of `tetDet6` with the base tetrahedron. -/
lemma c2_chiral_of_open_conds {q : Fin 8 → Fin 3 → ℝ}
    (pairOf : Fin 8 → Fin 8) (reps : Fin 4 → Fin 8)
    (hinv : ∀ i : Fin 8, pairOf (pairOf i) = i ∧ pairOf i ≠ i)
    (hcov : ∀ i : Fin 8, ∃ r : Fin 4, i = reps r ∨ i = pairOf (reps r))
    (hrep_disj : ∀ r s : Fin 4, r ≠ s → reps r ≠ reps s ∧ reps r ≠ pairOf (reps s))
    (htot_pos : 0 < totalDistSq8 q)
    {a b c0 d0 : Fin 8}
    (hrho_sep : ∀ i j : Fin 8, j ≠ i → j ≠ pairOf i → rho8 q i ≠ rho8 q j)
    (hmasks : ∀ mask : Fin 16,
      let f := candPermC2 pairOf reps mask
      (∃ i j : Fin 8, distSq (q i) (q j) ≠ distSq (q (f i)) (q (f j))) ∨
      0 < tetDet6 (q a) (q b) (q c0) (q d0) * tetDet6 (q (f a)) (q (f b)) (q (f c0)) (q (f d0))) :
    IsChiral8 q := by
  rintro ⟨s, R, t, σ, hs, ⟨hO, hdetR⟩, hmap⟩
  have hdist_s : ∀ i j : Fin 8, distSq (q (σ i)) (q (σ j)) = s ^ 2 * distSq (q i) (q j) := by
    intro i j
    have hi : q (σ i) = fun d => s * mulVec3 R (reflect3 (q i)) d + t d := funext (hmap i)
    have hj : q (σ j) = fun d => s * mulVec3 R (reflect3 (q j)) d + t d := funext (hmap j)
    rw [hi, hj, distSq_apply_orth hO s t (reflect3 (q i)) (reflect3 (q j)), distSq_reflect3]
  have ⟨hs1, hdist, hrho⟩ := distSq_perm_forces_scale_one_and_rho8 hs htot_pos hdist_s
  have hσ_pair : ∀ i : Fin 8, σ i = i ∨ σ i = pairOf i := by
    intro i; by_contra hnot; push Not at hnot
    exact hrho_sep i (σ i) hnot.1 hnot.2 (hrho i).symm
  have hσ_pair_eq : ∀ i : Fin 8,
      (σ i = pairOf i → σ (pairOf i) = i) ∧ (σ i = i → σ (pairOf i) = pairOf i) := by
    intro i; have hpi := hσ_pair (pairOf i); rw [(hinv i).1] at hpi
    constructor
    · intro hsw; rcases hpi with hfix | hback
      · exact absurd (σ.injective (hfix.trans hsw.symm)) (hinv i).2
      · exact hback
    · intro hfix; rcases hpi with hstay | hback
      · exact hstay
      · exact absurd (σ.injective (hback.trans hfix.symm)) (hinv i).2
  let b0 : ℕ := if σ (reps 0) = pairOf (reps 0) then 1 else 0
  let b1 : ℕ := if σ (reps 1) = pairOf (reps 1) then 1 else 0
  let b2 : ℕ := if σ (reps 2) = pairOf (reps 2) then 1 else 0
  let b3 : ℕ := if σ (reps 3) = pairOf (reps 3) then 1 else 0
  have hb0 : b0 ≤ 1 := by dsimp [b0]; split_ifs <;> omega
  have hb1 : b1 ≤ 1 := by dsimp [b1]; split_ifs <;> omega
  have hb2 : b2 ≤ 1 := by dsimp [b2]; split_ifs <;> omega
  have hb3 : b3 ≤ 1 := by dsimp [b3]; split_ifs <;> omega
  let mask : Fin 16 := ⟨b0 + 2 * b1 + 4 * b2 + 8 * b3, by omega⟩
  have hm0 : (mask.val % 2 == 1) = (decide (σ (reps 0) = pairOf (reps 0))) := by
    have hmod : mask.val % 2 = b0 := by dsimp [mask]; omega
    rw [hmod]; dsimp [b0]; split_ifs with h <;> simp [h]
  have hm1 : ((mask.val / 2) % 2 == 1) = (decide (σ (reps 1) = pairOf (reps 1))) := by
    have hmod : (mask.val / 2) % 2 = b1 := by dsimp [mask]; omega
    rw [hmod]; dsimp [b1]; split_ifs with h <;> simp [h]
  have hm2 : ((mask.val / 4) % 2 == 1) = (decide (σ (reps 2) = pairOf (reps 2))) := by
    have hmod : (mask.val / 4) % 2 = b2 := by dsimp [mask]; omega
    rw [hmod]; dsimp [b2]; split_ifs with h <;> simp [h]
  have hm3 : ((mask.val / 8) % 2 == 1) = (decide (σ (reps 3) = pairOf (reps 3))) := by
    have hmod : (mask.val / 8) % 2 = b3 := by dsimp [mask]; omega
    rw [hmod]; dsimp [b3]; split_ifs with h <;> simp [h]
  have hσ_eq_cand : ∀ i : Fin 8, σ i = candPermC2 pairOf reps mask i := by
    intro i
    rcases hcov i with ⟨r, hr_mem⟩
    have hpair_apply : ∀ (s0 : Fin 4), i = reps s0 ∨ i = pairOf (reps s0) →
        σ i = if decide (σ (reps s0) = pairOf (reps s0)) then pairOf i else i := by
      intro s0 hi_s; rcases hi_s with rfl | rfl
      · rcases hσ_pair (reps s0) with hfix | hsw
        · have hne : σ (reps s0) ≠ pairOf (reps s0) := by rw [hfix]; exact (hinv _).2.symm
          simp [hfix, hne]
        · simp [hsw]
      · rcases hσ_pair (reps s0) with hfix | hsw
        · have hne : σ (reps s0) ≠ pairOf (reps s0) := by rw [hfix]; exact (hinv _).2.symm
          simp [hne, (hσ_pair_eq (reps s0)).2 hfix]
        · simp [hsw, (hσ_pair_eq (reps s0)).1 hsw, (hinv _).1]
    have hnot_in : ∀ s0 : Fin 4, s0 ≠ r → ¬ (i = reps s0 ∨ i = pairOf (reps s0)) := by
      intro s0 hne hi_s
      have ⟨h1, h2⟩ := hrep_disj s0 r hne; have ⟨h3, h4⟩ := hrep_disj r s0 hne.symm
      rcases hr_mem with rfl | rfl <;> rcases hi_s with heq | heq
      · exact h3 heq
      · exact h4 heq
      · exact h2 heq.symm
      · have : reps r = reps s0 := by have := congrArg pairOf heq; rwa [(hinv _).1, (hinv _).1] at this
        exact h3 this
    unfold candPermC2; rw [hm0, hm1, hm2, hm3]
    fin_cases r
    · have hr0 : i = reps 0 ∨ i = pairOf (reps 0) := hr_mem
      simp only [hr0, ↓reduceIte]; exact hpair_apply 0 hr0
    · have h0 := hnot_in 0 (by decide)
      have hr1 : i = reps 1 ∨ i = pairOf (reps 1) := hr_mem
      simp only [h0, hr1, ↓reduceIte]; exact hpair_apply 1 hr1
    · have h0 := hnot_in 0 (by decide); have h1 := hnot_in 1 (by decide)
      have hr2 : i = reps 2 ∨ i = pairOf (reps 2) := hr_mem
      simp only [h0, h1, hr2, ↓reduceIte]; exact hpair_apply 2 hr2
    · have h0 := hnot_in 0 (by decide); have h1 := hnot_in 1 (by decide); have h2 := hnot_in 2 (by decide)
      have hr3 : i = reps 3 ∨ i = pairOf (reps 3) := hr_mem
      simp only [h0, h1, h2, ↓reduceIte]; exact hpair_apply 3 hr3
  rcases hmasks mask with ⟨i, j, hne⟩ | hpos
  · rw [← hσ_eq_cand i, ← hσ_eq_cand j] at hne
    exact hne (hdist i j).symm
  · rw [← hσ_eq_cand a, ← hσ_eq_cand b, ← hσ_eq_cand c0, ← hσ_eq_cand d0] at hpos
    have hvol : tetDet6 (q (σ a)) (q (σ b)) (q (σ c0)) (q (σ d0)) = -(tetDet6 (q a) (q b) (q c0) (q d0)) := by
      have hfa : q (σ a) = fun d => s * mulVec3 R (reflect3 (q a)) d + t d := funext (hmap a)
      have hfb : q (σ b) = fun d => s * mulVec3 R (reflect3 (q b)) d + t d := funext (hmap b)
      have hfc : q (σ c0) = fun d => s * mulVec3 R (reflect3 (q c0)) d + t d := funext (hmap c0)
      have hfd : q (σ d0) = fun d => s * mulVec3 R (reflect3 (q d0)) d + t d := funext (hmap d0)
      rw [hfa, hfb, hfc, hfd, tetDet6_apply_lin_add, tetDet6_reflect3, hs1, hdetR]; ring
    rw [hvol] at hpos
    nlinarith [sq_nonneg (tetDet6 (q a) (q b) (q c0) (q d0))]

/-! ## Section 6: Shared 56-Branch Perturbation Core & All Four Master Theorems -/

private lemma pair28Idx_card_none' :
    ((Finset.univ : Finset (Fin 8 × Fin 8)).filter fun ij => pair28Idx ij.1 ij.2 = none).card = 8 := by
  decide

private lemma pair28Idx_card_some' (p : Fin 28) :
    ((Finset.univ : Finset (Fin 8 × Fin 8)).filter fun ij => pair28Idx ij.1 ij.2 = some p).card = 2 := by
  fin_cases p <;> decide

private lemma totalDistSq8_eq_two_sum28' (q : Fin 8 → Fin 3 → ℝ) :
    totalDistSq8 q = 2 * ∑ p : Fin 28, distSq (q (pair28 p).1) (q (pair28 p).2) := by
  classical
  unfold totalDistSq8
  rw [← Fintype.sum_prod_type']
  have hpart : ∑ ij : Fin 8 × Fin 8, distSq (q ij.1) (q ij.2) =
      ∑ o : Option (Fin 28), ∑ ij ∈ Finset.univ.filter (fun ij : Fin 8 × Fin 8 => pair28Idx ij.1 ij.2 = o),
        distSq (q ij.1) (q ij.2) :=
    (Finset.sum_fiberwise_of_maps_to (g := fun ij : Fin 8 × Fin 8 => pair28Idx ij.1 ij.2)
      (fun _ _ => Finset.mem_univ _) _).symm
  rw [hpart, Fintype.sum_option]
  have h0 : ∑ ij ∈ Finset.univ.filter (fun ij : Fin 8 × Fin 8 => pair28Idx ij.1 ij.2 = none),
      distSq (q ij.1) (q ij.2) = 0 := by
    refine Finset.sum_eq_zero fun ij hij => ?_
    rw [(pair28Idx_none_iff ij.1 ij.2).mp (Finset.mem_filter.mp hij).2, distSq_self]
  rw [h0, zero_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hconst : ∑ ij ∈ Finset.univ.filter (fun ij : Fin 8 × Fin 8 => pair28Idx ij.1 ij.2 = some p),
      distSq (q ij.1) (q ij.2) =
      ∑ _ij ∈ Finset.univ.filter (fun ij : Fin 8 × Fin 8 => pair28Idx ij.1 ij.2 = some p),
        distSq (q (pair28 p).1) (q (pair28 p).2) :=
    Finset.sum_congr rfl fun ij hij => pair28Idx_some_distSq q ij.1 ij.2 p (Finset.mem_filter.mp hij).2
  rw [hconst, Finset.sum_const, pair28Idx_card_some' p, nsmul_eq_mul]; norm_num

private lemma gauge17Cert_ndB_mem (C : Gauge17Cert) (hval : C.valid = true)
    {u : Fin 17 → ℝ} (hu : u ∈ closedBox (fun k => (C.x0 k : ℝ)) (C.δ : ℝ)) :
    0 < totalDistSq8 (gauge17Pos u) ∧
    ∀ p : Fin 28, (C.ndB p).Mem (normDistPair8 (gauge17Pos u) (pair28 p).1 (pair28 p).2) := by
  unfold Gauge17Cert.valid at hval
  simp only [Bool.and_eq_true] at hval
  rcases hval with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, hB_chk⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hnd_sub⟩, _⟩, _⟩, _⟩
  let q := gauge17Pos u
  let qBI := gauge17PosIvl C.boxIvl
  let rBI := dist28Ivls qBI
  let SI := QIvl.sumFin rBI
  have hbox_mem : ∀ k : Fin 17, (C.boxIvl k).Mem (u k) := fun k => by
    have hk := abs_le.mp (hu k)
    simp only [Gauge17Cert.boxIvl, QIvl.Mem, Rat.cast_sub, Rat.cast_add]
    exact ⟨by linarith [hk.1], by linarith [hk.2]⟩
  have hq : ∀ i d, (qBI i d).Mem (q i d) := fun i d => gauge17PosIvl_sound hbox_mem i d
  let dR : Fin 28 → ℝ := fun p => distSq (q (pair28 p).1) (q (pair28 p).2)
  let SR : ℝ := ∑ p : Fin 28, dR p
  have hd_mem : ∀ p : Fin 28, (rBI p).Mem (dR p) := fun p => distSqIvl_sound hq (pair28 p).1 (pair28 p).2
  have hr_pos : ∀ p : Fin 28, (0 : ℝ) < ((rBI p).lo : ℝ) := fun p => by
    have h := list_all_finRange' hB_chk p
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact_mod_cast h.1.1.1.1.1
  have hd_pos : ∀ p : Fin 28, 0 < dR p := fun p => lt_of_lt_of_le (hr_pos p) (hd_mem p).1
  have hS_mem : SI.Mem SR := QIvl.mem_sumFin hd_mem
  have hSI_lo_pos : (0 : ℝ) < (SI.lo : ℝ) := by
    simp only [SI, QIvl.sumFin, Rat.cast_sum]
    exact Finset.sum_pos (fun p _ => hr_pos p) Finset.univ_nonempty
  have hSR_pos : 0 < SR := lt_of_lt_of_le hSI_lo_pos hS_mem.1
  have hSI_hi_pos : (0 : ℝ) < (SI.hi : ℝ) := lt_of_lt_of_le hSR_pos hS_mem.2
  have htot : totalDistSq8 q = 2 * SR := totalDistSq8_eq_two_sum28' q
  refine ⟨by rw [htot]; positivity, fun p => ?_⟩
  have hnd_eq : normDistPair8 q (pair28 p).1 (pair28 p).2 = dR p / SR := by
    unfold normDistPair8; rw [htot]; have hS0 : SR ≠ 0 := hSR_pos.ne'; dsimp only [dR]; field_simp [hS0]
  rw [hnd_eq]
  have hraw : (normDistIvls8 qBI p).Mem (dR p / SR) := by
    dsimp only [normDistIvls8, QIvl.Mem]; simp only [Rat.cast_div]
    constructor
    · rw [div_le_div_iff₀ hSI_hi_pos hSR_pos]
      exact le_trans (mul_le_mul_of_nonneg_right (hd_mem p).1 hSR_pos.le)
        (mul_le_mul_of_nonneg_left hS_mem.2 (hd_pos p).le)
    · rw [div_le_div_iff₀ hSR_pos hSI_lo_pos]
      exact le_trans (mul_le_mul_of_nonneg_left hS_mem.1 (hd_pos p).le)
        (mul_le_mul_of_nonneg_right (hd_mem p).2 hSR_pos.le)
  exact hraw.of_subIvl (list_all_finRange' hnd_sub p)

private lemma continuousAt_totalDistSq8_gauge17PosM (m0 : Fin 8 → ℝ) (u0 : Fin 17 → ℝ) (hm7 : m0 7 ≠ 0) :
    ContinuousAt (fun z : (Fin 8 → ℝ) × (Fin 17 → ℝ) => totalDistSq8 (gauge17PosM z.1 z.2)) (m0, u0) := by
  unfold totalDistSq8
  exact continuousAt_finset_sum' _ fun i _ => continuousAt_finset_sum' _ fun j _ =>
    continuousAt_distSq_gauge17PosM m0 u0 hm7 i j

private lemma continuousAt_normDistPair8_gauge17PosM (m0 : Fin 8 → ℝ) (u0 : Fin 17 → ℝ) (hm7 : m0 7 ≠ 0)
    (htot : 0 < totalDistSq8 (gauge17PosM m0 u0)) (i j : Fin 8) :
    ContinuousAt (fun z : (Fin 8 → ℝ) × (Fin 17 → ℝ) => normDistPair8 (gauge17PosM z.1 z.2) i j) (m0, u0) := by
  unfold normDistPair8
  exact (continuousAt_const.mul (continuousAt_distSq_gauge17PosM m0 u0 hm7 i j)).div
    (continuousAt_totalDistSq8_gauge17PosM m0 u0 hm7) htot.ne'

private lemma exists_cutShiftGen56 (nd : Fin 56 → Fin 28 → QIvl) {tQ : ℚ} (ht : 0 < tQ) :
    ∃ t' : ℝ, 0 < t' ∧ t' < (tQ : ℝ) ∧
      (∀ (r : Fin 56) (p : Fin 28), (nd r p).hi < tQ → ((nd r p).hi : ℝ) < t') ∧
      (∀ (r : Fin 56) (p : Fin 28), tQ ≤ (nd r p).lo → t' < ((nd r p).lo : ℝ)) := by
  have htR : (0 : ℝ) < (tQ : ℝ) := by exact_mod_cast ht
  let f : Fin 56 × Fin 28 → ℝ := fun rp => if (nd rp.1 rp.2).hi < tQ then ((nd rp.1 rp.2).hi : ℝ) else 0
  rcases Finite.exists_max f with ⟨rp0, hrp0⟩
  have hfrp0_lt : f rp0 < (tQ : ℝ) := by
    dsimp only [f]; split_ifs with h
    · exact_mod_cast h
    · exact htR
  let M : ℝ := max (0 : ℝ) (f rp0)
  have hM_lt : M < (tQ : ℝ) := max_lt htR hfrp0_lt
  have hM_nonneg : (0 : ℝ) ≤ M := le_max_left _ _
  refine ⟨(M + (tQ : ℝ)) / 2, by linarith, by linarith, ?_, ?_⟩
  · intro r p hlt
    have h1 : f (r, p) ≤ f rp0 := hrp0 (r, p)
    have hf_eq : f (r, p) = ((nd r p).hi : ℝ) := by dsimp only [f]; simp only [hlt, ↓reduceIte]
    have hle1 : ((nd r p).hi : ℝ) ≤ f rp0 := hf_eq ▸ h1
    have hle2 : ((nd r p).hi : ℝ) ≤ M := le_trans hle1 (le_max_right _ _)
    linarith
  · intro r p hge
    have hgeR : (tQ : ℝ) ≤ ((nd r p).lo : ℝ) := by exact_mod_cast hge
    linarith

private lemma exists_cutShift56 (i j : Fin 56) :
    ∃ t' : ℝ, 0 < cut56 i j →
      0 < t' ∧ t' < (cut56 i j : ℝ) ∧
      (∀ (r : Fin 56) (p : Fin 28), ((cert56 r).ndB p).hi < cut56 i j →
        (((cert56 r).ndB p).hi : ℝ) < t') ∧
      (∀ (r : Fin 56) (p : Fin 28), cut56 i j ≤ ((cert56 r).ndB p).lo →
        t' < (((cert56 r).ndB p).lo : ℝ)) := by
  by_cases ht : 0 < cut56 i j
  · rcases exists_cutShiftGen56 (fun r => (cert56 r).ndB) ht with ⟨t', h⟩
    exact ⟨t', fun _ => h⟩
  · exact ⟨0, fun h => absurd h ht⟩

private noncomputable def cutShift56 (i j : Fin 56) : ℝ :=
  Classical.choose (exists_cutShift56 i j)

private lemma cutShift56_props {i j : Fin 56} (ht : 0 < cut56 i j) :
    0 < cutShift56 i j ∧ cutShift56 i j < (cut56 i j : ℝ) ∧
    (∀ (r : Fin 56) (p : Fin 28), ((cert56 r).ndB p).hi < cut56 i j →
      (((cert56 r).ndB p).hi : ℝ) < cutShift56 i j) ∧
    (∀ (r : Fin 56) (p : Fin 28), cut56 i j ≤ ((cert56 r).ndB p).lo →
      cutShift56 i j < (((cert56 r).ndB p).lo : ℝ)) :=
  Classical.choose_spec (exists_cutShift56 i j) ht

private lemma card_lt_bounds_of_strict56 {q : Fin 8 → Fin 3 → ℝ} {ndB : Fin 28 → QIvl}
    {t : ℚ} {t' : ℝ} (ht' : 0 < t')
    (hlo_lt : ∀ p : Fin 28, (ndB p).hi < t → normDistPair8 q (pair28 p).1 (pair28 p).2 < t')
    (hhi_gt : ∀ p : Fin 28, t ≤ (ndB p).lo → t' < normDistPair8 q (pair28 p).1 (pair28 p).2) :
    8 + 2 * countMinLt8 ndB t ≤
      ((Finset.univ : Finset (Fin 8 × Fin 8)).filter fun ij => normDistPair8 q ij.1 ij.2 < t').card ∧
    ((Finset.univ : Finset (Fin 8 × Fin 8)).filter fun ij => normDistPair8 q ij.1 ij.2 < t').card ≤
      8 + 2 * countMaxLt8 ndB t := by
  classical
  let P : Fin 8 × Fin 8 → Prop := fun ij => normDistPair8 q ij.1 ij.2 < t'
  have hpart : (Finset.univ.filter P).card =
      ((Finset.univ.filter fun ij : Fin 8 × Fin 8 => pair28Idx ij.1 ij.2 = none).filter P).card +
      ∑ p : Fin 28, ((Finset.univ.filter fun ij : Fin 8 × Fin 8 => pair28Idx ij.1 ij.2 = some p).filter P).card := by
    have h1 : (Finset.univ.filter P).card =
        ∑ o : Option (Fin 28), ((Finset.univ.filter P).filter fun ij => pair28Idx ij.1 ij.2 = o).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext ij; simp
      · intro o1 _ o2 _ hne; exact Finset.disjoint_left.mpr fun ij h1 h2 =>
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [h1, Fintype.sum_option]
    have hnone_eq : ((Finset.univ.filter P).filter fun ij => pair28Idx ij.1 ij.2 = none) =
        ((Finset.univ.filter fun ij : Fin 8 × Fin 8 => pair28Idx ij.1 ij.2 = none).filter P) := by
      ext ij; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_comm]
    have hsome_eq : ∀ p : Fin 28, ((Finset.univ.filter P).filter fun ij => pair28Idx ij.1 ij.2 = some p) =
        ((Finset.univ.filter fun ij : Fin 8 × Fin 8 => pair28Idx ij.1 ij.2 = some p).filter P) := by
      intro p; ext ij; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_comm]
    rw [hnone_eq]; simp_rw [hsome_eq]
  have hnone : ((Finset.univ.filter fun ij : Fin 8 × Fin 8 => pair28Idx ij.1 ij.2 = none).filter P).card = 8 := by
    rw [Finset.filter_true_of_mem, pair28Idx_card_none']
    intro ij hij
    have heq := (pair28Idx_none_iff ij.1 ij.2).mp (Finset.mem_filter.mp hij).2
    dsimp only [P]; unfold normDistPair8; rw [heq, distSq_self]; simpa using ht'
  have hsome_val : ∀ (p : Fin 28) (ij : Fin 8 × Fin 8), pair28Idx ij.1 ij.2 = some p →
      normDistPair8 q ij.1 ij.2 = normDistPair8 q (pair28 p).1 (pair28 p).2 := by
    intro p ij hcls; unfold normDistPair8; rw [pair28Idx_some_distSq q ij.1 ij.2 p hcls]
  constructor
  · rw [hpart, hnone]
    have hle : 2 * countMinLt8 ndB t ≤
        ∑ p : Fin 28, ((Finset.univ.filter fun ij : Fin 8 × Fin 8 => pair28Idx ij.1 ij.2 = some p).filter P).card := by
      unfold countMinLt8; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun p _ => ?_
      split_ifs with hlt
      · rw [Finset.filter_true_of_mem, pair28Idx_card_some']
        · norm_num
        · intro ij hij; dsimp only [P]; rw [hsome_val p ij (Finset.mem_filter.mp hij).2]; exact hlo_lt p hlt
      · simp
    omega
  · rw [hpart, hnone]
    have hge : ∑ p : Fin 28, ((Finset.univ.filter fun ij : Fin 8 × Fin 8 => pair28Idx ij.1 ij.2 = some p).filter P).card ≤
        2 * countMaxLt8 ndB t := by
      unfold countMaxLt8; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun p _ => ?_
      split_ifs with hlt
      · calc ((Finset.univ.filter fun ij : Fin 8 × Fin 8 => pair28Idx ij.1 ij.2 = some p).filter P).card
            ≤ (Finset.univ.filter fun ij : Fin 8 × Fin 8 => pair28Idx ij.1 ij.2 = some p).card :=
              Finset.card_filter_le _ _
          _ = 2 * 1 := by rw [pair28Idx_card_some' p]
      · have hge_t : t ≤ (ndB p).lo := le_of_not_gt hlt
        rw [Finset.filter_false_of_mem]
        · simp
        · intro ij hij; dsimp only [P]; rw [hsome_val p ij (Finset.mem_filter.mp hij).2]
          exact not_lt.mpr (hhi_gt p hge_t).le
    omega

private lemma open_asym_chiral_of_cert (C : Gauge17Cert) (hval : C.valid = true)
    (hdisj : checkAllRhoDisjoint8 C = true) (u0 : Fin 17 → ℝ)
    (hbox : u0 ∈ closedBox (fun j => (C.x0 j : ℝ)) (C.δ : ℝ)) :
    ∃ ρ : ℝ, 0 < ρ ∧
      ∀ m : Fin 8 → ℝ, ∀ u : Fin 17 → ℝ, dist m (fun _ => 1) < ρ → dist u u0 < ρ →
        IsAsymmetric8 (gauge17PosM m u) ∧ IsChiral8 (gauge17PosM m u) := by
  let m1 : Fin 8 → ℝ := fun _ => 1
  have hm1_7 : m1 7 ≠ 0 := by simp [m1]
  have hpos_eq : gauge17PosM m1 u0 = gauge17Pos u0 := by ext i d; exact gauge17PosM_one u0 i d
  have hbox_mem : ∀ r : Fin 17, (C.boxIvl r).Mem (u0 r) := fun r => by
    have hk := abs_le.mp (hbox r)
    simp only [Gauge17Cert.boxIvl, QIvl.Mem, Rat.cast_sub, Rat.cast_add]
    exact ⟨by linarith [hk.1], by linarith [hk.2]⟩
  have hq_mem : ∀ a d, (gauge17PosIvl C.boxIvl a d).Mem (gauge17Pos u0 a d) :=
    fun a d => gauge17PosIvl_sound hbox_mem a d
  have hrho_mem : ∀ i : Fin 8, (rho8Ivl (gauge17PosIvl C.boxIvl) i).Mem (rho8 (gauge17Pos u0) i) :=
    fun i => rho8Ivl_sound hq_mem i
  have htot0 : 0 < totalDistSq8 (gauge17PosM m1 u0) := by
    rw [hpos_eq]; exact (gauge17Cert_ndB_mem C hval hbox).1
  have htet0 : tetDet6 (gauge17PosM m1 u0 C.tetIdx.1) (gauge17PosM m1 u0 C.tetIdx.2.1)
                       (gauge17PosM m1 u0 C.tetIdx.2.2.1) (gauge17PosM m1 u0 C.tetIdx.2.2.2) ≠ 0 := by
    rw [hpos_eq]; exact (gauge17Cert_box_props C hval hbox).2.2.2.1
  have hrho_ne0 : ∀ i j : Fin 8, i ≠ j → rho8 (gauge17PosM m1 u0) i ≠ rho8 (gauge17PosM m1 u0) j := by
    intro i j hij; rw [hpos_eq]
    have hchk := list_all_finRange' (list_all_finRange' hdisj i) j
    rcases Bool.or_eq_true_iff.mp hchk with heq | hdisj_b
    · exact absurd (of_decide_eq_true heq) hij
    · exact QIvl.ne_of_disjoint (hrho_mem i) (hrho_mem j) hdisj_b
  have hev_tot : ∀ᶠ z in nhds (m1, u0), 0 < totalDistSq8 (gauge17PosM z.1 z.2) :=
    (continuousAt_totalDistSq8_gauge17PosM m1 u0 hm1_7).eventually (lt_mem_nhds htot0)
  have hev_tet : ∀ᶠ z in nhds (m1, u0),
      tetDet6 (gauge17PosM z.1 z.2 C.tetIdx.1) (gauge17PosM z.1 z.2 C.tetIdx.2.1)
              (gauge17PosM z.1 z.2 C.tetIdx.2.2.1) (gauge17PosM z.1 z.2 C.tetIdx.2.2.2) ≠ 0 :=
    (continuousAt_tetDet6_gauge17PosM m1 u0 hm1_7 C.tetIdx.1 C.tetIdx.2.1 C.tetIdx.2.2.1 C.tetIdx.2.2.2).eventually
      (isOpen_ne.mem_nhds htet0)
  have hev_rho : ∀ᶠ z in nhds (m1, u0), ∀ i j : Fin 8, i ≠ j →
      rho8 (gauge17PosM z.1 z.2) i ≠ rho8 (gauge17PosM z.1 z.2) j := by
    rw [Filter.eventually_all]; intro i; rw [Filter.eventually_all]; intro j
    by_cases hij : i ≠ j
    · have hdiff : rho8 (gauge17PosM m1 u0) i - rho8 (gauge17PosM m1 u0) j ≠ 0 :=
        sub_ne_zero.mpr (hrho_ne0 i j hij)
      have hc := (continuousAt_rho8_gauge17PosM m1 u0 hm1_7 i).sub
        (continuousAt_rho8_gauge17PosM m1 u0 hm1_7 j)
      exact (hc.eventually (isOpen_ne.mem_nhds hdiff)).mono fun _ hz _ => sub_ne_zero.mp hz
    · exact Filter.Eventually.of_forall fun _ h => absurd h hij
  have hev_all := hev_tot.and (hev_tet.and hev_rho)
  rw [Metric.eventually_nhds_iff] at hev_all
  rcases hev_all with ⟨r, hr_pos, hr⟩
  refine ⟨r, hr_pos, fun m u hm hu => ?_⟩
  have hdist : dist (m, u) (m1, u0) < r := by rw [Prod.dist_eq, max_lt_iff]; exact ⟨hm, hu⟩
  have h := hr hdist
  exact asymmetric_and_chiral_of_distinct_rho h.1 h.2.1 h.2.2

private lemma open_c2_chiral_of_cert (C : Gauge17Cert) (pairOf : Fin 8 → Fin 8) (reps : Fin 4 → Fin 8)
    (hval : C.valid = true) (hchk : checkC2Chiral8 C pairOf reps = true) (u0 : Fin 17 → ℝ)
    (hbox : u0 ∈ closedBox (fun j => (C.x0 j : ℝ)) (C.δ : ℝ)) :
    ∃ ρ : ℝ, 0 < ρ ∧
      ∀ m : Fin 8 → ℝ, ∀ u : Fin 17 → ℝ, dist m (fun _ => 1) < ρ → dist u u0 < ρ →
        IsChiral8 (gauge17PosM m u) := by
  let m1 : Fin 8 → ℝ := fun _ => 1
  have hm1_7 : m1 7 ≠ 0 := by simp [m1]
  have hpos_eq : gauge17PosM m1 u0 = gauge17Pos u0 := by ext i d; exact gauge17PosM_one u0 i d
  unfold checkC2Chiral8 at hchk
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨hinv_b, hcov_b⟩, hdisjR_b⟩, hrho_b⟩, hmasks_b⟩
  have hpair_inv : ∀ i : Fin 8, pairOf (pairOf i) = i ∧ pairOf i ≠ i := by
    intro i; have h := list_all_finRange' hinv_b i
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h
  have hcov : ∀ i : Fin 8, ∃ r : Fin 4, i = reps r ∨ i = pairOf (reps r) := by
    intro i; rcases List.any_eq_true.mp (list_all_finRange' hcov_b i) with ⟨r, _, hr_b⟩
    refine ⟨r, ?_⟩
    rcases Bool.or_eq_true_iff.mp hr_b with h1 | h2
    · exact Or.inl (of_decide_eq_true h1)
    · exact Or.inr (of_decide_eq_true h2)
  have hrep_disj : ∀ r s : Fin 4, r ≠ s → reps r ≠ reps s ∧ reps r ≠ pairOf (reps s) := by
    intro r s hrs
    have h := list_all_finRange' (list_all_finRange' hdisjR_b r) s
    rcases Bool.or_eq_true_iff.mp h with heq | hne
    · exact absurd (of_decide_eq_true heq) hrs
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hne; exact hne
  have hbox_mem : ∀ r : Fin 17, (C.boxIvl r).Mem (u0 r) := fun r => by
    have hk := abs_le.mp (hbox r)
    simp only [Gauge17Cert.boxIvl, QIvl.Mem, Rat.cast_sub, Rat.cast_add]
    exact ⟨by linarith [hk.1], by linarith [hk.2]⟩
  let qBI := gauge17PosIvl C.boxIvl
  have hq_mem : ∀ a d, (qBI a d).Mem (gauge17Pos u0 a d) := fun a d => gauge17PosIvl_sound hbox_mem a d
  have hrho_mem : ∀ i : Fin 8, (rho8Ivl qBI i).Mem (rho8 (gauge17Pos u0) i) := fun i => rho8Ivl_sound hq_mem i
  have htot0 : 0 < totalDistSq8 (gauge17PosM m1 u0) := by rw [hpos_eq]; exact (gauge17Cert_ndB_mem C hval hbox).1
  have hev_tot : ∀ᶠ z in nhds (m1, u0), 0 < totalDistSq8 (gauge17PosM z.1 z.2) :=
    (continuousAt_totalDistSq8_gauge17PosM m1 u0 hm1_7).eventually (lt_mem_nhds htot0)
  have hev_rho : ∀ᶠ z in nhds (m1, u0), ∀ i j : Fin 8, j ≠ i → j ≠ pairOf i →
      rho8 (gauge17PosM z.1 z.2) i ≠ rho8 (gauge17PosM z.1 z.2) j := by
    rw [Filter.eventually_all]; intro i; rw [Filter.eventually_all]; intro j
    by_cases hcond : j ≠ i ∧ j ≠ pairOf i
    · have h := list_all_finRange' (list_all_finRange' hrho_b i) j
      have hdisj : (rho8Ivl qBI i).disjoint (rho8Ivl qBI j) = true := by
        rcases Bool.or_eq_true_iff.mp h with h12 | hd
        · rcases Bool.or_eq_true_iff.mp h12 with h1 | h2
          · exact absurd (of_decide_eq_true h1) hcond.1
          · exact absurd (of_decide_eq_true h2) hcond.2
        · exact hd
      have hne0 : rho8 (gauge17PosM m1 u0) i - rho8 (gauge17PosM m1 u0) j ≠ 0 := by
        rw [hpos_eq]; exact sub_ne_zero.mpr (QIvl.ne_of_disjoint (hrho_mem i) (hrho_mem j) hdisj)
      have hc := (continuousAt_rho8_gauge17PosM m1 u0 hm1_7 i).sub
        (continuousAt_rho8_gauge17PosM m1 u0 hm1_7 j)
      exact (hc.eventually (isOpen_ne.mem_nhds hne0)).mono fun _ hz _ _ => sub_ne_zero.mp hz
    · exact Filter.Eventually.of_forall fun _ h1 h2 => absurd ⟨h1, h2⟩ hcond
  let a := C.tetIdx.1; let b := C.tetIdx.2.1; let c0 := C.tetIdx.2.2.1; let d0 := C.tetIdx.2.2.2
  have hev_masks : ∀ᶠ z in nhds (m1, u0), ∀ mask : Fin 16,
      let f := candPermC2 pairOf reps mask
      (∃ i j : Fin 8, distSq (gauge17PosM z.1 z.2 i) (gauge17PosM z.1 z.2 j) ≠
                      distSq (gauge17PosM z.1 z.2 (f i)) (gauge17PosM z.1 z.2 (f j))) ∨
      0 < tetDet6 (gauge17PosM z.1 z.2 a) (gauge17PosM z.1 z.2 b) (gauge17PosM z.1 z.2 c0) (gauge17PosM z.1 z.2 d0) *
          tetDet6 (gauge17PosM z.1 z.2 (f a)) (gauge17PosM z.1 z.2 (f b)) (gauge17PosM z.1 z.2 (f c0)) (gauge17PosM z.1 z.2 (f d0)) := by
    rw [Filter.eventually_all]; intro mask
    let f := candPermC2 pairOf reps mask
    have hmask_ok := list_all_finRange' hmasks_b mask
    rcases Bool.or_eq_true_iff.mp hmask_ok with hdist_fail | hsame_sign
    · rcases List.any_eq_true.mp hdist_fail with ⟨i, _, hi⟩
      rcases List.any_eq_true.mp hi with ⟨j, _, hij⟩
      have hne0 : distSq (gauge17PosM m1 u0 i) (gauge17PosM m1 u0 j) -
          distSq (gauge17PosM m1 u0 (f i)) (gauge17PosM m1 u0 (f j)) ≠ 0 := by
        rw [hpos_eq]
        exact sub_ne_zero.mpr (QIvl.ne_of_disjoint (distSqIvl_sound hq_mem i j) (distSqIvl_sound hq_mem (f i) (f j)) hij)
      have hc := (continuousAt_distSq_gauge17PosM m1 u0 hm1_7 i j).sub
        (continuousAt_distSq_gauge17PosM m1 u0 hm1_7 (f i) (f j))
      exact (hc.eventually (isOpen_ne.mem_nhds hne0)).mono fun _ hz => Or.inl ⟨i, j, sub_ne_zero.mp hz⟩
    · have hm0 := tetDet6Ivl_sound (hq_mem a) (hq_mem b) (hq_mem c0) (hq_mem d0)
      have hmF := tetDet6Ivl_sound (hq_mem (f a)) (hq_mem (f b)) (hq_mem (f c0)) (hq_mem (f d0))
      have hpos0 : 0 < tetDet6 (gauge17PosM m1 u0 a) (gauge17PosM m1 u0 b)
                               (gauge17PosM m1 u0 c0) (gauge17PosM m1 u0 d0) *
                       tetDet6 (gauge17PosM m1 u0 (f a)) (gauge17PosM m1 u0 (f b))
                               (gauge17PosM m1 u0 (f c0)) (gauge17PosM m1 u0 (f d0)) := by
        rw [hpos_eq]
        rcases Bool.or_eq_true_iff.mp hsame_sign with hpos | hneg
        · rcases Bool.and_eq_true_iff.mp hpos with ⟨h1, h2⟩
          have h1R : (0 : ℝ) < ((tetDet6Ivl (qBI a) (qBI b) (qBI c0) (qBI d0)).lo : ℝ) := by exact_mod_cast of_decide_eq_true h1
          have h2R : (0 : ℝ) < ((tetDet6Ivl (qBI (f a)) (qBI (f b)) (qBI (f c0)) (qBI (f d0))).lo : ℝ) := by exact_mod_cast of_decide_eq_true h2
          exact mul_pos (lt_of_lt_of_le h1R hm0.1) (lt_of_lt_of_le h2R hmF.1)
        · rcases Bool.and_eq_true_iff.mp hneg with ⟨h1, h2⟩
          have h1R : ((tetDet6Ivl (qBI a) (qBI b) (qBI c0) (qBI d0)).hi : ℝ) < 0 := by exact_mod_cast of_decide_eq_true h1
          have h2R : ((tetDet6Ivl (qBI (f a)) (qBI (f b)) (qBI (f c0)) (qBI (f d0))).hi : ℝ) < 0 := by exact_mod_cast of_decide_eq_true h2
          exact mul_pos_of_neg_of_neg (lt_of_le_of_lt hm0.2 h1R) (lt_of_le_of_lt hmF.2 h2R)
      have hc := (continuousAt_tetDet6_gauge17PosM m1 u0 hm1_7 a b c0 d0).mul
        (continuousAt_tetDet6_gauge17PosM m1 u0 hm1_7 (f a) (f b) (f c0) (f d0))
      exact (hc.eventually (lt_mem_nhds hpos0)).mono fun _ hz => Or.inr hz
  have hev_all := hev_tot.and (hev_rho.and hev_masks)
  rw [Metric.eventually_nhds_iff] at hev_all
  rcases hev_all with ⟨r, hr_pos, hr⟩
  refine ⟨r, hr_pos, fun m u hm hu => ?_⟩
  have hdist : dist (m, u) (m1, u0) < r := by rw [Prod.dist_eq, max_lt_iff]; exact ⟨hm, hu⟩
  have h := hr hdist
  exact c2_chiral_of_open_conds pairOf reps hpair_inv hcov hrep_disj h.1 h.2.1 h.2.2

/-- Shared analytic perturbation core: produces `η > 0` and 56 continued branches `uBranch`
preserving ALL 24 weighted equations, strict 3D non-coplanarity, 17D nondegeneracy, all 1,540
pairwise cuts, all disjoint `ndB` edge-pair inequalities, total asymmetry & chirality of `P27`,
and strict chirality of `P35`! -/
private theorem fiftysix_branches_perturbed_core :
    ∃ (η : ℝ) (uBranch : Fin 56 → (Fin 8 → ℝ) → Fin 17 → ℝ),
      0 < η ∧ η ≤ 1 / 2 ∧
      (∀ k : Fin 56, ∀ m : Fin 8 → ℝ, (∀ i : Fin 8, |m i - 1| < η) →
        IsNewtonian8CC (gauge17PosM m (uBranch k m)) m (gauge17LamM m (uBranch k m)) ∧
        Strictly3D8 (gauge17PosM m (uBranch k m)) ∧
        (∀ v : Fin 17 → ℝ, (∀ r : Fin 17, ∑ j : Fin 17, gauge17JacM m (uBranch k m) r j * v j = 0) → v = 0) ∧
        0 < totalDistSq8 (gauge17PosM m (uBranch k m))) ∧
      (∀ k : Fin 56, ∀ p1 p2 : Fin 28,
        ((cert56 k).ndB p1).hi < ((cert56 k).ndB p2).lo →
        ∀ m m' : Fin 8 → ℝ, (∀ i : Fin 8, |m i - 1| < η) → (∀ i : Fin 8, |m' i - 1| < η) →
          normDistPair8 (gauge17PosM m (uBranch k m)) (pair28 p1).1 (pair28 p1).2 <
          normDistPair8 (gauge17PosM m' (uBranch k m')) (pair28 p2).1 (pair28 p2).2) ∧
      (∀ k l : Fin 56, k ≠ l →
        ∀ m m' : Fin 8 → ℝ, (∀ i : Fin 8, |m i - 1| < η) → (∀ i : Fin 8, |m' i - 1| < η) →
          ¬ AreSimilar8 (gauge17PosM m (uBranch k m)) (gauge17PosM m' (uBranch l m'))) ∧
      (∀ m : Fin 8 → ℝ, (∀ i : Fin 8, |m i - 1| < η) →
        IsAsymmetric8 (gauge17PosM m (uBranch 26 m)) ∧ IsChiral8 (gauge17PosM m (uBranch 26 m))) ∧
      (∀ m : Fin 8 → ℝ, (∀ i : Fin 8, |m i - 1| < η) →
        IsChiral8 (gauge17PosM m (uBranch 34 m))) := by
  classical
  have hcont56 : ∀ k : Fin 56, ∃ ustar : Fin 17 → ℝ,
      ustar ∈ closedBox (fun j => ((cert56 k).x0 j : ℝ)) ((cert56 k).δ : ℝ) ∧
      ∀ ε > 0, ∃ η > 0, η ≤ 1 / 2 ∧
        ∀ m : Fin 8 → ℝ, (∀ i : Fin 8, |m i - 1| < η) →
          ∃ u : Fin 17 → ℝ,
            dist u ustar ≤ ε ∧
            IsNewtonian8CC (gauge17PosM m u) m (gauge17LamM m u) ∧
            Strictly3D8 (gauge17PosM m u) ∧
            (∀ v : Fin 17 → ℝ, (∀ r : Fin 17, ∑ j : Fin 17, gauge17JacM m u r j * v j = 0) → v = 0) :=
    fun k => continue_cert_near_equal_mass (cert56 k) (cert56_valid k)
  choose ustar hustar_box hcont_k using hcont56
  let m1 : Fin 8 → ℝ := fun _ => 1
  have hm1_7 : m1 7 ≠ 0 := by simp [m1]
  have hpos_eq : ∀ k : Fin 56, gauge17PosM m1 (ustar k) = gauge17Pos (ustar k) := fun k => by
    ext i d; exact gauge17PosM_one (ustar k) i d
  have hnd_ustar : ∀ k : Fin 56, 0 < totalDistSq8 (gauge17Pos (ustar k)) ∧
      ∀ p : Fin 28, ((cert56 k).ndB p).Mem (normDistPair8 (gauge17Pos (ustar k)) (pair28 p).1 (pair28 p).2) :=
    fun k => gauge17Cert_ndB_mem (cert56 k) (cert56_valid k) (hustar_box k)
  have hsep1540 : ∀ i j : Fin 56, i.val < j.val →
      pairSeparated8 (cert56 i).ndB (cert56 j).ndB (cut56 i j) = true := by
    intro i j hlt
    have h1 := List.all_eq_true.mp allCuts56Valid_eq_true i (List.mem_finRange i)
    have h2 := List.all_eq_true.mp h1 j (List.mem_finRange j)
    rcases Bool.or_eq_true_iff.mp h2 with hge | hsep
    · exfalso; have := of_decide_eq_true hge; omega
    · exact hsep
  -- 1. Open radius `ρ k > 0` for each `k : Fin 56` preserving `totalDistSq8 > 0`, disjoint `ndB`, and all 1,540 cuts
  have hrho : ∀ k : Fin 56, ∃ ρ : ℝ, 0 < ρ ∧
      ∀ m : Fin 8 → ℝ, ∀ u : Fin 17 → ℝ, dist m m1 < ρ → dist u (ustar k) < ρ →
        0 < totalDistSq8 (gauge17PosM m u) ∧
        (∀ p1 p2 : Fin 28, ((cert56 k).ndB p1).hi < ((cert56 k).ndB p2).lo →
          let mid : ℝ := ((((cert56 k).ndB p1).hi : ℝ) + (((cert56 k).ndB p2).lo : ℝ)) / 2
          normDistPair8 (gauge17PosM m u) (pair28 p1).1 (pair28 p1).2 < mid ∧
          mid < normDistPair8 (gauge17PosM m u) (pair28 p2).1 (pair28 p2).2) ∧
        (∀ i j : Fin 56, i.val < j.val → ∀ p : Fin 28,
          (((cert56 k).ndB p).hi < cut56 i j →
            normDistPair8 (gauge17PosM m u) (pair28 p).1 (pair28 p).2 < cutShift56 i j) ∧
          (cut56 i j ≤ ((cert56 k).ndB p).lo →
            cutShift56 i j < normDistPair8 (gauge17PosM m u) (pair28 p).1 (pair28 p).2)) := by
    intro k
    let C := cert56 k
    have htot0 : 0 < totalDistSq8 (gauge17PosM m1 (ustar k)) := by rw [hpos_eq k]; exact (hnd_ustar k).1
    have hev1 : ∀ᶠ z in nhds (m1, ustar k), 0 < totalDistSq8 (gauge17PosM z.1 z.2) :=
      (continuousAt_totalDistSq8_gauge17PosM m1 (ustar k) hm1_7).eventually (lt_mem_nhds htot0)
    have hev2 : ∀ᶠ z in nhds (m1, ustar k), ∀ p1 p2 : Fin 28,
        (C.ndB p1).hi < (C.ndB p2).lo →
        let mid : ℝ := (((C.ndB p1).hi : ℝ) + ((C.ndB p2).lo : ℝ)) / 2
        normDistPair8 (gauge17PosM z.1 z.2) (pair28 p1).1 (pair28 p1).2 < mid ∧
        mid < normDistPair8 (gauge17PosM z.1 z.2) (pair28 p2).1 (pair28 p2).2 := by
      rw [Filter.eventually_all]; intro p1; rw [Filter.eventually_all]; intro p2
      by_cases hlt : (C.ndB p1).hi < (C.ndB p2).lo
      · let mid : ℝ := (((C.ndB p1).hi : ℝ) + ((C.ndB p2).lo : ℝ)) / 2
        have hltR : ((C.ndB p1).hi : ℝ) < ((C.ndB p2).lo : ℝ) := by exact_mod_cast hlt
        have hm1 : normDistPair8 (gauge17PosM m1 (ustar k)) (pair28 p1).1 (pair28 p1).2 < mid := by
          rw [hpos_eq k]; dsimp only [mid]; linarith [((hnd_ustar k).2 p1).2]
        have hm2 : mid < normDistPair8 (gauge17PosM m1 (ustar k)) (pair28 p2).1 (pair28 p2).2 := by
          rw [hpos_eq k]; dsimp only [mid]; linarith [((hnd_ustar k).2 p2).1]
        have ha := (continuousAt_normDistPair8_gauge17PosM m1 (ustar k) hm1_7 htot0 (pair28 p1).1 (pair28 p1).2).eventually (gt_mem_nhds hm1)
        have hb := (continuousAt_normDistPair8_gauge17PosM m1 (ustar k) hm1_7 htot0 (pair28 p2).1 (pair28 p2).2).eventually (lt_mem_nhds hm2)
        exact (ha.and hb).mono fun z hz _ => hz
      · exact Filter.Eventually.of_forall fun _ h => absurd h hlt
    have hev4 : ∀ᶠ z in nhds (m1, ustar k), ∀ i j : Fin 56, i.val < j.val → ∀ p : Fin 28,
        ((C.ndB p).hi < cut56 i j → normDistPair8 (gauge17PosM z.1 z.2) (pair28 p).1 (pair28 p).2 < cutShift56 i j) ∧
        (cut56 i j ≤ (C.ndB p).lo → cutShift56 i j < normDistPair8 (gauge17PosM z.1 z.2) (pair28 p).1 (pair28 p).2) := by
      rw [Filter.eventually_all]; intro i; rw [Filter.eventually_all]; intro j
      by_cases hij : i.val < j.val
      · have hsep_ij := hsep1540 i j hij
        unfold pairSeparated8 at hsep_ij
        have ht_pos : 0 < cut56 i j := of_decide_eq_true (Bool.and_eq_true_iff.mp hsep_ij).1
        have ⟨_, _, hcs_hi, hcs_lo⟩ := cutShift56_props ht_pos
        have hall : ∀ᶠ z in nhds (m1, ustar k), ∀ p : Fin 28,
            ((C.ndB p).hi < cut56 i j → normDistPair8 (gauge17PosM z.1 z.2) (pair28 p).1 (pair28 p).2 < cutShift56 i j) ∧
            (cut56 i j ≤ (C.ndB p).lo → cutShift56 i j < normDistPair8 (gauge17PosM z.1 z.2) (pair28 p).1 (pair28 p).2) := by
          rw [Filter.eventually_all]; intro p
          have hcont := continuousAt_normDistPair8_gauge17PosM m1 (ustar k) hm1_7 htot0 (pair28 p).1 (pair28 p).2
          have h1 : ∀ᶠ z in nhds (m1, ustar k), (C.ndB p).hi < cut56 i j →
              normDistPair8 (gauge17PosM z.1 z.2) (pair28 p).1 (pair28 p).2 < cutShift56 i j := by
            by_cases hlt : (C.ndB p).hi < cut56 i j
            · have h0 : normDistPair8 (gauge17PosM m1 (ustar k)) (pair28 p).1 (pair28 p).2 < cutShift56 i j := by
                rw [hpos_eq k]; exact lt_of_le_of_lt ((hnd_ustar k).2 p).2 (hcs_hi k p hlt)
              exact (hcont.eventually (gt_mem_nhds h0)).mono fun _ hz _ => hz
            · exact Filter.Eventually.of_forall fun _ h => absurd h hlt
          have h2 : ∀ᶠ z in nhds (m1, ustar k), cut56 i j ≤ (C.ndB p).lo →
              cutShift56 i j < normDistPair8 (gauge17PosM z.1 z.2) (pair28 p).1 (pair28 p).2 := by
            by_cases hge : cut56 i j ≤ (C.ndB p).lo
            · have h0 : cutShift56 i j < normDistPair8 (gauge17PosM m1 (ustar k)) (pair28 p).1 (pair28 p).2 := by
                rw [hpos_eq k]; exact lt_of_lt_of_le (hcs_lo k p hge) ((hnd_ustar k).2 p).1
              exact (hcont.eventually (lt_mem_nhds h0)).mono fun _ hz _ => hz
            · exact Filter.Eventually.of_forall fun _ h => absurd h hge
          exact h1.and h2
        exact hall.mono fun _ hz _ => hz
      · exact Filter.Eventually.of_forall fun _ h => absurd h hij
    have hev_all := hev1.and (hev2.and hev4)
    rw [Metric.eventually_nhds_iff] at hev_all
    rcases hev_all with ⟨ρ, hρ_pos, hρ⟩
    refine ⟨ρ, hρ_pos, fun m u hm hu => ?_⟩
    have hdist : dist (m, u) (m1, ustar k) < ρ := by rw [Prod.dist_eq, max_lt_iff]; exact ⟨hm, hu⟩
    have h := hρ hdist
    exact ⟨h.1, h.2.1, h.2.2⟩
  choose ρ hρ_pos hρ_spec using hrho
  -- 2. Open radius `ρ27 > 0` around `(m1, ustar 26)` preserving `IsAsymmetric8 ∧ IsChiral8`
  rcases open_asym_chiral_of_cert certP27 certP27_valid p27_rho_disjoint (ustar 26) (hustar_box 26) with
    ⟨ρ27, hρ27_pos, hρ27_spec⟩
  -- 3. Open radius `ρ35 > 0` around `(m1, ustar 34)` preserving `IsChiral8`
  rcases open_c2_chiral_of_cert certP35 p35PairOf p35Reps certP35_valid p35_c2_chiral_chk (ustar 34) (hustar_box 34) with
    ⟨ρ35, hρ35_pos, hρ35_spec⟩
  -- 4. Combine radii: `ρ' k = min (ρ k) (min ρ27 ρ35)`
  let ρ' : Fin 56 → ℝ := fun k => min (ρ k) (min ρ27 ρ35)
  have hρ'_pos : ∀ k : Fin 56, 0 < ρ' k := fun k => lt_min (hρ_pos k) (lt_min hρ27_pos hρ35_pos)
  have heta_k : ∀ k : Fin 56, ∃ ηk > 0, ηk ≤ 1 / 2 ∧
      ∀ m : Fin 8 → ℝ, (∀ i : Fin 8, |m i - 1| < ηk) →
        ∃ u : Fin 17 → ℝ,
          dist u (ustar k) ≤ ρ' k / 2 ∧
          IsNewtonian8CC (gauge17PosM m u) m (gauge17LamM m u) ∧
          Strictly3D8 (gauge17PosM m u) ∧
          (∀ v : Fin 17 → ℝ, (∀ r : Fin 17, ∑ j : Fin 17, gauge17JacM m u r j * v j = 0) → v = 0) :=
    fun k => hcont_k k (ρ' k / 2) (half_pos (hρ'_pos k))
  choose ηk hηk_pos hηk_half hηk_ex using heta_k
  let η : ℝ := (Finset.univ : Finset (Fin 56)).inf' Finset.univ_nonempty (fun k => min (ηk k) (ρ' k))
  have hη_pos : 0 < η := by
    rw [Finset.lt_inf'_iff]; intro k _; exact lt_min (hηk_pos k) (hρ'_pos k)
  have hη_le_ηk : ∀ k : Fin 56, η ≤ ηk k := fun k =>
    le_trans (Finset.inf'_le _ (Finset.mem_univ k)) (min_le_left _ _)
  have hη_le_ρ' : ∀ k : Fin 56, η ≤ ρ' k := fun k =>
    le_trans (Finset.inf'_le _ (Finset.mem_univ k)) (min_le_right _ _)
  have hη_half : η ≤ 1 / 2 := le_trans (hη_le_ηk 0) (hηk_half 0)
  have hbranch_ex : ∀ (k : Fin 56) (m : Fin 8 → ℝ),
      ∃ u : Fin 17 → ℝ,
        (∀ i : Fin 8, |m i - 1| < η) →
          dist u (ustar k) ≤ ρ' k / 2 ∧
          IsNewtonian8CC (gauge17PosM m u) m (gauge17LamM m u) ∧
          Strictly3D8 (gauge17PosM m u) ∧
          (∀ v : Fin 17 → ℝ, (∀ r : Fin 17, ∑ j : Fin 17, gauge17JacM m u r j * v j = 0) → v = 0) := by
    intro k m
    by_cases hm : ∀ i : Fin 8, |m i - 1| < η
    · rcases hηk_ex k m (fun i => lt_of_lt_of_le (hm i) (hη_le_ηk k)) with ⟨u, hu⟩
      exact ⟨u, fun _ => hu⟩
    · exact ⟨0, fun h => absurd h hm⟩
  choose uBranch huBranch using hbranch_ex
  have hdist_m' : ∀ k : Fin 56, ∀ m : Fin 8 → ℝ, (∀ i : Fin 8, |m i - 1| < η) → dist m m1 < ρ' k := by
    intro k m hm
    have h1 : dist m m1 < η := by rw [dist_pi_lt_iff hη_pos]; intro i; simpa [m1, Real.dist_eq] using hm i
    exact lt_of_lt_of_le h1 (hη_le_ρ' k)
  have hdist_u' : ∀ k : Fin 56, ∀ m : Fin 8 → ℝ, (∀ i : Fin 8, |m i - 1| < η) → dist (uBranch k m) (ustar k) < ρ' k := by
    intro k m hm; have hle := (huBranch k m hm).1; linarith [hρ'_pos k]
  have hdist_m : ∀ k : Fin 56, ∀ m : Fin 8 → ℝ, (∀ i : Fin 8, |m i - 1| < η) → dist m m1 < ρ k :=
    fun k m hm => lt_of_lt_of_le (hdist_m' k m hm) (min_le_left _ _)
  have hdist_u : ∀ k : Fin 56, ∀ m : Fin 8 → ℝ, (∀ i : Fin 8, |m i - 1| < η) → dist (uBranch k m) (ustar k) < ρ k :=
    fun k m hm => lt_of_lt_of_le (hdist_u' k m hm) (min_le_left _ _)
  refine ⟨η, uBranch, hη_pos, hη_half, ?_, ?_, ?_, ?_, ?_⟩
  · intro k m hm
    have hbr := huBranch k m hm
    have hsp := hρ_spec k m (uBranch k m) (hdist_m k m hm) (hdist_u k m hm)
    exact ⟨hbr.2.1, hbr.2.2.1, hbr.2.2.2, hsp.1⟩
  · intro k p1 p2 hlt m m' hm hm'
    have hsp1 := (hρ_spec k m (uBranch k m) (hdist_m k m hm) (hdist_u k m hm)).2.1 p1 p2 hlt
    have hsp2 := (hρ_spec k m' (uBranch k m') (hdist_m k m' hm') (hdist_u k m' hm')).2.1 p1 p2 hlt
    exact lt_trans hsp1.1 hsp2.2
  · have hsep_lt : ∀ (i j : Fin 56), i.val < j.val →
        ∀ m m' : Fin 8 → ℝ, (∀ a : Fin 8, |m a - 1| < η) → (∀ a : Fin 8, |m' a - 1| < η) →
          ¬ AreSimilar8 (gauge17PosM m (uBranch i m)) (gauge17PosM m' (uBranch j m')) := by
      intro i j hij m m' hm hm' hsim
      have hsep_ij := hsep1540 i j hij
      unfold pairSeparated8 at hsep_ij
      rcases Bool.and_eq_true_iff.mp hsep_ij with ⟨ht_b, hcmp_b⟩
      have ht_pos : 0 < cut56 i j := of_decide_eq_true ht_b
      have ⟨ht'_pos, _, _, _⟩ := cutShift56_props ht_pos
      have hsp_i := hρ_spec i m (uBranch i m) (hdist_m i m hm) (hdist_u i m hm)
      have hsp_j := hρ_spec j m' (uBranch j m') (hdist_m j m' hm') (hdist_u j m' hm')
      have hbi := card_lt_bounds_of_strict56 ht'_pos
        (fun p hp => (hsp_i.2.2 i j hij p).1 hp) (fun p hp => (hsp_i.2.2 i j hij p).2 hp)
      have hbj := card_lt_bounds_of_strict56 ht'_pos
        (fun p hp => (hsp_j.2.2 i j hij p).1 hp) (fun p hp => (hsp_j.2.2 i j hij p).2 hp)
      have heq := areSimilar8_card_lt_eq hsim hsp_j.1 (cutShift56 i j)
      change ((Finset.univ : Finset (Fin 8 × Fin 8)).filter fun ab =>
                normDistPair8 (gauge17PosM m (uBranch i m)) ab.1 ab.2 < cutShift56 i j).card =
             ((Finset.univ : Finset (Fin 8 × Fin 8)).filter fun ab =>
                normDistPair8 (gauge17PosM m' (uBranch j m')) ab.1 ab.2 < cutShift56 i j).card at heq
      rcases Bool.or_eq_true_iff.mp hcmp_b with h1 | h2
      · have hlt := of_decide_eq_true h1; omega
      · have hlt := of_decide_eq_true h2; omega
    intro k l hne m m' hm hm'
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact hsep_lt k l hlt m m' hm hm'
    · intro hsim; exact hsep_lt l k hgt m' m hm' hm (areSimilar8_symm hsim)
  · intro m hm
    exact hρ27_spec m (uBranch 26 m)
      (lt_of_lt_of_le (hdist_m' 26 m hm) (le_trans (min_le_right _ _) (min_le_left _ _)))
      (lt_of_lt_of_le (hdist_u' 26 m hm) (le_trans (min_le_right _ _) (min_le_left _ _)))
  · intro m hm
    exact hρ35_spec m (uBranch 34 m)
      (lt_of_lt_of_le (hdist_m' 34 m hm) (le_trans (min_le_right _ _) (min_le_right _ _)))
      (lt_of_lt_of_le (hdist_u' 34 m hm) (le_trans (min_le_right _ _) (min_le_right _ _)))

/-- **Perturbation Theorem 1 (56 Unlabeled `O(3)`-Classes & Persistent Chirality Near Equal Masses):**
There exists `η > 0` such that for EVERY mass vector `m : Fin 8 → ℝ` with `|m i - 1| < η`,
there exist at least **56** pairwise non-similar (`¬ AreSimilar8`), strictly 3D, 17D-nondegenerate
spatial 8-body central configurations solving all 24 weighted Cartesian Newtonian equations,
of which `P27(m)` (index `26`) remains totally asymmetric and strictly chiral and `P35(m)`
(index `34`) remains strictly chiral! -/
theorem perturbation_56_unlabeled_O3_and_chiral_near_equal_mass :
    ∃ η : ℝ, 0 < η ∧
      ∀ m : Fin 8 → ℝ, (∀ i : Fin 8, |m i - 1| < η) →
        ∃ u : Fin 56 → Fin 17 → ℝ,
          (∀ k : Fin 56, IsNewtonian8CC (gauge17PosM m (u k)) m (gauge17LamM m (u k))) ∧
          (∀ k : Fin 56, Strictly3D8 (gauge17PosM m (u k))) ∧
          (∀ k : Fin 56, ∀ v : Fin 17 → ℝ,
            (∀ r : Fin 17, ∑ j : Fin 17, gauge17JacM m (u k) r j * v j = 0) → v = 0) ∧
          (∀ k l : Fin 56, k ≠ l → ¬ AreSimilar8 (gauge17PosM m (u k)) (gauge17PosM m (u l))) ∧
          (IsAsymmetric8 (gauge17PosM m (u 26)) ∧ IsChiral8 (gauge17PosM m (u 26))) ∧
          IsChiral8 (gauge17PosM m (u 34)) := by
  rcases fiftysix_branches_perturbed_core with ⟨η, uBranch, hη_pos, _, hbase, _, hsep, h27, h35⟩
  refine ⟨η, hη_pos, fun m hm => ⟨fun k => uBranch k m, ?_, ?_, ?_, ?_, h27 m hm, h35 m hm⟩⟩
  · exact fun k => (hbase k m hm).1
  · exact fun k => (hbase k m hm).2.1
  · exact fun k => (hbase k m hm).2.2.1
  · exact fun k l hne => hsep k l hne m m hm hm

/-- **Perturbation Theorem 2 (58 Unlabeled Oriented `SO(3)`-Classes Near Equal Masses):**
Because `P27(m)` and `P35(m)` remain strictly chiral throughout an open neighborhood of equal
masses, their mirror enantiomorphs `reflect3 ∘ P27(m)` and `reflect3 ∘ P35(m)` provide two
additional unlabeled oriented similarity classes, yielding at least **58** strictly 3D spatial
8-body central configurations pairwise non-directly-similar (`¬ AreDirectlySimilar8`, modulo
scaling, `SO(3)`, translations, and `S_8`) — breaking the 1:1 unlabeled `O(3)` vs `SO(3)` ratio! -/
theorem perturbation_58_unlabeled_SO3_near_equal_mass :
    ∃ η : ℝ, 0 < η ∧
      ∀ m : Fin 8 → ℝ, (∀ i : Fin 8, |m i - 1| < η) →
        ∃ (q : Fin 58 → Fin 8 → Fin 3 → ℝ) (lam : Fin 58 → ℝ),
          (∀ a : Fin 58, IsNewtonian8CC (q a) m (lam a)) ∧
          (∀ a : Fin 58, Strictly3D8 (q a)) ∧
          (∀ a b : Fin 58, a ≠ b → ¬ AreDirectlySimilar8 (q a) (q b)) := by
  rcases fiftysix_branches_perturbed_core with ⟨η, uBranch, hη_pos, _, hbase, _, hsep, h27, h35⟩
  refine ⟨η, hη_pos, fun m hm => ?_⟩
  let q56 : Fin 56 → Fin 8 → Fin 3 → ℝ := fun k => gauge17PosM m (uBranch k m)
  let lam56 : Fin 56 → ℝ := fun k => gauge17LamM m (uBranch k m)
  let q58 : Fin 58 → Fin 8 → Fin 3 → ℝ := fun a =>
    if h : a.val < 56 then q56 ⟨a.val, h⟩
    else if a.val = 56 then fun i => reflect3 (q56 26 i)
    else fun i => reflect3 (q56 34 i)
  let lam58 : Fin 58 → ℝ := fun a =>
    if h : a.val < 56 then lam56 ⟨a.val, h⟩
    else if a.val = 56 then lam56 26
    else lam56 34
  have h56_sep : ∀ i j : Fin 56, i ≠ j → ¬ AreSimilar8 (q56 i) (q56 j) :=
    fun i j hij => hsep i j hij m m hm hm
  have hch27 : IsChiral8 (q56 26) := (h27 m hm).2
  have hch35 : IsChiral8 (q56 34) := h35 m hm
  have hnot_refl_other : ∀ (k0 k : Fin 56), IsChiral8 (q56 k0) →
      ¬ AreDirectlySimilar8 (q56 k) (fun i => reflect3 (q56 k0 i)) := by
    intro k0 k hch hdir
    by_cases hk : k = k0
    · subst hk; exact hch hdir
    · have hsim : AreSimilar8 (q56 k) (q56 k0) :=
        areSimilar8_trans (areSimilar8_of_directlySimilar8 hdir) (areSimilar8_reflect3_left (q56 k0))
      exact h56_sep k k0 hk hsim
  refine ⟨q58, lam58, ?_, ?_, ?_⟩
  · intro a; dsimp only [q58, lam58]; split_ifs with h1 h2
    · exact (hbase ⟨a.val, h1⟩ m hm).1
    · exact isNewtonian8CC_reflect3 (hbase 26 m hm).1
    · exact isNewtonian8CC_reflect3 (hbase 34 m hm).1
  · intro a; dsimp only [q58]; split_ifs with h1 h2
    · exact (hbase ⟨a.val, h1⟩ m hm).2.1
    · exact strictly3D8_reflect3 (hbase 26 m hm).2.1
    · exact strictly3D8_reflect3 (hbase 34 m hm).2.1
  · intro a b hne hdir
    dsimp only [q58] at hdir
    by_cases ha1 : a.val < 56
    · by_cases hb1 : b.val < 56
      · simp only [ha1, hb1, ↓reduceDIte] at hdir
        have hne' : (⟨a.val, ha1⟩ : Fin 56) ≠ ⟨b.val, hb1⟩ :=
          fun h => hne (Fin.ext (congrArg (fun x : Fin 56 => x.val) h))
        exact h56_sep _ _ hne' (areSimilar8_of_directlySimilar8 hdir)
      · by_cases hb2 : b.val = 56
        · simp only [ha1, hb1, hb2, ↓reduceDIte, ↓reduceIte] at hdir
          exact hnot_refl_other 26 ⟨a.val, ha1⟩ hch27 hdir
        · simp only [ha1, hb1, hb2, ↓reduceDIte, ↓reduceIte] at hdir
          exact hnot_refl_other 34 ⟨a.val, ha1⟩ hch35 hdir
    · by_cases ha2 : a.val = 56
      · by_cases hb1 : b.val < 56
        · simp only [ha1, ha2, hb1, ↓reduceDIte, ↓reduceIte] at hdir
          exact hnot_refl_other 26 ⟨b.val, hb1⟩ hch27 (areDirectlySimilar8_symm hdir)
        · by_cases hb2 : b.val = 56
          · exact hne (Fin.ext (by omega))
          · simp only [ha1, ha2, hb1, hb2, ↓reduceDIte, ↓reduceIte] at hdir
            have hsim : AreSimilar8 (q56 26) (q56 34) :=
              areSimilar8_trans (areSimilar8_symm (areSimilar8_reflect3_left (q56 26)))
                (areSimilar8_trans (areSimilar8_of_directlySimilar8 hdir) (areSimilar8_reflect3_left (q56 34)))
            exact h56_sep 26 34 (by decide) hsim
      · by_cases hb1 : b.val < 56
        · simp only [ha1, ha2, hb1, ↓reduceDIte, ↓reduceIte] at hdir
          exact hnot_refl_other 34 ⟨b.val, hb1⟩ hch35 (areDirectlySimilar8_symm hdir)
        · by_cases hb2 : b.val = 56
          · simp only [ha1, ha2, hb1, hb2, ↓reduceDIte, ↓reduceIte] at hdir
            have hsim : AreSimilar8 (q56 34) (q56 26) :=
              areSimilar8_trans (areSimilar8_symm (areSimilar8_reflect3_left (q56 34)))
                (areSimilar8_trans (areSimilar8_of_directlySimilar8 hdir) (areSimilar8_reflect3_left (q56 26)))
            exact h56_sep 34 26 (by decide) hsim
          · exact hne (Fin.ext (by omega))

/-- **Perturbation Theorem 3 (693,528 Labeled Configurations mod `O(3)` Near Equal Masses):**
There exists `η > 0` such that for EVERY mass vector `m : Fin 8 → ℝ` with `|m i - 1| < η`,
there exist at least **693,528** strictly 3D spatial 8-body central configurations solving
all 24 weighted Cartesian Newtonian equations (`IsNewtonian8CC`), pairwise non-similar
modulo uniform scaling, arbitrary `O(3)` isometries, and translations (with fixed labels). -/
theorem perturbation_693528_labeled_O3_near_equal_mass :
    ∃ η : ℝ, 0 < η ∧
      ∀ m : Fin 8 → ℝ, (∀ i : Fin 8, |m i - 1| < η) →
        ∃ (q : Fin 693528 → Fin 8 → Fin 3 → ℝ) (lam : Fin 693528 → ℝ),
          (∀ a : Fin 693528, IsNewtonian8CC (q a) m (lam a)) ∧
          (∀ a : Fin 693528, Strictly3D8 (q a)) ∧
          (∀ a b : Fin 693528, a ≠ b → ¬ AreLabeledSimilarO3 (q a) (q b)) := by
  classical
  rcases fiftysix_branches_perturbed_core with ⟨η, uBranch, hη_pos, _, hbase, hdisj, hsep, _, _⟩
  refine ⟨η, hη_pos, fun m hm => ?_⟩
  let qOrbit : Fin 56 → Equiv.Perm (Fin 8) → Fin 8 → Fin 3 → ℝ :=
    fun k σ i => gauge17PosM (fun a => m (σ.symm a)) (uBranch k (fun a => m (σ.symm a))) (σ i)
  let lamOrbit : Fin 56 → Equiv.Perm (Fin 8) → ℝ :=
    fun k σ => gauge17LamM (fun a => m (σ.symm a)) (uBranch k (fun a => m (σ.symm a)))
  have hm_perm : ∀ σ : Equiv.Perm (Fin 8), ∀ a : Fin 8, |m (σ.symm a) - 1| < η :=
    fun σ a => hm (σ.symm a)
  have hSk : ∀ k : Fin 56, ∃ S : Finset (Equiv.Perm (Fin 8)),
      (∀ σ1 ∈ S, ∀ σ2 ∈ S, σ1 ≠ σ2 → ¬ AreLabeledSimilarO3 (qOrbit k σ1) (qOrbit k σ2)) ∧
      40320 / symOrderO3_56 k ≤ S.card := by
    intro k
    let R : Equiv.Perm (Fin 8) → Equiv.Perm (Fin 8) → Prop :=
      fun σ1 σ2 => AreLabeledSimilarO3 (qOrbit k σ1) (qOrbit k σ2)
    have hdeg : ∀ σ1 ∈ (Finset.univ : Finset (Equiv.Perm (Fin 8))),
        ((Finset.univ : Finset (Equiv.Perm (Fin 8))).filter (R σ1)).card ≤ symOrderO3_56 k := by
      intro σ1 _
      have hsub : ((Finset.univ : Finset (Equiv.Perm (Fin 8))).filter (R σ1)).image (fun σ2 => σ2 * σ1⁻¹) ⊆
          (Finset.univ : Finset (Equiv.Perm (Fin 8))).filter (fun τ =>
            ∀ a b : Fin 8, pairCompat8 (cert56 k).ndB a b (τ a) (τ b) = true) := by
        intro τ hτ
        rcases Finset.mem_image.mp hτ with ⟨σ2, hσ2, rfl⟩
        have hsim : AreLabeledSimilarO3 (qOrbit k σ1) (qOrbit k σ2) := (Finset.mem_filter.mp hσ2).2
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun a b => ?_⟩
        have htot_inv : ∀ σ : Equiv.Perm (Fin 8),
            totalDistSq8 (qOrbit k σ) = totalDistSq8 (gauge17PosM (fun c => m (σ.symm c)) (uBranch k (fun c => m (σ.symm c)))) := by
          intro σ; unfold totalDistSq8 qOrbit
          exact Fintype.sum_equiv σ _ _ fun i => Fintype.sum_equiv σ _ _ fun j => rfl
        have htot2 : 0 < totalDistSq8 (qOrbit k σ2) := by
          rw [htot_inv σ2]; exact (hbase k (fun c => m (σ2.symm c)) (hm_perm σ2)).2.2.2
        have hnd_eq := normDistPair8_eq_of_labeledO3 hsim htot2 (σ1.symm a) (σ1.symm b)
        unfold normDistPair8 at hnd_eq
        rw [htot_inv σ1, htot_inv σ2] at hnd_eq
        simp only [qOrbit, Equiv.apply_symm_apply] at hnd_eq
        have hnd_val : normDistPair8 (gauge17PosM (fun c => m (σ1.symm c)) (uBranch k (fun c => m (σ1.symm c)))) a b =
            normDistPair8 (gauge17PosM (fun c => m (σ2.symm c)) (uBranch k (fun c => m (σ2.symm c)))) ((σ2 * σ1⁻¹) a) ((σ2 * σ1⁻¹) b) := by
          simpa [normDistPair8, Equiv.Perm.mul_apply] using hnd_eq
        unfold pairCompat8
        cases h1 : pair28Idx a b with
        | none =>
          have hab : a = b := (pair28Idx_none_iff a b).mp h1
          subst hab
          have h2 : pair28Idx ((σ2 * σ1⁻¹) a) ((σ2 * σ1⁻¹) a) = none := (pair28Idx_none_iff _ _).mpr rfl
          rw [h2]
        | some p1 =>
          have hab : a ≠ b := fun h => by rw [(pair28Idx_none_iff a b).mpr h] at h1; cases h1
          have hne2 : (σ2 * σ1⁻¹) a ≠ (σ2 * σ1⁻¹) b := fun h => hab ((σ2 * σ1⁻¹).injective h)
          cases h2 : pair28Idx ((σ2 * σ1⁻¹) a) ((σ2 * σ1⁻¹) b) with
          | none => exact absurd ((pair28Idx_none_iff _ _).mp h2) hne2
          | some p2 =>
            have he1 : normDistPair8 (gauge17PosM (fun c => m (σ1.symm c)) (uBranch k (fun c => m (σ1.symm c)))) a b =
                normDistPair8 (gauge17PosM (fun c => m (σ1.symm c)) (uBranch k (fun c => m (σ1.symm c)))) (pair28 p1).1 (pair28 p1).2 := by
              unfold normDistPair8; rw [pair28Idx_some_distSq _ a b p1 h1]
            have he2 : normDistPair8 (gauge17PosM (fun c => m (σ2.symm c)) (uBranch k (fun c => m (σ2.symm c)))) ((σ2 * σ1⁻¹) a) ((σ2 * σ1⁻¹) b) =
                normDistPair8 (gauge17PosM (fun c => m (σ2.symm c)) (uBranch k (fun c => m (σ2.symm c)))) (pair28 p2).1 (pair28 p2).2 := by
              unfold normDistPair8; rw [pair28Idx_some_distSq _ _ _ p2 h2]
            rw [he1, he2] at hnd_val
            unfold ndOverlap8
            rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
            constructor
            · by_contra hgt
              have hlt : ((cert56 k).ndB p2).hi < ((cert56 k).ndB p1).lo := lt_of_not_ge hgt
              have hstrict := hdisj k p2 p1 hlt (fun c => m (σ2.symm c)) (fun c => m (σ1.symm c)) (hm_perm σ2) (hm_perm σ1)
              linarith
            · by_contra hgt
              have hlt : ((cert56 k).ndB p1).hi < ((cert56 k).ndB p2).lo := lt_of_not_ge hgt
              have hstrict := hdisj k p1 p2 hlt (fun c => m (σ1.symm c)) (fun c => m (σ2.symm c)) (hm_perm σ1) (hm_perm σ2)
              linarith
      have hinj : Function.Injective (fun σ2 : Equiv.Perm (Fin 8) => σ2 * σ1⁻¹) :=
        mul_left_injective σ1⁻¹
      calc ((Finset.univ : Finset (Equiv.Perm (Fin 8))).filter (R σ1)).card
          = (((Finset.univ : Finset (Equiv.Perm (Fin 8))).filter (R σ1)).image (fun σ2 => σ2 * σ1⁻¹)).card :=
            (Finset.card_image_of_injective _ hinj).symm
        _ ≤ ((Finset.univ : Finset (Equiv.Perm (Fin 8))).filter (fun τ =>
              ∀ a b : Fin 8, pairCompat8 (cert56 k).ndB a b (τ a) (τ b) = true)).card :=
            Finset.card_le_card hsub
        _ ≤ symOrderO3_56 k := card_compat_O3_le_56 k
    rcases exists_independent_subset_of_deg_le R (fun σ => areLabeledSimilarO3_refl _)
        (fun _ _ h => areLabeledSimilarO3_symm h) (symOrderO3_56 k) Finset.univ hdeg with
      ⟨S, _, hS_ind, hS_mul⟩
    have hcard_S8 : (Finset.univ : Finset (Equiv.Perm (Fin 8))).card = 40320 := by
      rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]; decide
    rw [hcard_S8] at hS_mul
    have hdiv : 40320 / symOrderO3_56 k ≤ S.card := Nat.div_le_of_le_mul (by rwa [mul_comm])
    exact ⟨S, hS_ind, hdiv⟩
  choose Sk hSk_ind hSk_card using hSk
  let allPairs : Finset ((k : Fin 56) × Equiv.Perm (Fin 8)) := Finset.univ.sigma Sk
  have hcard_ge : 693528 ≤ allPairs.card := by
    rw [Finset.card_sigma, ← sum_orbit_O3_56]
    exact Finset.sum_le_sum fun k _ => hSk_card k
  let e := allPairs.equivFin
  let pick : Fin 693528 → (k : Fin 56) × Equiv.Perm (Fin 8) :=
    fun a => (e.symm ⟨a.val, lt_of_lt_of_le a.isLt hcard_ge⟩).val
  have hpick_mem : ∀ a : Fin 693528, pick a ∈ allPairs :=
    fun a => (e.symm ⟨a.val, lt_of_lt_of_le a.isLt hcard_ge⟩).property
  have hpick_inj : Function.Injective pick := by
    intro a b hab
    have hsub : e.symm ⟨a.val, lt_of_lt_of_le a.isLt hcard_ge⟩ = e.symm ⟨b.val, lt_of_lt_of_le b.isLt hcard_ge⟩ :=
      Subtype.ext hab
    have hfin := e.symm.injective hsub
    have hval : a.val = b.val := congrArg (fun x : Fin allPairs.card => x.val) hfin
    exact Fin.ext hval
  refine ⟨fun a => qOrbit (pick a).1 (pick a).2, fun a => lamOrbit (pick a).1 (pick a).2, ?_, ?_, ?_⟩
  · intro a
    exact isNewtonian8CC_comp_perm (pick a).2 (hbase (pick a).1 _ (hm_perm (pick a).2)).1
  · intro a
    exact strictly3D8_comp_perm (pick a).2 (hbase (pick a).1 _ (hm_perm (pick a).2)).2.1
  · intro a b hne hsim
    have hpne : pick a ≠ pick b := fun h => hne (hpick_inj h)
    by_cases hk : (pick a).1 = (pick b).1
    · change AreLabeledSimilarO3 (qOrbit (pick a).1 (pick a).2) (qOrbit (pick b).1 (pick b).2) at hsim
      rcases pa : pick a with ⟨k1, σ1⟩
      rcases pb : pick b with ⟨k2, σ2⟩
      rw [pa, pb] at hk hsim hpne
      dsimp only at hk; subst hk
      have hσne : σ1 ≠ σ2 := fun h => hpne (by subst h; rfl)
      have h1 : σ1 ∈ Sk k1 := (Finset.mem_sigma.mp (pa ▸ hpick_mem a)).2
      have h2 : σ2 ∈ Sk k1 := (Finset.mem_sigma.mp (pb ▸ hpick_mem b)).2
      exact hSk_ind k1 σ1 h1 σ2 h2 hσne hsim
    · rcases hsim with ⟨s, hs, hd⟩
      have hsim8 : AreSimilar8
          (gauge17PosM (fun c => m ((pick a).2.symm c)) (uBranch (pick a).1 (fun c => m ((pick a).2.symm c))))
          (gauge17PosM (fun c => m ((pick b).2.symm c)) (uBranch (pick b).1 (fun c => m ((pick b).2.symm c)))) := by
        refine ⟨s, (pick a).2 * (pick b).2⁻¹, hs, fun i j => ?_⟩
        have h := hd ((pick b).2.symm i) ((pick b).2.symm j)
        simpa [qOrbit, Equiv.Perm.mul_apply] using h
      exact hsep (pick a).1 (pick b).1 hk _ _ (hm_perm (pick a).2) (hm_perm (pick b).2) hsim8

/-- **Perturbation Theorem 4 (1,387,056 = 2 × 693,528 Oriented Labeled Configurations mod `SO(3)` Near Equal Masses):**
There exists `η > 0` such that for EVERY mass vector `m : Fin 8 → ℝ` with `|m i - 1| < η`,
there exist at least **1,387,056** strictly 3D spatial 8-body central configurations solving
all 24 weighted Cartesian Newtonian equations (`IsNewtonian8CC`), pairwise non-similar
modulo uniform scaling, proper rotations `SO(3)`, and translations (with fixed labels).
This includes BOTH chiral enantiomorphs `±P27` (`2 × 40,320 = 80,640`) and `±P35`
(`2 × 20,160 = 40,320`), establishing the exact universal 2:1 labeled ratio `1,387,056 = 2 × 693,528`! -/
theorem perturbation_1387056_labeled_SO3_near_equal_mass :
    ∃ η : ℝ, 0 < η ∧
      ∀ m : Fin 8 → ℝ, (∀ i : Fin 8, |m i - 1| < η) →
        ∃ (q : Fin 1387056 → Fin 8 → Fin 3 → ℝ) (lam : Fin 1387056 → ℝ),
          (∀ a : Fin 1387056, IsNewtonian8CC (q a) m (lam a)) ∧
          (∀ a : Fin 1387056, Strictly3D8 (q a)) ∧
          (∀ a b : Fin 1387056, a ≠ b → ¬ AreLabeledSimilarSO3 (q a) (q b)) := by
  rcases perturbation_693528_labeled_O3_near_equal_mass with ⟨η, hη_pos, hO3⟩
  refine ⟨η, hη_pos, fun m hm => ?_⟩
  rcases hO3 m hm with ⟨q, lam, hcc, h3d, hsep⟩
  exact labeled_SO3_double_of_O3 q lam hcc h3d hsep

end Spatial8
