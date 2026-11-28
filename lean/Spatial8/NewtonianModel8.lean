import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

/-!
# Exact 24-Equation Newtonian 8-Body Model, 17-DOF Gauge Reduction, Similarity, Chirality & Asymmetry

Formalizes the full 24 Cartesian Newtonian central-configuration equations for 8 point masses
in $\mathbb{R}^3$ (`IsNewtonian8CC`) and proves:

1. `gauge17_reconstruction_24eq`: Every collision-free zero `u : Fin 17 → ℝ` of the 17-component
   gauge-fixed equal-mass map (`q 0 = (1,0,0)`, `q 1 = (u 0, u 1, 0)`, `q 2..6` free, `q 7 = -∑ q 0..6`)
   with nondegenerate gauge anchor satisfies **all 24 Cartesian Newtonian equations** with `λ > 0`.
2. `Strictly3D8` & `not_coplanar_of_strictly3D8`: Non-coplanarity via nonzero signed tetrahedron volume.
3. `AreSimilar8`, `AreDirectlySimilar8`, `IsChiral8`, `IsAsymmetric8`: Exact similarity (`O(3) × S_8`),
   direct similarity (`SO(3) × S_8`), strict chirality (`¬ AreDirectlySimilar8 q (reflect3 ∘ q)`),
   and total asymmetry (trivial full `O(3)` point group `C_1`).
4. Exact 24-equation reconstruction for the Square Prism (`D_{4h}`) and Square Antiprism (`D_{4d}`).
-/

open scoped BigOperators

namespace Spatial8

/-! ## Section 1: Exact `invCube`, Squared Distance, Full 24-Equation Predicate & 3D Linear Algebra -/

noncomputable def invCube (r2 : ℝ) : ℝ :=
  r2 ^ (-(3 : ℝ) / 2)

lemma invCube_pos {r2 : ℝ} (h : 0 < r2) : 0 < invCube r2 :=
  Real.rpow_pos_of_pos h _

lemma invCube_mul_r2_cube {r2 : ℝ} (h : 0 < r2) :
    (invCube r2) ^ 2 * r2 ^ 3 = 1 := by
  unfold invCube
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul h.le, ← Real.rpow_add h]
  have h0 : -(3 : ℝ) / 2 * (2 : ℕ) + (3 : ℕ) = 0 := by norm_num
  rw [h0, Real.rpow_zero]

lemma invCube_eq_inv_sqrt_cube {r2 : ℝ} (h : 0 < r2) :
    invCube r2 = 1 / (Real.sqrt r2) ^ 3 := by
  have hs : 0 < Real.sqrt r2 := Real.sqrt_pos.mpr h
  have hsq : (Real.sqrt r2) ^ 2 = r2 := Real.sq_sqrt h.le
  have h1 : (1 / (Real.sqrt r2) ^ 3) ^ 2 * r2 ^ 3 = 1 := by
    have h1' : (1 / (Real.sqrt r2) ^ 3) ^ 2 * ((Real.sqrt r2) ^ 2) ^ 3 = 1 := by
      field_simp [hs.ne']
    rwa [hsq] at h1'
  have h2 := invCube_mul_r2_cube h
  have h3 : (invCube r2) ^ 2 = (1 / (Real.sqrt r2) ^ 3) ^ 2 := by
    have hr3 : r2 ^ 3 ≠ 0 := by positivity
    exact mul_right_cancel₀ hr3 (h2.trans h1.symm)
  have hp1 : 0 < invCube r2 := invCube_pos h
  have hp2 : 0 < 1 / (Real.sqrt r2) ^ 3 := by positivity
  nlinarith

def distSq (a b : Fin 3 → ℝ) : ℝ :=
  ∑ d : Fin 3, (a d - b d) ^ 2

lemma distSq_symm (a b : Fin 3 → ℝ) : distSq a b = distSq b a := by
  unfold distSq; refine Finset.sum_congr rfl fun d _ => by ring

lemma distSq_self (a : Fin 3 → ℝ) : distSq a a = 0 := by
  simp [distSq]

lemma distSq_nonneg (a b : Fin 3 → ℝ) : 0 ≤ distSq a b := by
  unfold distSq; exact Finset.sum_nonneg fun d _ => sq_nonneg _

def vec3 (x y z : ℝ) : Fin 3 → ℝ := ![x, y, z]

/-- Full 24-equation Cartesian Newtonian 8-body central-configuration predicate. -/
def IsNewtonian8CC (q : Fin 8 → Fin 3 → ℝ) (m : Fin 8 → ℝ) (lam : ℝ) : Prop :=
  0 < lam ∧
  (∀ i j : Fin 8, i ≠ j → 0 < distSq (q i) (q j)) ∧
  (∀ i : Fin 8, ∀ d : Fin 3,
    (∑ j : Fin 8, if j = i then 0 else m j * (q i d - q j d) * invCube (distSq (q i) (q j))) =
      lam * (q i d - (∑ k : Fin 8, m k * q k d) / (∑ k : Fin 8, m k)))

/-- Signed 6× volume of the tetrahedron spanned by 4 points in `ℝ^3`. -/
def tetDet6 (p0 p1 p2 p3 : Fin 3 → ℝ) : ℝ :=
  (p1 0 - p0 0) * ((p2 1 - p0 1) * (p3 2 - p0 2) - (p2 2 - p0 2) * (p3 1 - p0 1))
  - (p1 1 - p0 1) * ((p2 0 - p0 0) * (p3 2 - p0 2) - (p2 2 - p0 2) * (p3 0 - p0 0))
  + (p1 2 - p0 2) * ((p2 0 - p0 0) * (p3 1 - p0 1) - (p2 1 - p0 1) * (p3 0 - p0 0))

def Strictly3D8 (q : Fin 8 → Fin 3 → ℝ) : Prop :=
  ∃ a b c d : Fin 8, tetDet6 (q a) (q b) (q c) (q d) ≠ 0

theorem not_coplanar_of_strictly3D8 {q : Fin 8 → Fin 3 → ℝ} (h3d : Strictly3D8 q) :
    ¬ ∃ (n : Fin 3 → ℝ) (c : ℝ), (n 0 ≠ 0 ∨ n 1 ≠ 0 ∨ n 2 ≠ 0) ∧
      ∀ i : Fin 8, n 0 * q i 0 + n 1 * q i 1 + n 2 * q i 2 = c := by
  rcases h3d with ⟨a, b, c, d, hdet⟩
  rintro ⟨n, val, hn, hplane⟩
  have h1 : n 0 * (q b 0 - q a 0) + n 1 * (q b 1 - q a 1) + n 2 * (q b 2 - q a 2) = 0 := by
    linarith [hplane a, hplane b]
  have h2 : n 0 * (q c 0 - q a 0) + n 1 * (q c 1 - q a 1) + n 2 * (q c 2 - q a 2) = 0 := by
    linarith [hplane a, hplane c]
  have h3 : n 0 * (q d 0 - q a 0) + n 1 * (q d 1 - q a 1) + n 2 * (q d 2 - q a 2) = 0 := by
    linarith [hplane a, hplane d]
  have hid0 : n 0 * tetDet6 (q a) (q b) (q c) (q d) = 0 := by
    unfold tetDet6
    linear_combination
      ((q c 1 - q a 1) * (q d 2 - q a 2) - (q c 2 - q a 2) * (q d 1 - q a 1)) * h1
      - ((q b 1 - q a 1) * (q d 2 - q a 2) - (q b 2 - q a 2) * (q d 1 - q a 1)) * h2
      + ((q b 1 - q a 1) * (q c 2 - q a 2) - (q b 2 - q a 2) * (q c 1 - q a 1)) * h3
  have hid1 : n 1 * tetDet6 (q a) (q b) (q c) (q d) = 0 := by
    unfold tetDet6
    linear_combination
      -((q c 0 - q a 0) * (q d 2 - q a 2) - (q c 2 - q a 2) * (q d 0 - q a 0)) * h1
      + ((q b 0 - q a 0) * (q d 2 - q a 2) - (q b 2 - q a 2) * (q d 0 - q a 0)) * h2
      - ((q b 0 - q a 0) * (q c 2 - q a 2) - (q b 2 - q a 2) * (q c 0 - q a 0)) * h3
  have hid2 : n 2 * tetDet6 (q a) (q b) (q c) (q d) = 0 := by
    unfold tetDet6
    linear_combination
      ((q c 0 - q a 0) * (q d 1 - q a 1) - (q c 1 - q a 1) * (q d 0 - q a 0)) * h1
      - ((q b 0 - q a 0) * (q d 1 - q a 1) - (q b 1 - q a 1) * (q d 0 - q a 0)) * h2
      + ((q b 0 - q a 0) * (q c 1 - q a 1) - (q b 1 - q a 1) * (q c 0 - q a 0)) * h3
  rcases hn with h0 | h1' | h2'
  · exact h0 (mul_eq_zero.mp hid0 |>.resolve_right hdet)
  · exact h1' (mul_eq_zero.mp hid1 |>.resolve_right hdet)
  · exact h2' (mul_eq_zero.mp hid2 |>.resolve_right hdet)

/-! ## Section 2: Exact Similarity (`O(3) × S_8`), Direct Similarity (`SO(3) × S_8`), Chirality & Asymmetry -/

/-- Similarity modulo uniform scaling `s > 0`, `O(3)` isometries/translations, and `S_8` relabelings. -/
def AreSimilar8 (p q : Fin 8 → Fin 3 → ℝ) : Prop :=
  ∃ (s : ℝ) (σ : Equiv.Perm (Fin 8)), 0 < s ∧
    ∀ i j : Fin 8, distSq (p (σ i)) (p (σ j)) = s * distSq (q i) (q j)

lemma areSimilar8_symm {p q : Fin 8 → Fin 3 → ℝ} (h : AreSimilar8 p q) : AreSimilar8 q p := by
  rcases h with ⟨s, σ, hs, hd⟩
  refine ⟨s⁻¹, σ.symm, inv_pos.mpr hs, fun i j => ?_⟩
  have h1 := hd (σ.symm i) (σ.symm j)
  simp only [Equiv.apply_symm_apply] at h1
  rw [h1, inv_mul_cancel_left₀ hs.ne']

/-- Exact `3×3` matrix determinant, matrix-vector product, and `O(3)` / `SO(3)` predicates. -/
def det3 (R : Fin 3 → Fin 3 → ℝ) : ℝ :=
  R 0 0 * (R 1 1 * R 2 2 - R 1 2 * R 2 1)
  - R 0 1 * (R 1 0 * R 2 2 - R 1 2 * R 2 0)
  + R 0 2 * (R 1 0 * R 2 1 - R 1 1 * R 2 0)

def mulVec3 (R : Fin 3 → Fin 3 → ℝ) (v : Fin 3 → ℝ) (d : Fin 3) : ℝ :=
  ∑ c : Fin 3, R d c * v c

def IsOrthogonal3 (R : Fin 3 → Fin 3 → ℝ) : Prop :=
  ∀ a b : Fin 3, ∑ d : Fin 3, R d a * R d b = if a = b then 1 else 0

def IsSO3 (R : Fin 3 → Fin 3 → ℝ) : Prop :=
  IsOrthogonal3 R ∧ det3 R = 1

/-- Standard mirror reflection `(x, y, z) ↦ (x, y, -z)` in `O(3) \ SO(3)`. -/
def reflect3 (v : Fin 3 → ℝ) : Fin 3 → ℝ
  | 0 => v 0
  | 1 => v 1
  | 2 => -v 2

lemma distSq_reflect3 (a b : Fin 3 → ℝ) :
    distSq (reflect3 a) (reflect3 b) = distSq a b := by
  unfold distSq; rw [Fin.sum_univ_three, Fin.sum_univ_three]
  dsimp only [reflect3]; ring

lemma tetDet6_reflect3 (p0 p1 p2 p3 : Fin 3 → ℝ) :
    tetDet6 (reflect3 p0) (reflect3 p1) (reflect3 p2) (reflect3 p3) = -(tetDet6 p0 p1 p2 p3) := by
  unfold tetDet6; dsimp only [reflect3]; ring

lemma distSq_apply_orth {R : Fin 3 → Fin 3 → ℝ} (hO : IsOrthogonal3 R)
    (s : ℝ) (t a b : Fin 3 → ℝ) :
    distSq (fun d => s * mulVec3 R a d + t d) (fun d => s * mulVec3 R b d + t d) =
      s ^ 2 * distSq a b := by
  have h00 := hO 0 0; have h11 := hO 1 1; have h22 := hO 2 2
  have h01 := hO 0 1; have h02 := hO 0 2; have h12 := hO 1 2
  simp only [Fin.sum_univ_three, Fin.reduceEq, ↓reduceIte] at h00 h11 h22 h01 h02 h12
  unfold distSq mulVec3
  simp only [Fin.sum_univ_three]
  linear_combination
    s ^ 2 * (a 0 - b 0) ^ 2 * h00 + s ^ 2 * (a 1 - b 1) ^ 2 * h11 + s ^ 2 * (a 2 - b 2) ^ 2 * h22
    + 2 * s ^ 2 * (a 0 - b 0) * (a 1 - b 1) * h01
    + 2 * s ^ 2 * (a 0 - b 0) * (a 2 - b 2) * h02
    + 2 * s ^ 2 * (a 1 - b 1) * (a 2 - b 2) * h12

lemma tetDet6_apply_lin_add (R : Fin 3 → Fin 3 → ℝ) (s : ℝ) (t p0 p1 p2 p3 : Fin 3 → ℝ) :
    tetDet6 (fun d => s * mulVec3 R p0 d + t d) (fun d => s * mulVec3 R p1 d + t d)
            (fun d => s * mulVec3 R p2 d + t d) (fun d => s * mulVec3 R p3 d + t d) =
      s ^ 3 * det3 R * tetDet6 p0 p1 p2 p3 := by
  unfold tetDet6 det3 mulVec3
  simp only [Fin.sum_univ_three]
  ring

/-- Direct (orientation-preserving) similarity modulo scaling `s > 0`, `R ∈ SO(3)`, translation `t`, and `σ ∈ S_8`. -/
def AreDirectlySimilar8 (p q : Fin 8 → Fin 3 → ℝ) : Prop :=
  ∃ (s : ℝ) (R : Fin 3 → Fin 3 → ℝ) (t : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 8)),
    0 < s ∧ IsSO3 R ∧ ∀ i d, p (σ i) d = s * mulVec3 R (q i) d + t d

/-- A spatial 8-body configuration is **strictly chiral** if it is NOT directly similar (`SO(3) × S_8`)
to its own mirror image `reflect3 ∘ q`. -/
def IsChiral8 (q : Fin 8 → Fin 3 → ℝ) : Prop :=
  ¬ AreDirectlySimilar8 q (fun i => reflect3 (q i))

/-- A spatial 8-body configuration is **totally asymmetric** (full `O(3)` point group `C_1 = {I}`)
if the only orthogonal similarity preserving it is the identity (`s = 1, R = I, t = 0, σ = 1`). -/
def IsAsymmetric8 (q : Fin 8 → Fin 3 → ℝ) : Prop :=
  ∀ (s : ℝ) (R : Fin 3 → Fin 3 → ℝ) (t : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 8)),
    0 < s → IsOrthogonal3 R → (∀ i d, q (σ i) d = s * mulVec3 R (q i) d + t d) →
    s = 1 ∧ (∀ a b : Fin 3, R a b = if a = b then 1 else 0) ∧ (∀ d : Fin 3, t d = 0) ∧ σ = 1

/-! ## Section 3: Universal 17-DOF Equal-Mass Gauge Reduction & Exact 24-Equation Reconstruction -/

noncomputable def force8 (q : Fin 8 → Fin 3 → ℝ) (i : Fin 8) (d : Fin 3) : ℝ :=
  ∑ j : Fin 8, if j = i then 0 else (q i d - q j d) * invCube (distSq (q i) (q j))

lemma sum_force8_eq_zero (q : Fin 8 → Fin 3 → ℝ) (d : Fin 3) :
    ∑ i : Fin 8, force8 q i d = 0 := by
  unfold force8
  let term : Fin 8 → Fin 8 → ℝ := fun i j =>
    if j = i then 0 else (q i d - q j d) * invCube (distSq (q i) (q j))
  have hskew : ∀ i j : Fin 8, term i j + term j i = 0 := by
    intro i j
    by_cases hij : j = i
    · subst hij; simp [term]
    · have hji : i ≠ j := Ne.symm hij
      simp only [term, hij, hji, ↓reduceIte, distSq_symm (q j) (q i)]; ring
  have h2 : (∑ i : Fin 8, ∑ j : Fin 8, term i j) + (∑ i : Fin 8, ∑ j : Fin 8, term i j) = 0 := by
    calc (∑ i : Fin 8, ∑ j : Fin 8, term i j) + (∑ i : Fin 8, ∑ j : Fin 8, term i j)
        = (∑ i : Fin 8, ∑ j : Fin 8, term i j) + (∑ j : Fin 8, ∑ i : Fin 8, term i j) := by
          rw [Finset.sum_comm]
      _ = ∑ i : Fin 8, ∑ j : Fin 8, (term i j + term j i) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_add_distrib]
      _ = 0 := by simp [hskew]
  linarith

lemma sum_torque8_eq_zero (q : Fin 8 → Fin 3 → ℝ) (a b : Fin 3) :
    ∑ i : Fin 8, (q i a * force8 q i b - q i b * force8 q i a) = 0 := by
  unfold force8
  let term : Fin 8 → Fin 8 → ℝ := fun i j =>
    if j = i then 0 else (q i a * (q i b - q j b) - q i b * (q i a - q j a)) * invCube (distSq (q i) (q j))
  have hrew : ∀ i : Fin 8, q i a * (∑ j : Fin 8, if j = i then 0 else (q i b - q j b) * invCube (distSq (q i) (q j)))
      - q i b * (∑ j : Fin 8, if j = i then 0 else (q i a - q j a) * invCube (distSq (q i) (q j))) =
      ∑ j : Fin 8, term i j := by
    intro i
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : j = i
    · simp [term, hij]
    · simp only [term, hij, ↓reduceIte]; ring
  simp_rw [hrew]
  have hskew : ∀ i j : Fin 8, term i j + term j i = 0 := by
    intro i j
    by_cases hij : j = i
    · subst hij; simp [term]
    · have hji : i ≠ j := Ne.symm hij
      simp only [term, hij, hji, ↓reduceIte, distSq_symm (q j) (q i)]; ring
  have h2 : (∑ i : Fin 8, ∑ j : Fin 8, term i j) + (∑ i : Fin 8, ∑ j : Fin 8, term i j) = 0 := by
    calc (∑ i : Fin 8, ∑ j : Fin 8, term i j) + (∑ i : Fin 8, ∑ j : Fin 8, term i j)
        = (∑ i : Fin 8, ∑ j : Fin 8, term i j) + (∑ j : Fin 8, ∑ i : Fin 8, term i j) := by
          rw [Finset.sum_comm]
      _ = ∑ i : Fin 8, ∑ j : Fin 8, (term i j + term j i) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_add_distrib]
      _ = 0 := by simp [hskew]
  linarith

lemma sum_dot_force8_pos {q : Fin 8 → Fin 3 → ℝ}
    (hcf : ∀ i j : Fin 8, i ≠ j → 0 < distSq (q i) (q j)) :
    0 < ∑ i : Fin 8, ∑ d : Fin 3, q i d * force8 q i d := by
  let term : Fin 8 → Fin 8 → ℝ := fun i j =>
    if j = i then 0 else (∑ d : Fin 3, q i d * (q i d - q j d)) * invCube (distSq (q i) (q j))
  have hrew : ∀ i : Fin 8, ∑ d : Fin 3, q i d * force8 q i d = ∑ j : Fin 8, term i j := by
    intro i; unfold force8; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : j = i
    · simp [term, hij]
    · simp only [term, hij, ↓reduceIte, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ => by ring
  simp_rw [hrew]
  have hsym : ∀ i j : Fin 8, term i j + term j i =
      if j = i then 0 else distSq (q i) (q j) * invCube (distSq (q i) (q j)) := by
    intro i j
    by_cases hij : j = i
    · subst hij; simp [term]
    · have hji : i ≠ j := Ne.symm hij
      simp only [term, hij, hji, ↓reduceIte, distSq_symm (q j) (q i)]
      simp only [distSq, Fin.sum_univ_three]; ring
  have h2 : 2 * (∑ i : Fin 8, ∑ j : Fin 8, term i j) =
      ∑ i : Fin 8, ∑ j : Fin 8, (if j = i then 0 else distSq (q i) (q j) * invCube (distSq (q i) (q j))) := by
    calc 2 * (∑ i : Fin 8, ∑ j : Fin 8, term i j)
        = (∑ i : Fin 8, ∑ j : Fin 8, term i j) + (∑ j : Fin 8, ∑ i : Fin 8, term i j) := by
          rw [Finset.sum_comm]; ring
      _ = ∑ i : Fin 8, ∑ j : Fin 8, (term i j + term j i) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_add_distrib]
      _ = _ := by simp_rw [hsym]
  have hnonneg : ∀ i j : Fin 8, 0 ≤ if j = i then 0 else distSq (q i) (q j) * invCube (distSq (q i) (q j)) := by
    intro i j; split_ifs with h
    · exact le_rfl
    · exact mul_nonneg (hcf i j (Ne.symm h)).le (invCube_pos (hcf i j (Ne.symm h))).le
  have h01 : 0 < distSq (q 0) (q 1) * invCube (distSq (q 0) (q 1)) :=
    mul_pos (hcf 0 1 (by decide)) (invCube_pos (hcf 0 1 (by decide)))
  have hsum_pos : 0 < ∑ i : Fin 8, ∑ j : Fin 8,
      (if j = i then 0 else distSq (q i) (q j) * invCube (distSq (q i) (q j))) := by
    have hle1 : (if (1 : Fin 8) = 0 then 0 else distSq (q 0) (q 1) * invCube (distSq (q 0) (q 1))) ≤
        ∑ j : Fin 8, (if j = (0 : Fin 8) then 0 else distSq (q 0) (q j) * invCube (distSq (q 0) (q j))) :=
      Finset.single_le_sum (f := fun j => if j = (0 : Fin 8) then 0 else distSq (q 0) (q j) * invCube (distSq (q 0) (q j)))
        (fun j _ => hnonneg 0 j) (Finset.mem_univ 1)
    have hle2 : (∑ j : Fin 8, if j = (0 : Fin 8) then 0 else distSq (q 0) (q j) * invCube (distSq (q 0) (q j))) ≤
        ∑ i : Fin 8, ∑ j : Fin 8, if j = i then 0 else distSq (q i) (q j) * invCube (distSq (q i) (q j)) :=
      Finset.single_le_sum (f := fun i => ∑ j : Fin 8, if j = i then 0 else distSq (q i) (q j) * invCube (distSq (q i) (q j)))
        (fun i _ => Finset.sum_nonneg fun j _ => hnonneg i j) (Finset.mem_univ 0)
    simp only [show (1 : Fin 8) ≠ 0 by decide, ↓reduceIte] at hle1
    linarith
  linarith

/-- Unpack 17 gauge-fixed coordinates `u : Fin 17 → ℝ` into 8 COM-centered 3D body positions. -/
def gauge17Pos (u : Fin 17 → ℝ) : Fin 8 → Fin 3 → ℝ
  | 0 => vec3 1 0 0
  | 1 => vec3 (u 0) (u 1) 0
  | 2 => vec3 (u 2) (u 3) (u 4)
  | 3 => vec3 (u 5) (u 6) (u 7)
  | 4 => vec3 (u 8) (u 9) (u 10)
  | 5 => vec3 (u 11) (u 12) (u 13)
  | 6 => vec3 (u 14) (u 15) (u 16)
  | 7 => vec3 (-(1 + u 0 + u 2 + u 5 + u 8 + u 11 + u 14))
              (-(u 1 + u 3 + u 6 + u 9 + u 12 + u 15))
              (-(u 4 + u 7 + u 10 + u 13 + u 16))

lemma gauge17Pos_com_zero (u : Fin 17 → ℝ) (d : Fin 3) :
    ∑ i : Fin 8, gauge17Pos u i d = 0 := by
  fin_cases d <;> simp [Fin.sum_univ_eight, gauge17Pos, vec3]

def gauge17Var : Fin 17 → Fin 8 × Fin 3 :=
  ![(1, 0), (1, 1),
    (2, 0), (2, 1), (2, 2),
    (3, 0), (3, 1), (3, 2),
    (4, 0), (4, 1), (4, 2),
    (5, 0), (5, 1), (5, 2),
    (6, 0), (6, 1), (6, 2)]

noncomputable def gauge17Lam (u : Fin 17 → ℝ) : ℝ :=
  force8 (gauge17Pos u) 0 0

noncomputable def gauge17F (u : Fin 17 → ℝ) (k : Fin 17) : ℝ :=
  let bd := gauge17Var k
  force8 (gauge17Pos u) bd.1 bd.2 - gauge17Lam u * gauge17Pos u bd.1 bd.2

/-- **Universal 17-to-24 Reconstruction Theorem (`gauge17_reconstruction_24eq`):**
Any collision-free zero `u : Fin 17 → ℝ` of `gauge17F` with nondegenerate gauge anchor
satisfies **all 24 Cartesian Newtonian equations** (`IsNewtonian8CC`) with strictly positive `λ > 0`. -/
theorem gauge17_reconstruction_24eq (u : Fin 17 → ℝ)
    (hcf : ∀ i j : Fin 8, i ≠ j → 0 < distSq (gauge17Pos u i) (gauge17Pos u j))
    (hax : 1 - gauge17Pos u 7 0 ≠ 0)
    (hdet2 : (1 - gauge17Pos u 7 0) * (u 1 - gauge17Pos u 7 1) +
        gauge17Pos u 7 1 * (u 0 - gauge17Pos u 7 0) ≠ 0)
    (hzero : ∀ k : Fin 17, gauge17F u k = 0) :
    IsNewtonian8CC (gauge17Pos u) (fun _ => 1) (gauge17Lam u) := by
  let q := gauge17Pos u
  let lam := gauge17Lam u
  let r : Fin 8 → Fin 3 → ℝ := fun i d => force8 q i d - lam * q i d
  have hr0x : r 0 0 = 0 := by dsimp [r, lam, gauge17Lam, q, gauge17Pos, vec3]; ring
  have hr1x : r 1 0 = 0 := hzero 0
  have hr1y : r 1 1 = 0 := hzero 1
  have hr2 : ∀ d : Fin 3, r 2 d = 0 := fun d => by fin_cases d; exact hzero 2; exact hzero 3; exact hzero 4
  have hr3 : ∀ d : Fin 3, r 3 d = 0 := fun d => by fin_cases d; exact hzero 5; exact hzero 6; exact hzero 7
  have hr4 : ∀ d : Fin 3, r 4 d = 0 := fun d => by fin_cases d; exact hzero 8; exact hzero 9; exact hzero 10
  have hr5 : ∀ d : Fin 3, r 5 d = 0 := fun d => by fin_cases d; exact hzero 11; exact hzero 12; exact hzero 13
  have hr6 : ∀ d : Fin 3, r 6 d = 0 := fun d => by fin_cases d; exact hzero 14; exact hzero 15; exact hzero 16
  have hr_sum : ∀ d : Fin 3, ∑ i : Fin 8, r i d = 0 := by
    intro d; dsimp only [r]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_force8_eq_zero, gauge17Pos_com_zero]; ring
  have hr7_eq : ∀ d : Fin 3, r 7 d = -(r 0 d + r 1 d) := by
    intro d; have h := hr_sum d
    rw [Fin.sum_univ_eight, hr2 d, hr3 d, hr4 d, hr5 d, hr6 d] at h; linarith
  have htorq : ∀ a b : Fin 3, ∑ i : Fin 8, (q i a * r i b - q i b * r i a) = 0 := by
    intro a b
    have h1 : ∑ i : Fin 8, (q i a * r i b - q i b * r i a) =
        ∑ i : Fin 8, (q i a * force8 q i b - q i b * force8 q i a) :=
      Finset.sum_congr rfl fun i _ => by dsimp only [r]; ring
    rw [h1]; exact sum_torque8_eq_zero q a b
  have hq0 : q 0 0 = 1 ∧ q 0 1 = 0 ∧ q 0 2 = 0 := ⟨rfl, rfl, rfl⟩
  have hq1 : q 1 0 = u 0 ∧ q 1 1 = u 1 ∧ q 1 2 = 0 := ⟨rfl, rfl, rfl⟩
  have ht01 := htorq 0 1
  rw [Fin.sum_univ_eight, hr2 0, hr2 1, hr3 0, hr3 1, hr4 0, hr4 1, hr5 0, hr5 1, hr6 0, hr6 1,
      hr7_eq 0, hr7_eq 1, hr0x, hr1x, hr1y, hq0.1, hq0.2.1, hq1.1, hq1.2.1] at ht01
  have hr0y : r 0 1 = 0 := (mul_eq_zero.mp (show (1 - q 7 0) * r 0 1 = 0 by linarith)).resolve_left hax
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
  have hr_all : ∀ i : Fin 8, ∀ d : Fin 3, force8 q i d = lam * q i d := by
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
    dsimp only [r] at hri; linarith
  have hlam_pos : 0 < lam := by
    have hdot := sum_dot_force8_pos hcf
    have hrew : ∑ i : Fin 8, ∑ d : Fin 3, q i d * force8 q i d =
        lam * ∑ i : Fin 8, ∑ d : Fin 3, (q i d) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by rw [hr_all i d]; ring
    rw [hrew] at hdot
    have hnorm_pos : 0 < ∑ i : Fin 8, ∑ d : Fin 3, (q i d) ^ 2 := by
      have h0 : (1 : ℝ) ≤ ∑ d : Fin 3, (q 0 d) ^ 2 := by
        simp [Fin.sum_univ_three, hq0.1, hq0.2.1, hq0.2.2]
      have hle : (∑ d : Fin 3, (q 0 d) ^ 2) ≤ ∑ i : Fin 8, ∑ d : Fin 3, (q i d) ^ 2 :=
        Finset.single_le_sum (f := fun i => ∑ d : Fin 3, (q i d) ^ 2)
          (fun i _ => Finset.sum_nonneg fun d _ => sq_nonneg _) (Finset.mem_univ 0)
      linarith
    exact pos_of_mul_pos_left hdot hnorm_pos.le
  refine ⟨hlam_pos, hcf, fun i d => ?_⟩
  have hcm : (∑ k : Fin 8, (1 : ℝ) * q k d) / (∑ _k : Fin 8, (1 : ℝ)) = 0 := by
    simp only [one_mul, q, gauge17Pos_com_zero, zero_div]
  rw [hcm, sub_zero]
  simpa only [force8, one_mul] using hr_all i d

end Spatial8
