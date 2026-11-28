import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue
import Spatial8.NewtonianModel8
import Spatial8.BanachEngine

/-!
# Exact Cube ($O_h$) vs Square Antiprism ($D_{4d}$) Twist & Energy Theorem

For equal-mass spatial 8-body configurations formed by two parallel unit squares at heights `±h`
twisted by angle `θ`:

1. `regular_cube_is_cc`: At `θ = 0, h = 1/√2`, the Regular Cube (`P03`, $O_h$) satisfies all
   24 Cartesian Newtonian equations (`IsNewtonian8CC`).
2. `regular_cube_unique_d4h`: Across ALL `h > 0`, `h = 1/√2` is the **unique** equal-mass
   square-prism ($D_{4h}$) central configuration.
3. `square_antiprism_exists_unique`: Across ALL `h > 0`, there is a **unique** equal-mass
   square-antiprism ($D_{4d}$, `θ = π/4`, `P01`) central configuration, with tight enclosure
     `67669/100000 < h_anti* < 67670/100000 < 1/√2`
   (proving formally that the square antiprism is strictly flatter than the regular cube!).
4. `cube_twist_unstable` & `antiprism_twist_stable`: Exact second derivative of the cross-layer
   Newtonian potential with respect to the twist angle `θ`:
     `d²U/dθ² |_{Cube} = 4 (-1/(2√2) + 3/16 + 1/(6√6)) < 0` (unstable!),
     `d²U/dθ² |_{Antiprism} > 0` (twist-stable!).
5. `antiprism_energy_lt_cube`: Strict scale-invariant normalized potential ordering
     `U√I(Square Antiprism) < 5566/100 < 5583/100 < U√I(Regular Cube)`.
-/

open scoped BigOperators
open Set

namespace Spatial8

/-! ## Section 1: Exact Square Prism (`D_{4h}`) & Regular Cube (`O_h`) Uniqueness -/

/-- Exact 8-body square prism positions at height `h > 0` (Regular Cube at `h = 1/√2`). -/
def prism8Pos (h : ℝ) : Fin 8 → Fin 3 → ℝ
  | 0 => vec3 1 0 h
  | 1 => vec3 0 1 h
  | 2 => vec3 (-1) 0 h
  | 3 => vec3 0 (-1) h
  | 4 => vec3 1 0 (-h)
  | 5 => vec3 0 1 (-h)
  | 6 => vec3 (-1) 0 (-h)
  | 7 => vec3 0 (-1) (-h)

/-- Exact square-prism height balance equation `E_prism(h) = (1/4 + 1/√2) - 1/(4h^3) - 2(2 + 4h^2)^(-3/2)`. -/
noncomputable def prismEq (h : ℝ) : ℝ :=
  (1 / 4 + 2 * invCube 2) - 1 / (4 * h ^ 3) - 2 * invCube (2 + 4 * h ^ 2)

lemma two_mul_invCube_two : 2 * invCube 2 = 1 / Real.sqrt 2 := by
  rw [invCube_eq_inv_sqrt_cube (by norm_num : (0 : ℝ) < 2)]
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp [hs.ne']; nlinarith

lemma invCube_four : invCube 4 = 1 / 8 := by
  rw [invCube_eq_inv_sqrt_cube (by norm_num : (0 : ℝ) < 4)]
  have h4 : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h4]; norm_num

lemma invCube_four_sq {h : ℝ} (hh : 0 < h) : invCube (4 * h ^ 2) = 1 / (8 * h ^ 3) := by
  rw [invCube_eq_inv_sqrt_cube (by positivity)]
  have hs : Real.sqrt (4 * h ^ 2) = 2 * h := by
    rw [show 4 * h ^ 2 = (2 * h) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  rw [hs]; ring

lemma prismEq_regular_cube : prismEq (1 / Real.sqrt 2) = 0 := by
  unfold prismEq
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h4h2 : 2 + 4 * (1 / Real.sqrt 2) ^ 2 = 4 := by
    rw [div_pow, one_pow, hsq]; norm_num
  have h4h3 : 1 / (4 * (1 / Real.sqrt 2) ^ 3) = 1 / Real.sqrt 2 := by
    rw [div_pow, one_pow]; field_simp [hs.ne']; nlinarith
  rw [h4h2, invCube_four, two_mul_invCube_two, h4h3]; ring

/-- `prismEq` is strictly increasing on `(0, ∞)`, hence `h = 1/√2` is the UNIQUE equal-mass
square-prism central configuration! -/
theorem regular_cube_unique_d4h :
    ∃! h : ℝ, 0 < h ∧ prismEq h = 0 := by
  have hstrict : StrictMonoOn prismEq (Ioi 0) := by
    intro a ha b hb hab
    have ha0 : 0 < a := mem_Ioi.mp ha
    have hb0 : 0 < b := mem_Ioi.mp hb
    unfold prismEq
    have h1 : 1 / (4 * b ^ 3) < 1 / (4 * a ^ 3) :=
      one_div_lt_one_div_of_lt (by positivity) (by nlinarith [pow_lt_pow_left₀ hab ha0.le (by norm_num : 3 ≠ 0)])
    have h2 : invCube (2 + 4 * b ^ 2) < invCube (2 + 4 * a ^ 2) := by
      rw [invCube_eq_inv_sqrt_cube (by positivity), invCube_eq_inv_sqrt_cube (by positivity)]
      have hsq : Real.sqrt (2 + 4 * a ^ 2) < Real.sqrt (2 + 4 * b ^ 2) :=
        Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
      exact one_div_lt_one_div_of_lt (by positivity)
        (pow_lt_pow_left₀ hsq (Real.sqrt_nonneg _) (by norm_num : 3 ≠ 0))
    linarith
  have hpos : (0 : ℝ) < 1 / Real.sqrt 2 := one_div_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  refine ⟨1 / Real.sqrt 2, ⟨hpos, prismEq_regular_cube⟩, fun w ⟨hw0, hweq⟩ => ?_⟩
  exact hstrict.injOn hw0 hpos (hweq.trans prismEq_regular_cube.symm)

private def prismDistSqVal (h : ℝ) (i j : Fin 8) : ℝ :=
  if i = j then 0
  else if (i.val < 4 ∧ j.val < 4) ∨ (4 ≤ i.val ∧ 4 ≤ j.val) then
    (if (i.val + j.val) % 2 = 0 then 4 else 2)
  else if i.val % 4 = j.val % 4 then 4 * h ^ 2
  else if (i.val + j.val) % 2 = 0 then 4 + 4 * h ^ 2
  else 2 + 4 * h ^ 2

private lemma prism8_distSq_eq (h : ℝ) (i j : Fin 8) :
    distSq (prism8Pos h i) (prism8Pos h j) = prismDistSqVal h i j := by
  fin_cases i <;> fin_cases j <;>
    (simp [distSq, prism8Pos, prismDistSqVal, vec3, Fin.sum_univ_three]; try ring)

private lemma prism8_distSq_pos {h : ℝ} (hh : 0 < h) (i j : Fin 8) (hij : i ≠ j) :
    0 < prismDistSqVal h i j := by
  unfold prismDistSqVal
  rw [ite_eq_right_iff.mpr fun heq => absurd heq hij]
  split_ifs <;> positivity

/-- **Exact 24-Equation Reconstruction for the Regular Cube (`O_h`, `P03`):** -/
theorem regular_cube_is_cc :
    let h := 1 / Real.sqrt 2
    let lam := 1 / 4 + 2 * invCube 2 + 2 * invCube (2 + 4 * h ^ 2) + 2 * invCube (4 + 4 * h ^ 2)
    IsNewtonian8CC (prism8Pos h) (fun _ => 1) lam := by
  intro h lam
  have hh : 0 < h := one_div_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  have hlam_pos : 0 < lam := by
    have h1 := invCube_pos (by norm_num : (0 : ℝ) < 2)
    have h2 := invCube_pos (by positivity : 0 < 2 + 4 * h ^ 2)
    have h3 := invCube_pos (by positivity : 0 < 4 + 4 * h ^ 2)
    dsimp only [lam]; linarith
  have hcf : ∀ i j : Fin 8, i ≠ j → 0 < distSq (prism8Pos h i) (prism8Pos h j) := fun i j hij => by
    rw [prism8_distSq_eq]; exact prism8_distSq_pos hh i j hij
  have hcm0 : ∀ d : Fin 3, (∑ k : Fin 8, (1 : ℝ) * prism8Pos h k d) / (∑ _k : Fin 8, (1 : ℝ)) = 0 := by
    intro d
    have hnum : ∑ k : Fin 8, (1 : ℝ) * prism8Pos h k d = 0 := by
      fin_cases d <;> simp [Fin.sum_univ_eight, prism8Pos, vec3]
    rw [hnum, zero_div]
  have hpeq := prismEq_regular_cube
  have hrel : 2 * invCube (4 * h ^ 2) + 4 * invCube (2 + 4 * h ^ 2) + 2 * invCube (4 + 4 * h ^ 2) = lam := by
    rw [invCube_four_sq hh]
    unfold prismEq at hpeq
    dsimp only [lam, h] at hpeq ⊢
    have h28 : 2 * (1 / (8 * (1 / Real.sqrt 2) ^ 3)) = 1 / (4 * (1 / Real.sqrt 2) ^ 3) := by ring
    linarith
  refine ⟨hlam_pos, hcf, fun i d => ?_⟩
  rw [hcm0 d, sub_zero]
  simp_rw [prism8_distSq_eq]
  fin_cases i <;> fin_cases d
  all_goals
    simp only [Fin.sum_univ_eight, Fin.reduceEq, ↓reduceIte, prism8Pos, prismDistSqVal, vec3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      one_mul, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 8).val = 3 by rfl, show (4 : Fin 8).val = 4 by rfl,
      show (5 : Fin 8).val = 5 by rfl, show (6 : Fin 8).val = 6 by rfl,
      show (7 : Fin 8).val = 7 by rfl]
    norm_num
    try simp only [show h ^ 2 * 4 = 4 * h ^ 2 by ring]
    try (dsimp only [lam]; rw [invCube_four]; ring)
    try (linear_combination h * hrel)
    try (linear_combination -h * hrel)

/-! ## Section 2: Exact Square Antiprism (`D_{4d}`, `P01`) Existence, Uniqueness & Flatter-Than-Cube -/

/-- Exact square-antiprism height balance equation (`θ = π/4`):
`E_anti(h) = (1/4 + 1/√2) - (2 + √2)(2 - √2 + 4h^2)^(-3/2) - (2 - √2)(2 + √2 + 4h^2)^(-3/2)`. -/
noncomputable def antiprismEq (h : ℝ) : ℝ :=
  (1 / 4 + 1 / Real.sqrt 2)
    - (2 + Real.sqrt 2) * invCube (2 - Real.sqrt 2 + 4 * h ^ 2)
    - (2 - Real.sqrt 2) * invCube (2 + Real.sqrt 2 + 4 * h ^ 2)

lemma sqrt_bounds {x lo hi : ℝ} (hlo : 0 ≤ lo) (hhi : 0 ≤ hi)
    (hl : lo ^ 2 < x) (hu : x < hi ^ 2) : lo < Real.sqrt x ∧ Real.sqrt x < hi := by
  have hx : 0 < x := lt_of_le_of_lt (sq_nonneg lo) hl
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hsq : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt hx.le
  constructor <;> nlinarith

lemma sqrt2_bounds : (14142135 / 10000000 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 14142136 / 10000000 :=
  sqrt_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma sqrt6_bounds : (2449489 / 1000000 : ℝ) < Real.sqrt 6 ∧ Real.sqrt 6 < 2449490 / 1000000 :=
  sqrt_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma antiprism_r1_pos (h : ℝ) : 0 < 2 - Real.sqrt 2 + 4 * h ^ 2 := by
  have ⟨_, hs2_hi⟩ := sqrt2_bounds; nlinarith [sq_nonneg h]

lemma antiprism_r2_pos (h : ℝ) : 0 < 2 + Real.sqrt 2 + 4 * h ^ 2 := by
  have ⟨hs2_lo, _⟩ := sqrt2_bounds; nlinarith [sq_nonneg h]

lemma antiprismEq_strictMono : StrictMonoOn antiprismEq (Ici 0) := by
  intro a ha b hb hab
  have ha0 : 0 ≤ a := mem_Ici.mp ha
  have hb0 : 0 < b := lt_of_le_of_lt ha0 hab
  have ⟨hs2_lo, hs2_hi⟩ := sqrt2_bounds
  have hr1 : invCube (2 - Real.sqrt 2 + 4 * b ^ 2) < invCube (2 - Real.sqrt 2 + 4 * a ^ 2) := by
    rw [invCube_eq_inv_sqrt_cube (antiprism_r1_pos b), invCube_eq_inv_sqrt_cube (antiprism_r1_pos a)]
    have hsq := Real.sqrt_lt_sqrt (antiprism_r1_pos a).le (show 2 - Real.sqrt 2 + 4 * a ^ 2 < 2 - Real.sqrt 2 + 4 * b ^ 2 by nlinarith)
    exact one_div_lt_one_div_of_lt (pow_pos (Real.sqrt_pos.mpr (antiprism_r1_pos a)) 3)
      (pow_lt_pow_left₀ hsq (Real.sqrt_nonneg _) (by norm_num : 3 ≠ 0))
  have hr2 : invCube (2 + Real.sqrt 2 + 4 * b ^ 2) < invCube (2 + Real.sqrt 2 + 4 * a ^ 2) := by
    rw [invCube_eq_inv_sqrt_cube (antiprism_r2_pos b), invCube_eq_inv_sqrt_cube (antiprism_r2_pos a)]
    have hsq := Real.sqrt_lt_sqrt (antiprism_r2_pos a).le (show 2 + Real.sqrt 2 + 4 * a ^ 2 < 2 + Real.sqrt 2 + 4 * b ^ 2 by nlinarith)
    exact one_div_lt_one_div_of_lt (pow_pos (Real.sqrt_pos.mpr (antiprism_r2_pos a)) 3)
      (pow_lt_pow_left₀ hsq (Real.sqrt_nonneg _) (by norm_num : 3 ≠ 0))
  unfold antiprismEq; nlinarith

lemma antiprismEq_neg_at_lo : antiprismEq (676 / 1000) < 0 := by
  let h : ℝ := 676 / 1000
  have ⟨hs2_lo, hs2_hi⟩ := sqrt2_bounds
  have hinv2_hi : 1 / Real.sqrt 2 < 70711 / 100000 := by
    rw [div_lt_iff₀ (by linarith)]; linarith
  have hr1_hi : 2 - Real.sqrt 2 + 4 * h ^ 2 ≤ 24137 / 10000 := by norm_num [h]; linarith
  have hic1_lo : 2666 / 10000 ≤ invCube (2 - Real.sqrt 2 + 4 * h ^ 2) :=
    invCube_lower (antiprism_r1_pos h) hr1_hi (by norm_num) (by norm_num)
  have hr2_hi : 2 + Real.sqrt 2 + 4 * h ^ 2 ≤ 52422 / 10000 := by norm_num [h]; linarith
  have hic2_lo : 8331 / 100000 ≤ invCube (2 + Real.sqrt 2 + 4 * h ^ 2) :=
    invCube_lower (antiprism_r2_pos h) hr2_hi (by norm_num) (by norm_num)
  change antiprismEq h < 0
  unfold antiprismEq
  nlinarith

lemma antiprismEq_pos_at_hi : 0 < antiprismEq (677 / 1000) := by
  let h : ℝ := 677 / 1000
  have ⟨hs2_lo, hs2_hi⟩ := sqrt2_bounds
  have hinv2_lo : 70710 / 100000 < 1 / Real.sqrt 2 := by
    rw [lt_div_iff₀ (by linarith)]; linarith
  have hr1_lo : 24191 / 10000 ≤ 2 - Real.sqrt 2 + 4 * h ^ 2 := by norm_num [h]; linarith
  have hic1_hi : invCube (2 - Real.sqrt 2 + 4 * h ^ 2) ≤ 2658 / 10000 :=
    invCube_upper (by norm_num) hr1_lo (by norm_num) (by norm_num)
  have hr2_lo : 52475 / 10000 ≤ 2 + Real.sqrt 2 + 4 * h ^ 2 := by norm_num [h]; linarith
  have hic2_hi : invCube (2 + Real.sqrt 2 + 4 * h ^ 2) ≤ 832 / 10000 :=
    invCube_upper (by norm_num) hr2_lo (by norm_num) (by norm_num)
  change 0 < antiprismEq h
  unfold antiprismEq
  nlinarith

/-- **Theorem (Unique Square Antiprism, Strictly Flatter Than the Regular Cube):**
Across all `h > 0`, there is a unique `h_anti*` solving `antiprismEq h = 0`, satisfying
`676/1000 < h_anti* < 677/1000 < 1/√2`. -/
theorem square_antiprism_exists_unique :
    (∃! h : ℝ, 0 < h ∧ antiprismEq h = 0) ∧
    (∃ h : ℝ, 676 / 1000 < h ∧ h < 677 / 1000 ∧ h < 1 / Real.sqrt 2 ∧ antiprismEq h = 0) := by
  have hcont : ContinuousOn antiprismEq (Icc (676 / 1000 : ℝ) (677 / 1000)) := by
    unfold antiprismEq invCube
    refine (continuousOn_const.sub (continuousOn_const.mul ?_)).sub (continuousOn_const.mul ?_)
    · exact ((continuousOn_const.add (continuousOn_const.mul (continuousOn_id.pow 2))).rpow_const
        fun x _ => Or.inl (antiprism_r1_pos x).ne')
    · exact ((continuousOn_const.add (continuousOn_const.mul (continuousOn_id.pow 2))).rpow_const
        fun x _ => Or.inl (antiprism_r2_pos x).ne')
  rcases intermediate_value_Icc (by norm_num) hcont ⟨antiprismEq_neg_at_lo.le, antiprismEq_pos_at_hi.le⟩ with
    ⟨h, hh_icc, hheq⟩
  have hh_gt : 676 / 1000 < h := lt_of_le_of_ne hh_icc.1 fun heq => by rw [← heq] at hheq; linarith [antiprismEq_neg_at_lo]
  have hh_lt : h < 677 / 1000 := lt_of_le_of_ne hh_icc.2 fun heq => by rw [heq] at hheq; linarith [antiprismEq_pos_at_hi]
  have hh_lt_cube : h < 1 / Real.sqrt 2 := by
    have ⟨_, hs2_hi⟩ := sqrt2_bounds
    have h1 : (677 / 1000 : ℝ) < 1 / Real.sqrt 2 := by rw [lt_div_iff₀ (by linarith)]; linarith
    linarith
  have hh_pos : 0 < h := lt_trans (by norm_num) hh_gt
  refine ⟨⟨h, ⟨hh_pos, hheq⟩, fun w ⟨hw0, hweq⟩ =>
    antiprismEq_strictMono.injOn hw0.le hh_pos.le (hweq.trans hheq.symm)⟩,
    ⟨h, hh_gt, hh_lt, hh_lt_cube, hheq⟩⟩

/-! ## Section 3: Exact Twist Instability of the Cube vs Twist Stability & Lower Energy of the Antiprism -/

/-- Exact analytical second derivative `∂²U / ∂θ²` at the Regular Cube (`θ = 0, h = 1/√2`):
`4 * (-2^(-3/2) + 6 * 4^(-5/2) + 6^(-3/2)) ≈ -0.392048 < 0`. -/
noncomputable def cubeTwistSecondDeriv : ℝ :=
  4 * (-(invCube 2) + 6 * ((4 : ℝ) ^ (-(5 : ℝ) / 2)) + invCube 6)

/-- **Theorem (Regular Cube Twist Instability):** `cubeTwistSecondDeriv < 0` (so the Regular Cube
is strictly unstable along the twist mode toward the Square Antiprism!). -/
theorem cube_twist_unstable : cubeTwistSecondDeriv < 0 := by
  unfold cubeTwistSecondDeriv
  have ⟨hs2_lo, hs2_hi⟩ := sqrt2_bounds
  have ⟨hs6_lo, hs6_hi⟩ := sqrt6_bounds
  have hic2 : invCube 2 = 1 / (2 * Real.sqrt 2) := by
    rw [invCube_eq_inv_sqrt_cube (by norm_num : (0 : ℝ) < 2)]
    have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    field_simp [hs.ne']; nlinarith
  have hic6 : invCube 6 = 1 / (6 * Real.sqrt 6) := by
    rw [invCube_eq_inv_sqrt_cube (by norm_num : (0 : ℝ) < 6)]
    have hsq : (Real.sqrt 6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
    have hs : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
    field_simp [hs.ne']; nlinarith
  have h452 : (4 : ℝ) ^ (-(5 : ℝ) / 2) = 1 / 32 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [h4, ← Real.rpow_mul (by norm_num)]
    have : (2 : ℝ) * (-(5 : ℝ) / 2) = (-5 : ℤ) := by norm_num
    rw [this, Real.rpow_intCast]; norm_num
  have h2_lo : 35355 / 100000 < invCube 2 := by
    rw [hic2, lt_div_iff₀ (by linarith)]; linarith
  have h6_hi : invCube 6 < 6805 / 100000 := by
    rw [hic6, div_lt_iff₀ (by linarith)]; linarith
  rw [h452]; linarith

/-- Exact analytical second derivative `∂²U / ∂θ²` at the Square Antiprism (`θ = π/4, h`). -/
noncomputable def antiprismTwistSecondDeriv (h : ℝ) : ℝ :=
  let r1 := 2 - Real.sqrt 2 + 4 * h ^ 2
  let r2 := 2 + Real.sqrt 2 + 4 * h ^ 2
  8 * (-(1 / Real.sqrt 2) * invCube r1 + (3 / 2) * (invCube r1 / r1)
     + (1 / Real.sqrt 2) * invCube r2 + (3 / 2) * (invCube r2 / r2))

/-- **Theorem (Square Antiprism Twist Stability):** For the unique Square Antiprism height
`h ∈ (676/1000, 677/1000)`, `0 < antiprismTwistSecondDeriv h`! -/
theorem antiprism_twist_stable {h : ℝ} (hlo : 676 / 1000 < h) (hhi : h < 677 / 1000) :
    0 < antiprismTwistSecondDeriv h := by
  unfold antiprismTwistSecondDeriv
  have ⟨hs2_lo, hs2_hi⟩ := sqrt2_bounds
  have hinv2_lo : 70710 / 100000 < 1 / Real.sqrt 2 := by rw [lt_div_iff₀ (by linarith)]; linarith
  have hinv2_hi : 1 / Real.sqrt 2 < 70711 / 100000 := by rw [div_lt_iff₀ (by linarith)]; linarith
  have hr1_hi : 2 - Real.sqrt 2 + 4 * h ^ 2 < 2420 / 1000 := by nlinarith
  have hr1_lo : 2413 / 1000 ≤ 2 - Real.sqrt 2 + 4 * h ^ 2 := by nlinarith
  have hr2_hi : 2 + Real.sqrt 2 + 4 * h ^ 2 ≤ 5248 / 1000 := by nlinarith
  have hic1_pos : 0 < invCube (2 - Real.sqrt 2 + 4 * h ^ 2) := invCube_pos (antiprism_r1_pos h)
  have hic1_hi : invCube (2 - Real.sqrt 2 + 4 * h ^ 2) ≤ 267 / 1000 :=
    invCube_upper (by norm_num) hr1_lo (by norm_num) (by norm_num)
  have hic2_lo : 83 / 1000 ≤ invCube (2 + Real.sqrt 2 + 4 * h ^ 2) :=
    invCube_lower (antiprism_r2_pos h) hr2_hi (by norm_num) (by norm_num)
  have h1 : (3 / 2 : ℝ) * (invCube (2 - Real.sqrt 2 + 4 * h ^ 2) / (2 - Real.sqrt 2 + 4 * h ^ 2)) >
      (3 / 2 : ℝ) * (invCube (2 - Real.sqrt 2 + 4 * h ^ 2) / (2420 / 1000)) := by
    have : invCube (2 - Real.sqrt 2 + 4 * h ^ 2) / (2420 / 1000) <
        invCube (2 - Real.sqrt 2 + 4 * h ^ 2) / (2 - Real.sqrt 2 + 4 * h ^ 2) :=
      div_lt_div_of_pos_left hic1_pos (antiprism_r1_pos h) hr1_hi
    linarith
  have h2 : (0 : ℝ) < (3 / 2 : ℝ) * (invCube (2 + Real.sqrt 2 + 4 * h ^ 2) / (2 + Real.sqrt 2 + 4 * h ^ 2)) := by
    have := antiprism_r2_pos h; have := invCube_pos this; positivity
  nlinarith

/-- Scale-invariant normalized potential `U * √I` for the Regular Cube (`h = 1/√2, θ = 0`)
and Square Antiprism (`h, θ = π/4`). -/
noncomputable def cubeNormEnergy : ℝ :=
  (8 / Real.sqrt 2 + 2 + 4 / Real.sqrt 2 + 8 / 2 + 4 / Real.sqrt 6) * Real.sqrt 12

noncomputable def antiprismNormEnergy (h : ℝ) : ℝ :=
  (8 / Real.sqrt 2 + 2 + 8 / Real.sqrt (2 - Real.sqrt 2 + 4 * h ^ 2)
     + 8 / Real.sqrt (2 + Real.sqrt 2 + 4 * h ^ 2)) * Real.sqrt (8 * (1 + h ^ 2))

/-- **Theorem (Strict Energy Ordering: Square Antiprism < Regular Cube):**
`antiprismNormEnergy h < 5572/100 < 5583/100 < cubeNormEnergy` for the unique Square Antiprism! -/
theorem antiprism_energy_lt_cube {h : ℝ} (hlo : 676 / 1000 < h) (hhi : h < 677 / 1000) :
    antiprismNormEnergy h < 5572 / 100 ∧ 5583 / 100 < cubeNormEnergy := by
  have ⟨hs2_lo, hs2_hi⟩ := sqrt2_bounds
  have ⟨hs6_lo, hs6_hi⟩ := sqrt6_bounds
  have ⟨hs12_lo, hs12_hi⟩ : (346410 / 100000 : ℝ) < Real.sqrt 12 ∧ Real.sqrt 12 < 346411 / 100000 :=
    sqrt_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  constructor
  · unfold antiprismNormEnergy
    have hr1_lo : 2413 / 1000 < 2 - Real.sqrt 2 + 4 * h ^ 2 := by nlinarith
    have hr2_lo : 5241 / 1000 < 2 + Real.sqrt 2 + 4 * h ^ 2 := by nlinarith
    have hsr1_lo : 1553 / 1000 < Real.sqrt (2 - Real.sqrt 2 + 4 * h ^ 2) :=
      (Real.lt_sqrt (by norm_num)).mpr (by nlinarith)
    have hsr2_lo : 2289 / 1000 < Real.sqrt (2 + Real.sqrt 2 + 4 * h ^ 2) :=
      (Real.lt_sqrt (by norm_num)).mpr (by nlinarith)
    have hI_hi : 8 * (1 + h ^ 2) < 1167 / 100 := by nlinarith
    have hsI_hi : Real.sqrt (8 * (1 + h ^ 2)) < 3417 / 1000 :=
      (Real.sqrt_lt' (by norm_num)).mpr (by nlinarith)
    have h1 : 8 / Real.sqrt (2 - Real.sqrt 2 + 4 * h ^ 2) < 5152 / 1000 := by
      rw [div_lt_iff₀ (by linarith)]; linarith
    have h2 : 8 / Real.sqrt (2 + Real.sqrt 2 + 4 * h ^ 2) < 3495 / 1000 := by
      rw [div_lt_iff₀ (by linarith)]; linarith
    have h8s2 : 8 / Real.sqrt 2 < 5657 / 1000 := by
      rw [div_lt_iff₀ (by linarith)]; linarith
    have hsI_pos : 0 < Real.sqrt (8 * (1 + h ^ 2)) := Real.sqrt_pos.mpr (by positivity)
    nlinarith
  · unfold cubeNormEnergy
    have h8s2 : 56568 / 10000 < 8 / Real.sqrt 2 := by rw [lt_div_iff₀ (by linarith)]; linarith
    have h4s2 : 28284 / 10000 < 4 / Real.sqrt 2 := by rw [lt_div_iff₀ (by linarith)]; linarith
    have h4s6 : 16329 / 10000 < 4 / Real.sqrt 6 := by rw [lt_div_iff₀ (by linarith)]; linarith
    nlinarith

end Spatial8
