import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Contracting
import Spatial8.NewtonianModel8

/-!
# Generic $d$-Dimensional Newton–Banach / Krawczyk Contraction Engine (`Spatial8`)
-/

open scoped BigOperators
open Set

namespace Spatial8

noncomputable def dInvCube (r2 : ℝ) : ℝ :=
  -(3 : ℝ) / 2 * invCube r2 / r2

lemma hasDerivAt_invCube_alt {r2 : ℝ} (h : 0 < r2) :
    HasDerivAt invCube (dInvCube r2) r2 := by
  have hd := Real.hasDerivAt_rpow_const (p := -(3 : ℝ) / 2) (Or.inl h.ne')
  refine hd.congr_deriv ?_
  unfold dInvCube invCube
  have h1 : r2 ^ (-(3 : ℝ) / 2 - 1) = r2 ^ (-(3 : ℝ) / 2) / r2 := by
    rw [Real.rpow_sub h, Real.rpow_one]
  rw [h1]; ring

lemma invCube_lower {r2 lo r_hi : ℝ} (hr : 0 < r2) (hle : r2 ≤ r_hi)
    (hlo : 0 < lo) (hcert : lo ^ 2 * r_hi ^ 3 ≤ 1) : lo ≤ invCube r2 := by
  by_contra hlt; push Not at hlt
  have hic : 0 < invCube r2 := invCube_pos hr
  have hr_hi_pos : 0 < r_hi := lt_of_lt_of_le hr hle
  have hsq : (invCube r2) ^ 2 < lo ^ 2 := by nlinarith
  have hcub : r2 ^ 3 ≤ r_hi ^ 3 := pow_le_pow_left₀ hr.le hle 3
  have hprod : (invCube r2) ^ 2 * r2 ^ 3 < lo ^ 2 * r_hi ^ 3 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hcub (sq_nonneg _)) (mul_lt_mul_of_pos_right hsq (by positivity))
  linarith [invCube_mul_r2_cube hr]

lemma invCube_upper {r2 r_lo hi : ℝ} (hr_lo : 0 < r_lo) (hge : r_lo ≤ r2)
    (hhi : 0 < hi) (hcert : 1 ≤ hi ^ 2 * r_lo ^ 3) : invCube r2 ≤ hi := by
  by_contra hgt; push Not at hgt
  have hr : 0 < r2 := lt_of_lt_of_le hr_lo hge
  have hic : 0 < invCube r2 := invCube_pos hr
  have hsq : hi ^ 2 < (invCube r2) ^ 2 := by nlinarith
  have hcub : r_lo ^ 3 ≤ r2 ^ 3 := pow_le_pow_left₀ hr_lo.le hge 3
  have hprod : hi ^ 2 * r_lo ^ 3 < (invCube r2) ^ 2 * r2 ^ 3 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hcub (sq_nonneg _)) (mul_lt_mul_of_pos_right hsq (by positivity))
  linarith [invCube_mul_r2_cube hr]

lemma dInvCube_bounds {r2 r_lo r_hi ic_lo ic_hi : ℝ}
    (hr_lo : 0 < r_lo) (hge : r_lo ≤ r2) (hle : r2 ≤ r_hi)
    (hic_lo_pos : 0 < ic_lo) (hic_ge : ic_lo ≤ invCube r2) (hic_le : invCube r2 ≤ ic_hi) :
    -(3 : ℝ) / 2 * ic_hi / r_lo ≤ dInvCube r2 ∧ dInvCube r2 ≤ -(3 : ℝ) / 2 * ic_lo / r_hi := by
  have hr : 0 < r2 := lt_of_lt_of_le hr_lo hge
  have hr_hi : 0 < r_hi := lt_of_lt_of_le hr hle
  unfold dInvCube
  constructor
  · have h1 : invCube r2 / r2 ≤ ic_hi / r_lo := by
      rw [div_le_div_iff₀ hr hr_lo]
      have hic_hi_pos : 0 < ic_hi := lt_of_lt_of_le hic_lo_pos (le_trans hic_ge hic_le)
      nlinarith
    rw [mul_div_assoc, mul_div_assoc]; linarith
  · have h1 : ic_lo / r_hi ≤ invCube r2 / r2 := by
      rw [div_le_div_iff₀ hr_hi hr]; nlinarith
    rw [mul_div_assoc, mul_div_assoc]; linarith

def closedBox {d : ℕ} (x0 : Fin d → ℝ) (δ : ℝ) : Set (Fin d → ℝ) :=
  {x | ∀ i : Fin d, |x i - x0 i| ≤ δ}

lemma closedBox_isClosed {d : ℕ} (x0 : Fin d → ℝ) (δ : ℝ) :
    IsClosed (closedBox x0 δ) := by
  have heq : closedBox x0 δ = ⋂ i : Fin d, {x : Fin d → ℝ | |x i - x0 i| ≤ δ} := by
    ext x; simp [closedBox]
  rw [heq]
  exact isClosed_iInter fun i => isClosed_le ((continuous_apply i).sub continuous_const).abs continuous_const

lemma closedBox_convex_seg {d : ℕ} {x0 x y : Fin d → ℝ} {δ t : ℝ}
    (hx : x ∈ closedBox x0 δ) (hy : y ∈ closedBox x0 δ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (fun j => x j + t * (y j - x j)) ∈ closedBox x0 δ := by
  intro i
  have hrew : x i + t * (y i - x i) - x0 i = (1 - t) * (x i - x0 i) + t * (y i - x0 i) := by ring
  rw [hrew]
  calc |(1 - t) * (x i - x0 i) + t * (y i - x0 i)|
      ≤ |(1 - t) * (x i - x0 i)| + |t * (y i - x0 i)| := abs_add_le _ _
    _ = (1 - t) * |x i - x0 i| + t * |y i - x0 i| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg ht0]
    _ ≤ (1 - t) * δ + t * δ := by nlinarith [hx i, hy i]
    _ = δ := by ring

lemma abs_sub_le_dist_pi {d : ℕ} (x y : Fin d → ℝ) (i : Fin d) :
    |x i - y i| ≤ dist x y := by
  simpa [Real.dist_eq] using dist_le_pi_dist x y i

lemma dist_pi_le_of_forall {d : ℕ} {x y : Fin d → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ i : Fin d, |x i - y i| ≤ M) : dist x y ≤ M := by
  rw [dist_pi_le_iff hM]; intro i; simpa [Real.dist_eq] using h i

theorem matrix_injective_of_contraction {d : ℕ}
    (A M : Fin d → Fin d → ℝ)
    (hcontr : ∀ i : Fin d,
      ∑ j : Fin d, |(if i = j then (1 : ℝ) else 0) - ∑ k : Fin d, A i k * M k j| ≤ 1 / 2)
    (v : Fin d → ℝ) (hMv : ∀ k : Fin d, ∑ j : Fin d, M k j * v j = 0) :
    v = 0 := by
  have hv_le : ∀ i : Fin d, |v i| ≤ (1 / 2 : ℝ) * dist v 0 := by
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
      _ ≤ (1 / 2 : ℝ) * dist v 0 := mul_le_mul_of_nonneg_right (hcontr i) dist_nonneg
  have hdist : dist v 0 ≤ (1 / 2 : ℝ) * dist v 0 := by
    apply dist_pi_le_of_forall (by positivity); intro i; simpa using hv_le i
  exact dist_eq_zero.mp (le_antisymm (by linarith) dist_nonneg)

theorem banach_krawczyk_fin {d : ℕ}
    (F : (Fin d → ℝ) → (Fin d → ℝ))
    (J : (Fin d → ℝ) → Fin d → Fin d → ℝ)
    (x0 : Fin d → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (A B0 : Fin d → Fin d → ℝ)
    (hderiv : ∀ x ∈ closedBox x0 δ, ∀ y ∈ closedBox x0 δ, ∀ i : Fin d, ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s => F (fun j => x j + s * (y j - x j)) i)
        (∑ j : Fin d, J (fun j => x j + t * (y j - x j)) i j * (y j - x j)) t)
    (hcenter : ∀ i : Fin d, |∑ k : Fin d, A i k * F x0 k| ≤ δ / 2)
    (hcontr : ∀ x ∈ closedBox x0 δ, ∀ i : Fin d,
      ∑ j : Fin d, |(if i = j then (1 : ℝ) else 0) - ∑ k : Fin d, A i k * J x k j| ≤ 1 / 2)
    (hinv : ∀ i : Fin d,
      ∑ j : Fin d, |(if i = j then (1 : ℝ) else 0) - ∑ k : Fin d, B0 i k * A k j| ≤ 1 / 2) :
    ∃ x ∈ closedBox x0 δ, F x = 0 ∧ (∀ v : Fin d → ℝ, (∀ k : Fin d, ∑ j : Fin d, J x k j * v j = 0) → v = 0) := by
  let T : (Fin d → ℝ) → (Fin d → ℝ) := fun x i => x i - ∑ k : Fin d, A i k * F x k
  have hlip : ∀ x ∈ closedBox x0 δ, ∀ y ∈ closedBox x0 δ, dist (T y) (T x) ≤ (1 / 2 : ℝ) * dist y x := by
    intro x hx y hy
    apply dist_pi_le_of_forall (by positivity); intro i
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
          (∑ k : Fin d, A i k * ∑ j : Fin d, J (fun l => x l + t * (y l - x l)) k j * (y j - x j)) t :=
        HasDerivAt.fun_sum fun k _ => (hderiv x hx y hy k t ht).const_mul (A i k)
      refine (hlin.sub hsum).congr_deriv ?_
      have h1 : y i - x i = ∑ j : Fin d, (if i = j then (1 : ℝ) else 0) * (y j - x j) := by simp
      have h2 : ∑ k : Fin d, A i k * ∑ j : Fin d, J (fun l => x l + t * (y l - x l)) k j * (y j - x j) =
          ∑ j : Fin d, (∑ k : Fin d, A i k * J (fun l => x l + t * (y l - x l)) k j) * (y j - x j) := by
        simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]
      rw [h1, h2, ← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro j _; ring
    have hg_bound : ∀ t ∈ Icc (0 : ℝ) 1, ‖deriv g t‖ ≤ (1 / 2 : ℝ) * dist y x := by
      intro t ht
      rw [(hg_deriv t ht).deriv, Real.norm_eq_abs]
      have hpt : (fun l => x l + t * (y l - x l)) ∈ closedBox x0 δ := closedBox_convex_seg hx hy ht.1 ht.2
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
        _ ≤ (1 / 2 : ℝ) * dist y x := mul_le_mul_of_nonneg_right (hcontr _ hpt i) dist_nonneg
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun t ht => (hg_deriv t ht).differentiableAt)
      hg_bound (convex_Icc (0 : ℝ) 1) (by norm_num : (0 : ℝ) ∈ Icc (0 : ℝ) 1) (by norm_num : (1 : ℝ) ∈ Icc (0 : ℝ) 1)
    rw [hg1, hg0, Real.norm_eq_abs, sub_zero, Real.norm_eq_abs, abs_one, mul_one] at hmvt
    exact hmvt
  have hx0_mem : x0 ∈ closedBox x0 δ := fun i => by simp [hδ.le]
  have hself : ∀ x ∈ closedBox x0 δ, T x ∈ closedBox x0 δ := by
    intro x hx i
    have h1 : |T x i - T x0 i| ≤ (1 / 2 : ℝ) * dist x x0 :=
      le_trans (abs_sub_le_dist_pi (T x) (T x0) i) (hlip x0 hx0_mem x hx)
    have hdx : dist x x0 ≤ δ := dist_pi_le_of_forall hδ.le hx
    have h2 : |T x0 i - x0 i| ≤ δ / 2 := by
      have : T x0 i - x0 i = -(∑ k : Fin d, A i k * F x0 k) := by simp [T]
      rw [this, abs_neg]; exact hcenter i
    have htri : |T x i - x0 i| ≤ |T x i - T x0 i| + |T x0 i - x0 i| := by
      have : T x i - x0 i = (T x i - T x0 i) + (T x0 i - x0 i) := by ring
      rw [this]; exact abs_add_le _ _
    linarith
  let BType := {x : Fin d → ℝ // x ∈ closedBox x0 δ}
  have _ : CompleteSpace BType := (closedBox_isClosed x0 δ).completeSpace_coe
  let Tsub : BType → BType := fun x => ⟨T x.1, hself x.1 x.2⟩
  have hcontract : ContractingWith ⟨(1 / 2 : ℝ), by norm_num⟩ Tsub := by
    refine ⟨NNReal.coe_lt_coe.mp (show ((1 / 2 : ℝ) < 1) by norm_num), ?_⟩
    apply LipschitzWith.of_dist_le_mul; intro x y; exact hlip y.1 y.2 x.1 x.2
  have hfin : edist (⟨x0, hx0_mem⟩ : BType) (Tsub ⟨x0, hx0_mem⟩) ≠ ⊤ := edist_ne_top _ _
  rcases hcontract.exists_fixedPoint ⟨x0, hx0_mem⟩ hfin with ⟨⟨xstar, hxstar_mem⟩, hfix, _, _⟩
  have hAF : ∀ i : Fin d, ∑ k : Fin d, A i k * F xstar k = 0 := by
    intro i; have hi : T xstar i = xstar i := congrFun (congrArg Subtype.val hfix) i
    dsimp [T] at hi; linarith
  exact ⟨xstar, hxstar_mem, matrix_injective_of_contraction B0 A hinv (F xstar) hAF,
    matrix_injective_of_contraction A (J xstar) (hcontr xstar hxstar_mem)⟩

end Spatial8
