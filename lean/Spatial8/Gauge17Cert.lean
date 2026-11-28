import Spatial8.BanachEngine

/-!
# Ultra-Fast Pure-`Int` 17-DOF Certification Engine, `AreSimilar8` Cut Witnesses, and Formal Chirality & Asymmetry Proofs

Provides:
1. `QIvl`: sound rational interval arithmetic with containment check `subIvl` and pure-`Int`
   scaled matrix contraction (zero `Nat.gcd` during all 17×17×17 matrix products!).
2. `gauge17Jac` & `gauge17_hasDerivAt_seg`: exact analytical 17×17 Jacobian of the full-3D
   equal-mass 8-body map `gauge17F` and its directional derivative along any collision-free segment.
3. `Gauge17Cert` & `certify_gauge17_root`: single reusable theorem converting a finite certificate
   (`C.valid = true`, checked purely by `decide +kernel`, zero `native_decide`) into an exact root
   `u ∈ closedBox C.x0 C.δ` satisfying ALL 24 Cartesian Newtonian equations (`IsNewtonian8CC`),
   strict 3D non-coplanarity (`Strictly3D8`), and full 17-dimensional Jacobian nondegeneracy.
4. `not_areSimilar8_of_cut`: exact rational cut-witness theorem proving `¬ AreSimilar8` modulo
   ALL uniform scalings `s > 0`, `O(3)` isometries, translations, and `S_8` body relabelings.
5. `certify_asymmetric_and_chiral_8`: formal proof of **total asymmetry (`IsAsymmetric8`, full
   `O(3)` point group `C_1 = {I}`)** AND **strict chirality (`IsChiral8`)** from pairwise-disjoint
   body-radius-sum intervals `rho8Ivl` (certifies `P27`!).
6. `certify_c2_chiral_8`: formal proof of **strict chirality (`IsChiral8`)** for a `C_2`-symmetric
   polyhedron whose 8 `rho8Ivl` intervals split into 4 disjoint orbit pairs (certifies `P35`!).
-/

open scoped BigOperators
open Set

namespace Spatial8

/-! ## Section 1: Sound Rational Interval Arithmetic (`QIvl`) & Pure-`Int` Matrix Primitives -/

structure QIvl where
  lo : ℚ
  hi : ℚ

def QIvl.Mem (x : ℝ) (I : QIvl) : Prop :=
  (I.lo : ℝ) ≤ x ∧ x ≤ (I.hi : ℝ)

def QIvl.const (q : ℚ) : QIvl := ⟨q, q⟩
def QIvl.add (a b : QIvl) : QIvl := ⟨a.lo + b.lo, a.hi + b.hi⟩
def QIvl.sub (a b : QIvl) : QIvl := ⟨a.lo - b.hi, a.hi - b.lo⟩
def QIvl.neg (a : QIvl) : QIvl := ⟨-a.hi, -a.lo⟩

def QIvl.mul (a b : QIvl) : QIvl :=
  let p1 := a.lo * b.lo
  let p2 := a.lo * b.hi
  let p3 := a.hi * b.lo
  let p4 := a.hi * b.hi
  ⟨min (min p1 p2) (min p3 p4), max (max p1 p2) (max p3 p4)⟩

def QIvl.scale (c : ℚ) (a : QIvl) : QIvl :=
  if 0 ≤ c then ⟨c * a.lo, c * a.hi⟩ else ⟨c * a.hi, c * a.lo⟩

def QIvl.sq (a : QIvl) : QIvl :=
  let lo' := if 0 ≤ a.lo then a.lo * a.lo else if a.hi ≤ 0 then a.hi * a.hi else 0
  ⟨lo', max (a.lo * a.lo) (a.hi * a.hi)⟩

def QIvl.dInvCubeOf (rI icI : QIvl) : QIvl :=
  ⟨-(3 / 2) * icI.hi / rI.lo, -(3 / 2) * icI.lo / rI.hi⟩

def QIvl.subIvl (a b : QIvl) : Bool :=
  decide (b.lo ≤ a.lo) && decide (a.hi ≤ b.hi)

def QIvl.subIntScaled (a : QIvl) (lo hi : ℤ) (D : ℕ) : Bool :=
  decide ((lo : ℚ) ≤ a.lo * (D : ℚ)) && decide (a.hi * (D : ℚ) ≤ (hi : ℚ))

def QIvl.disjoint (a b : QIvl) : Bool :=
  decide (a.hi < b.lo) || decide (b.hi < a.lo)

def QIvl.sumFin {n : ℕ} (f : Fin n → QIvl) : QIvl :=
  ⟨∑ i : Fin n, (f i).lo, ∑ i : Fin n, (f i).hi⟩

def intScaleLo (a lo hi : ℤ) : ℤ :=
  if 0 ≤ a then a * lo else a * hi

def intScaleHi (a lo hi : ℤ) : ℤ :=
  if 0 ≤ a then a * hi else a * lo

def intAbsMax (lo hi : ℤ) : ℤ :=
  max (-lo) hi

lemma QIvl.mem_const (q : ℚ) : QIvl.Mem (q : ℝ) (QIvl.const q) :=
  ⟨le_rfl, le_rfl⟩

lemma QIvl.Mem.congr {x y : ℝ} {I : QIvl} (hx : I.Mem x) (heq : x = y) : I.Mem y :=
  heq ▸ hx

lemma QIvl.Mem.of_subIvl {x : ℝ} {a b : QIvl} (hx : a.Mem x) (hsub : a.subIvl b = true) :
    b.Mem x := by
  unfold QIvl.subIvl at hsub
  rcases Bool.and_eq_true_iff.mp hsub with ⟨h1, h2⟩
  have hlo : (b.lo : ℝ) ≤ (a.lo : ℝ) := by exact_mod_cast of_decide_eq_true h1
  have hhi : (a.hi : ℝ) ≤ (b.hi : ℝ) := by exact_mod_cast of_decide_eq_true h2
  exact ⟨le_trans hlo hx.1, le_trans hx.2 hhi⟩

lemma QIvl.Mem.of_subIntScaled {x : ℝ} {a : QIvl} {lo hi : ℤ} {D : ℕ}
    (hD : 0 < D) (hx : a.Mem x) (hsub : a.subIntScaled lo hi D = true) :
    (lo : ℝ) ≤ x * (D : ℝ) ∧ x * (D : ℝ) ≤ (hi : ℝ) := by
  unfold QIvl.subIntScaled at hsub
  rcases Bool.and_eq_true_iff.mp hsub with ⟨h1, h2⟩
  have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hlo : (lo : ℝ) ≤ (a.lo : ℝ) * (D : ℝ) := by exact_mod_cast of_decide_eq_true h1
  have hhi : (a.hi : ℝ) * (D : ℝ) ≤ (hi : ℝ) := by exact_mod_cast of_decide_eq_true h2
  exact ⟨le_trans hlo (mul_le_mul_of_nonneg_right hx.1 hDR.le),
         le_trans (mul_le_mul_of_nonneg_right hx.2 hDR.le) hhi⟩

lemma QIvl.ne_of_disjoint {x y : ℝ} {a b : QIvl}
    (hx : a.Mem x) (hy : b.Mem y) (hdisj : a.disjoint b = true) : x ≠ y := by
  unfold QIvl.disjoint at hdisj
  rcases Bool.or_eq_true_iff.mp hdisj with h1 | h2
  · have hlt : (a.hi : ℝ) < (b.lo : ℝ) := by exact_mod_cast of_decide_eq_true h1
    linarith [hx.2, hy.1]
  · have hlt : (b.hi : ℝ) < (a.lo : ℝ) := by exact_mod_cast of_decide_eq_true h2
    linarith [hx.1, hy.2]

lemma QIvl.Mem.mem_add {x y : ℝ} {a b : QIvl} (hx : a.Mem x) (hy : b.Mem y) :
    (a.add b).Mem (x + y) := by
  simp only [QIvl.Mem, QIvl.add, Rat.cast_add]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

lemma QIvl.Mem.mem_sub {x y : ℝ} {a b : QIvl} (hx : a.Mem x) (hy : b.Mem y) :
    (a.sub b).Mem (x - y) := by
  simp only [QIvl.Mem, QIvl.sub, Rat.cast_sub]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

lemma QIvl.Mem.mem_neg {x : ℝ} {a : QIvl} (hx : a.Mem x) :
    a.neg.Mem (-x) := by
  simp only [QIvl.Mem, QIvl.neg, Rat.cast_neg]; constructor <;> linarith [hx.1, hx.2]

lemma QIvl.Mem.mem_scale {x : ℝ} {a : QIvl} (hx : a.Mem x) (c : ℚ) :
    (a.scale c).Mem ((c : ℝ) * x) := by
  unfold QIvl.scale QIvl.Mem
  split_ifs with hc
  · have hcR : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    simp only [Rat.cast_mul]; constructor <;> nlinarith [hx.1, hx.2]
  · have hcR : (c : ℝ) ≤ 0 := by
      have : c ≤ 0 := le_of_not_ge hc
      exact_mod_cast this
    simp only [Rat.cast_mul]; constructor <;> nlinarith [hx.1, hx.2]

lemma QIvl.Mem.mem_mul {x y : ℝ} {a b : QIvl} (hx : a.Mem x) (hy : b.Mem y) :
    (a.mul b).Mem (x * y) := by
  unfold QIvl.mul QIvl.Mem
  simp only [Rat.cast_min, Rat.cast_max, Rat.cast_mul]
  have hx1 := hx.1; have hx2 := hx.2; have hy1 := hy.1; have hy2 := hy.2
  constructor
  · by_cases hy0 : 0 ≤ y
    · have hlo : (a.lo : ℝ) * y ≤ x * y := mul_le_mul_of_nonneg_right hx1 hy0
      by_cases ha0 : 0 ≤ (a.lo : ℝ)
      · exact le_trans (min_le_of_left_le (min_le_left _ _)) (le_trans (mul_le_mul_of_nonneg_left hy1 ha0) hlo)
      · exact le_trans (min_le_of_left_le (min_le_right _ _)) (le_trans (mul_le_mul_of_nonpos_left hy2 (le_of_not_ge ha0)) hlo)
    · have hlo : (a.hi : ℝ) * y ≤ x * y := mul_le_mul_of_nonpos_right hx2 (le_of_not_ge hy0)
      by_cases ha0 : 0 ≤ (a.hi : ℝ)
      · exact le_trans (min_le_of_right_le (min_le_left _ _)) (le_trans (mul_le_mul_of_nonneg_left hy1 ha0) hlo)
      · exact le_trans (min_le_of_right_le (min_le_right _ _)) (le_trans (mul_le_mul_of_nonpos_left hy2 (le_of_not_ge ha0)) hlo)
  · by_cases hy0 : 0 ≤ y
    · have hhi : x * y ≤ (a.hi : ℝ) * y := mul_le_mul_of_nonneg_right hx2 hy0
      by_cases ha0 : 0 ≤ (a.hi : ℝ)
      · exact le_trans (le_trans hhi (mul_le_mul_of_nonneg_left hy2 ha0)) (le_max_of_le_right (le_max_right _ _))
      · exact le_trans (le_trans hhi (mul_le_mul_of_nonpos_left hy1 (le_of_not_ge ha0))) (le_max_of_le_right (le_max_left _ _))
    · have hhi : x * y ≤ (a.lo : ℝ) * y := mul_le_mul_of_nonpos_right hx1 (le_of_not_ge hy0)
      by_cases ha0 : 0 ≤ (a.lo : ℝ)
      · exact le_trans (le_trans hhi (mul_le_mul_of_nonneg_left hy2 ha0)) (le_max_of_le_left (le_max_right _ _))
      · exact le_trans (le_trans hhi (mul_le_mul_of_nonpos_left hy1 (le_of_not_ge ha0))) (le_max_of_le_left (le_max_left _ _))

lemma QIvl.Mem.mem_sq {x : ℝ} {a : QIvl} (hx : a.Mem x) :
    a.sq.Mem (x ^ 2) := by
  unfold QIvl.sq QIvl.Mem
  have hx1 := hx.1; have hx2 := hx.2
  constructor
  · split_ifs with h1 h2
    · have h1R : (0 : ℝ) ≤ (a.lo : ℝ) := by exact_mod_cast h1
      simp only [Rat.cast_mul]; nlinarith
    · have h2R : (a.hi : ℝ) ≤ 0 := by exact_mod_cast h2
      simp only [Rat.cast_mul]; nlinarith
    · simp only [Rat.cast_zero]; exact sq_nonneg x
  · simp only [Rat.cast_max, Rat.cast_mul]
    by_cases hx0 : 0 ≤ x
    · exact le_trans (by nlinarith) (le_max_right _ _)
    · exact le_trans (by nlinarith) (le_max_left _ _)

lemma QIvl.mem_sumFin {n : ℕ} {fR : Fin n → ℝ} {fI : Fin n → QIvl}
    (hf : ∀ i : Fin n, (fI i).Mem (fR i)) :
    (QIvl.sumFin fI).Mem (∑ i : Fin n, fR i) := by
  unfold QIvl.sumFin QIvl.Mem
  simp only [Rat.cast_sum]
  exact ⟨Finset.sum_le_sum fun i _ => (hf i).1, Finset.sum_le_sum fun i _ => (hf i).2⟩

lemma QIvl.mem_invCube {r2 : ℝ} {rI icI : QIvl} (hr : rI.Mem r2)
    (hr_pos : 0 < rI.lo) (hic_pos : 0 < icI.lo) (hic_hi_pos : 0 < icI.hi)
    (hlo : icI.lo ^ 2 * rI.hi ^ 3 ≤ 1) (hhi : 1 ≤ icI.hi ^ 2 * rI.lo ^ 3) :
    icI.Mem (invCube r2) := by
  have hr_loR : (0 : ℝ) < (rI.lo : ℝ) := by exact_mod_cast hr_pos
  have hr2_pos : 0 < r2 := lt_of_lt_of_le hr_loR hr.1
  have hic_loR : (0 : ℝ) < (icI.lo : ℝ) := by exact_mod_cast hic_pos
  have hic_hiR : (0 : ℝ) < (icI.hi : ℝ) := by exact_mod_cast hic_hi_pos
  have hloR : (icI.lo : ℝ) ^ 2 * (rI.hi : ℝ) ^ 3 ≤ 1 := by exact_mod_cast hlo
  have hhiR : 1 ≤ (icI.hi : ℝ) ^ 2 * (rI.lo : ℝ) ^ 3 := by exact_mod_cast hhi
  exact ⟨invCube_lower hr2_pos hr.2 hic_loR hloR, invCube_upper hr_loR hr.1 hic_hiR hhiR⟩

lemma QIvl.mem_dInvCube {r2 : ℝ} {rI icI : QIvl} (hr : rI.Mem r2) (hic : icI.Mem (invCube r2))
    (hr_pos : 0 < rI.lo) (hic_pos : 0 < icI.lo) :
    (QIvl.dInvCubeOf rI icI).Mem (dInvCube r2) := by
  have hr_loR : (0 : ℝ) < (rI.lo : ℝ) := by exact_mod_cast hr_pos
  have hic_loR : (0 : ℝ) < (icI.lo : ℝ) := by exact_mod_cast hic_pos
  have hb := dInvCube_bounds hr_loR hr.1 hr.2 hic_loR hic.1 hic.2
  unfold QIvl.dInvCubeOf QIvl.Mem
  simp only [Rat.cast_div, Rat.cast_mul, Rat.cast_neg, Rat.cast_ofNat]
  simpa [neg_div] using hb

lemma QIvl.ne_zero_of_pos_or_neg {x : ℝ} {I : QIvl} (hx : I.Mem x)
    (h : decide (0 < I.lo) || decide (I.hi < 0) = true) : x ≠ 0 := by
  rcases Bool.or_eq_true_iff.mp h with h1 | h2
  · have hlo : (0 : ℝ) < (I.lo : ℝ) := by exact_mod_cast of_decide_eq_true h1
    linarith [hx.1]
  · have hhi : (I.hi : ℝ) < 0 := by exact_mod_cast of_decide_eq_true h2
    linarith [hx.2]

lemma intScale_bounds {x : ℝ} {a lo hi : ℤ} (hlo : (lo : ℝ) ≤ x) (hhi : x ≤ (hi : ℝ)) :
    (intScaleLo a lo hi : ℝ) ≤ (a : ℝ) * x ∧ (a : ℝ) * x ≤ (intScaleHi a lo hi : ℝ) := by
  unfold intScaleLo intScaleHi
  split_ifs with ha
  · have haR : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    simp only [Int.cast_mul]; constructor <;> nlinarith
  · have haR : (a : ℝ) ≤ 0 := by
      have : a ≤ 0 := le_of_not_ge ha
      exact_mod_cast this
    simp only [Int.cast_mul]; constructor <;> nlinarith

lemma abs_le_intAbsMax {x : ℝ} {lo hi : ℤ} (hlo : (lo : ℝ) ≤ x) (hhi : x ≤ (hi : ℝ)) :
    |x| ≤ (intAbsMax lo hi : ℝ) := by
  unfold intAbsMax
  simp only [Int.cast_max, Int.cast_neg]
  rw [abs_le]
  exact ⟨by have : -((lo : ℝ)) ≤ max (-(lo : ℝ)) (hi : ℝ) := le_max_left _ _; linarith,
         le_trans hhi (le_max_right _ _)⟩

/-! ## Section 2: Affine Coordinate Coefficients & Exact 17×17 Analytical Jacobian `gauge17Jac` -/

/-- Exact linear sensitivity `∂(gauge17Pos u i d) / ∂(u k) ∈ {-1, 0, 1}`. -/
def posCoeff (i : Fin 8) (d : Fin 3) (k : Fin 17) : ℚ :=
  if i = 0 then 0
  else if i = 7 then (if (gauge17Var k).2 = d then -1 else 0)
  else if gauge17Var k = (i, d) then 1 else 0

/-- Constant offset of `gauge17Pos u i d`. -/
def posConst (i : Fin 8) (d : Fin 3) : ℚ :=
  if d = 0 then (if i = 0 then 1 else if i = 7 then -1 else 0) else 0

lemma gauge17Pos_eq_affine (u : Fin 17 → ℝ) (i : Fin 8) (d : Fin 3) :
    gauge17Pos u i d = (posConst i d : ℝ) + ∑ k : Fin 17, (posCoeff i d k : ℝ) * u k := by
  fin_cases i <;> fin_cases d <;>
    simp [gauge17Pos, vec3, posConst, posCoeff, gauge17Var, Fin.sum_univ_succ] <;> ring

def diffCoeff (i j : Fin 8) (d : Fin 3) (k : Fin 17) : ℚ :=
  posCoeff i d k - posCoeff j d k

noncomputable def dForce8 (q : Fin 8 → Fin 3 → ℝ) (i : Fin 8) (d : Fin 3) (k : Fin 17) : ℝ :=
  ∑ j : Fin 8, if j = i then 0 else
    (diffCoeff i j d k : ℝ) * invCube (distSq (q i) (q j))
    + (q i d - q j d) * dInvCube (distSq (q i) (q j)) *
        (2 * ∑ c : Fin 3, (q i c - q j c) * (diffCoeff i j c k : ℝ))

noncomputable def gauge17Jac (u : Fin 17 → ℝ) (r k : Fin 17) : ℝ :=
  let q := gauge17Pos u
  let bd := gauge17Var r
  dForce8 q bd.1 bd.2 k - dForce8 q 0 0 k * q bd.1 bd.2 - gauge17Lam u * (posCoeff bd.1 bd.2 k : ℝ)

lemma hasDerivAt_gauge17Pos_seg (x y : Fin 17 → ℝ) (t : ℝ) (i : Fin 8) (d : Fin 3) :
    HasDerivAt (fun s => gauge17Pos (fun l => x l + s * (y l - x l)) i d)
      (∑ k : Fin 17, (posCoeff i d k : ℝ) * (y k - x k)) t := by
  have hfun : (fun s => gauge17Pos (fun l => x l + s * (y l - x l)) i d) =
      fun s => (posConst i d : ℝ) + ∑ k : Fin 17, (posCoeff i d k : ℝ) * (x k + s * (y k - x k)) := by
    ext s; exact gauge17Pos_eq_affine _ i d
  rw [hfun]
  have hsum : HasDerivAt (fun s => ∑ k : Fin 17, (posCoeff i d k : ℝ) * (x k + s * (y k - x k)))
      (∑ k : Fin 17, (posCoeff i d k : ℝ) * (y k - x k)) t := by
    refine HasDerivAt.fun_sum fun k _ => ?_
    have hl : HasDerivAt (fun s : ℝ => x k + s * (y k - x k)) (y k - x k) t := by
      simpa using ((hasDerivAt_id t).mul_const (y k - x k)).const_add (x k)
    exact hl.const_mul (posCoeff i d k : ℝ)
  exact hsum.const_add (posConst i d : ℝ)

lemma hasDerivAt_gauge17Diff_seg (x y : Fin 17 → ℝ) (t : ℝ) (i j : Fin 8) (d : Fin 3) :
    HasDerivAt (fun s => gauge17Pos (fun l => x l + s * (y l - x l)) i d -
                         gauge17Pos (fun l => x l + s * (y l - x l)) j d)
      (∑ k : Fin 17, (diffCoeff i j d k : ℝ) * (y k - x k)) t := by
  have hsub := (hasDerivAt_gauge17Pos_seg x y t i d).sub (hasDerivAt_gauge17Pos_seg x y t j d)
  refine hsub.congr_deriv ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => by unfold diffCoeff; push_cast; ring

lemma hasDerivAt_gauge17DistSq_seg (x y : Fin 17 → ℝ) (t : ℝ) (i j : Fin 8) :
    let u := fun l => x l + t * (y l - x l)
    let q := gauge17Pos u
    HasDerivAt (fun s => distSq (gauge17Pos (fun l => x l + s * (y l - x l)) i)
                                (gauge17Pos (fun l => x l + s * (y l - x l)) j))
      (∑ k : Fin 17, (2 * ∑ c : Fin 3, (q i c - q j c) * (diffCoeff i j c k : ℝ)) * (y k - x k)) t := by
  intro u q
  unfold distSq
  have hsum : HasDerivAt (fun s => ∑ c : Fin 3,
      (gauge17Pos (fun l => x l + s * (y l - x l)) i c -
       gauge17Pos (fun l => x l + s * (y l - x l)) j c) ^ 2)
      (∑ c : Fin 3, 2 * (q i c - q j c) * ∑ k : Fin 17, (diffCoeff i j c k : ℝ) * (y k - x k)) t := by
    refine HasDerivAt.fun_sum fun c _ => ?_
    have hd := (hasDerivAt_gauge17Diff_seg x y t i j c).pow 2
    refine hd.congr_deriv ?_; dsimp only [q, u]; ring
  refine hsum.congr_deriv ?_
  have hrew : ∀ c : Fin 3, 2 * (q i c - q j c) * (∑ k : Fin 17, (diffCoeff i j c k : ℝ) * (y k - x k)) =
      ∑ k : Fin 17, (2 * ((q i c - q j c) * (diffCoeff i j c k : ℝ))) * (y k - x k) := by
    intro c; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
  simp_rw [hrew]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]

lemma hasDerivAt_force8_seg (x y : Fin 17 → ℝ) (t : ℝ)
    (hcf : ∀ i j : Fin 8, i ≠ j →
      0 < distSq (gauge17Pos (fun l => x l + t * (y l - x l)) i)
                 (gauge17Pos (fun l => x l + t * (y l - x l)) j))
    (i : Fin 8) (d : Fin 3) :
    HasDerivAt (fun s => force8 (gauge17Pos (fun l => x l + s * (y l - x l))) i d)
      (∑ k : Fin 17, dForce8 (gauge17Pos (fun l => x l + t * (y l - x l))) i d k * (y k - x k)) t := by
  let u := fun l => x l + t * (y l - x l)
  let q := gauge17Pos u
  unfold force8
  have hsum : HasDerivAt (fun s => ∑ j : Fin 8, if j = i then (0 : ℝ) else
      (gauge17Pos (fun l => x l + s * (y l - x l)) i d -
       gauge17Pos (fun l => x l + s * (y l - x l)) j d) *
      invCube (distSq (gauge17Pos (fun l => x l + s * (y l - x l)) i)
                      (gauge17Pos (fun l => x l + s * (y l - x l)) j)))
      (∑ j : Fin 8, if j = i then (0 : ℝ) else
        (∑ k : Fin 17, (diffCoeff i j d k : ℝ) * (y k - x k)) * invCube (distSq (q i) (q j)) +
        (q i d - q j d) * (dInvCube (distSq (q i) (q j)) *
          ∑ k : Fin 17, (2 * ∑ c : Fin 3, (q i c - q j c) * (diffCoeff i j c k : ℝ)) * (y k - x k))) t := by
    refine HasDerivAt.fun_sum fun j _ => ?_
    by_cases hji : j = i
    · simp only [hji, ↓reduceIte]; exact hasDerivAt_const t (0 : ℝ)
    · simp only [hji, ↓reduceIte]
      have hdiff := hasDerivAt_gauge17Diff_seg x y t i j d
      have hr2 : HasDerivAt (fun s => distSq (gauge17Pos (fun l => x l + s * (y l - x l)) i)
                                             (gauge17Pos (fun l => x l + s * (y l - x l)) j))
          (∑ k : Fin 17, (2 * ∑ c : Fin 3, (q i c - q j c) * (diffCoeff i j c k : ℝ)) * (y k - x k)) t :=
        hasDerivAt_gauge17DistSq_seg x y t i j
      have hic : HasDerivAt (fun s => invCube (distSq (gauge17Pos (fun l => x l + s * (y l - x l)) i)
                                                      (gauge17Pos (fun l => x l + s * (y l - x l)) j)))
          (dInvCube (distSq (q i) (q j)) *
            ∑ k : Fin 17, (2 * ∑ c : Fin 3, (q i c - q j c) * (diffCoeff i j c k : ℝ)) * (y k - x k)) t :=
        HasDerivAt.comp t (hasDerivAt_invCube_alt (hcf i j (Ne.symm hji))) hr2
      exact hdiff.mul hic
  refine hsum.congr_deriv ?_
  unfold dForce8
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hji : j = i
  · simp [hji]
  · simp only [hji, ↓reduceIte]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by dsimp only [q, u]; ring

theorem gauge17_hasDerivAt_seg (x y : Fin 17 → ℝ) (t : ℝ)
    (hcf : ∀ i j : Fin 8, i ≠ j →
      0 < distSq (gauge17Pos (fun l => x l + t * (y l - x l)) i)
                 (gauge17Pos (fun l => x l + t * (y l - x l)) j))
    (r : Fin 17) :
    HasDerivAt (fun s => gauge17F (fun l => x l + s * (y l - x l)) r)
      (∑ k : Fin 17, gauge17Jac (fun l => x l + t * (y l - x l)) r k * (y k - x k)) t := by
  let u := fun l => x l + t * (y l - x l)
  let bd := gauge17Var r
  have hf := hasDerivAt_force8_seg x y t hcf bd.1 bd.2
  have hlam := hasDerivAt_force8_seg x y t hcf 0 0
  have hpos := hasDerivAt_gauge17Pos_seg x y t bd.1 bd.2
  have htot := hf.sub (hlam.mul hpos)
  refine htot.congr_deriv ?_
  unfold gauge17Jac gauge17Lam
  simp only [bd, u]
  have h1 : (∑ k : Fin 17, dForce8 (gauge17Pos u) bd.1 bd.2 k * (y k - x k)) -
      ((∑ k : Fin 17, dForce8 (gauge17Pos u) 0 0 k * (y k - x k)) * gauge17Pos u bd.1 bd.2 +
       force8 (gauge17Pos u) 0 0 * ∑ k : Fin 17, (posCoeff bd.1 bd.2 k : ℝ) * (y k - x k)) =
      ∑ k : Fin 17, (dForce8 (gauge17Pos u) bd.1 bd.2 k -
        dForce8 (gauge17Pos u) 0 0 k * gauge17Pos u bd.1 bd.2 -
        force8 (gauge17Pos u) 0 0 * (posCoeff bd.1 bd.2 k : ℝ)) * (y k - x k) := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  exact h1

/-! ## Section 3: Computable Interval Evaluators for All 28 Pairs, `gauge17F`, `gauge17Jac` -/

def pair28 : Fin 28 → Fin 8 × Fin 8 :=
  ![(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7),
    (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7),
    (2, 3), (2, 4), (2, 5), (2, 6), (2, 7),
    (3, 4), (3, 5), (3, 6), (3, 7),
    (4, 5), (4, 6), (4, 7),
    (5, 6), (5, 7),
    (6, 7)]

def pair28Idx : Fin 8 → Fin 8 → Option (Fin 28)
  | 0, 1 | 1, 0 => some 0
  | 0, 2 | 2, 0 => some 1
  | 0, 3 | 3, 0 => some 2
  | 0, 4 | 4, 0 => some 3
  | 0, 5 | 5, 0 => some 4
  | 0, 6 | 6, 0 => some 5
  | 0, 7 | 7, 0 => some 6
  | 1, 2 | 2, 1 => some 7
  | 1, 3 | 3, 1 => some 8
  | 1, 4 | 4, 1 => some 9
  | 1, 5 | 5, 1 => some 10
  | 1, 6 | 6, 1 => some 11
  | 1, 7 | 7, 1 => some 12
  | 2, 3 | 3, 2 => some 13
  | 2, 4 | 4, 2 => some 14
  | 2, 5 | 5, 2 => some 15
  | 2, 6 | 6, 2 => some 16
  | 2, 7 | 7, 2 => some 17
  | 3, 4 | 4, 3 => some 18
  | 3, 5 | 5, 3 => some 19
  | 3, 6 | 6, 3 => some 20
  | 3, 7 | 7, 3 => some 21
  | 4, 5 | 5, 4 => some 22
  | 4, 6 | 6, 4 => some 23
  | 4, 7 | 7, 4 => some 24
  | 5, 6 | 6, 5 => some 25
  | 5, 7 | 7, 5 => some 26
  | 6, 7 | 7, 6 => some 27
  | _, _ => none

lemma pair28Idx_none_iff (i j : Fin 8) : pair28Idx i j = none ↔ i = j := by
  fin_cases i <;> fin_cases j <;> decide

private lemma pair28Idx_some_eq : ∀ (i j : Fin 8) (p : Fin 28), pair28Idx i j = some p →
    (i = (pair28 p).1 ∧ j = (pair28 p).2) ∨ (i = (pair28 p).2 ∧ j = (pair28 p).1) := by
  decide

lemma pair28Idx_some_distSq (q : Fin 8 → Fin 3 → ℝ) (i j : Fin 8) (p : Fin 28)
    (h : pair28Idx i j = some p) :
    distSq (q i) (q j) = distSq (q (pair28 p).1) (q (pair28 p).2) := by
  rcases pair28Idx_some_eq i j p h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact distSq_symm _ _

def gauge17PosIvl (uI : Fin 17 → QIvl) : Fin 8 → Fin 3 → QIvl
  | 0, 0 => QIvl.const 1
  | 0, 1 => QIvl.const 0
  | 0, 2 => QIvl.const 0
  | 1, 0 => uI 0
  | 1, 1 => uI 1
  | 1, 2 => QIvl.const 0
  | 2, 0 => uI 2
  | 2, 1 => uI 3
  | 2, 2 => uI 4
  | 3, 0 => uI 5
  | 3, 1 => uI 6
  | 3, 2 => uI 7
  | 4, 0 => uI 8
  | 4, 1 => uI 9
  | 4, 2 => uI 10
  | 5, 0 => uI 11
  | 5, 1 => uI 12
  | 5, 2 => uI 13
  | 6, 0 => uI 14
  | 6, 1 => uI 15
  | 6, 2 => uI 16
  | 7, 0 => (((((QIvl.const 1).add (uI 0)).add (uI 2)).add ((uI 5).add (uI 8))).add ((uI 11).add (uI 14))).neg
  | 7, 1 => ((((uI 1).add (uI 3)).add ((uI 6).add (uI 9))).add ((uI 12).add (uI 15))).neg
  | 7, 2 => ((((uI 4).add (uI 7)).add (uI 10)).add ((uI 13).add (uI 16))).neg

lemma gauge17PosIvl_sound {u : Fin 17 → ℝ} {uI : Fin 17 → QIvl}
    (hu : ∀ k : Fin 17, (uI k).Mem (u k)) (i : Fin 8) (d : Fin 3) :
    (gauge17PosIvl uI i d).Mem (gauge17Pos u i d) := by
  fin_cases i <;> fin_cases d
  · exact (QIvl.mem_const 1).congr (by simp [gauge17Pos, vec3])
  · exact (QIvl.mem_const 0).congr (by simp [gauge17Pos, vec3])
  · exact (QIvl.mem_const 0).congr (by simp [gauge17Pos, vec3])
  · exact hu 0
  · exact hu 1
  · exact (QIvl.mem_const 0).congr (by simp [gauge17Pos, vec3])
  · exact hu 2
  · exact hu 3
  · exact hu 4
  · exact hu 5
  · exact hu 6
  · exact hu 7
  · exact hu 8
  · exact hu 9
  · exact hu 10
  · exact hu 11
  · exact hu 12
  · exact hu 13
  · exact hu 14
  · exact hu 15
  · exact hu 16
  · exact ((((((QIvl.mem_const 1).mem_add (hu 0)).mem_add (hu 2)).mem_add
      ((hu 5).mem_add (hu 8))).mem_add ((hu 11).mem_add (hu 14))).mem_neg).congr
      (by simp [gauge17Pos, vec3]; ring)
  · exact (((((hu 1).mem_add (hu 3)).mem_add ((hu 6).mem_add (hu 9))).mem_add
      ((hu 12).mem_add (hu 15))).mem_neg).congr (by simp [gauge17Pos, vec3]; ring)
  · exact (((((hu 4).mem_add (hu 7)).mem_add (hu 10)).mem_add
      ((hu 13).mem_add (hu 16))).mem_neg).congr (by simp [gauge17Pos, vec3]; ring)

def distSqIvl (qI : Fin 8 → Fin 3 → QIvl) (i j : Fin 8) : QIvl :=
  (((qI i 0).sub (qI j 0)).sq.add ((qI i 1).sub (qI j 1)).sq).add ((qI i 2).sub (qI j 2)).sq

lemma distSqIvl_sound {q : Fin 8 → Fin 3 → ℝ} {qI : Fin 8 → Fin 3 → QIvl}
    (hq : ∀ i d, (qI i d).Mem (q i d)) (i j : Fin 8) :
    (distSqIvl qI i j).Mem (distSq (q i) (q j)) := by
  have h := (((hq i 0).mem_sub (hq j 0)).mem_sq.mem_add
    ((hq i 1).mem_sub (hq j 1)).mem_sq).mem_add ((hq i 2).mem_sub (hq j 2)).mem_sq
  exact h.congr (by unfold distSq; rw [Fin.sum_univ_three])

def dist28Ivls (qI : Fin 8 → Fin 3 → QIvl) (p : Fin 28) : QIvl :=
  distSqIvl qI (pair28 p).1 (pair28 p).2

def lookup28 (arr : Fin 28 → QIvl) (i j : Fin 8) : QIvl :=
  match pair28Idx i j with
  | none => QIvl.const 0
  | some p => arr p

def force8Ivl (qI : Fin 8 → Fin 3 → QIvl) (ic : Fin 28 → QIvl) (i : Fin 8) (d : Fin 3) : QIvl :=
  QIvl.sumFin fun j : Fin 8 =>
    if j = i then QIvl.const 0
    else ((qI i d).sub (qI j d)).mul (lookup28 ic i j)

lemma force8Ivl_sound {q : Fin 8 → Fin 3 → ℝ} {qI : Fin 8 → Fin 3 → QIvl} {ic : Fin 28 → QIvl}
    (hq : ∀ i d, (qI i d).Mem (q i d))
    (hic : ∀ p : Fin 28, (ic p).Mem (invCube (distSq (q (pair28 p).1) (q (pair28 p).2))))
    (i : Fin 8) (d : Fin 3) :
    (force8Ivl qI ic i d).Mem (force8 q i d) := by
  unfold force8Ivl force8
  refine QIvl.mem_sumFin fun j => ?_
  by_cases hji : j = i
  · simp only [hji, ↓reduceIte]; simpa using QIvl.mem_const 0
  · simp only [hji, ↓reduceIte]
    have hne : pair28Idx i j ≠ none := by intro h; exact hji ((pair28Idx_none_iff i j).mp h).symm
    cases hidx : pair28Idx i j with
    | none => exact absurd hidx hne
    | some p =>
      have hd := pair28Idx_some_distSq q i j p hidx
      have hic_ij : (lookup28 ic i j).Mem (invCube (distSq (q i) (q j))) := by
        unfold lookup28; rw [hidx, hd]; exact hic p
      exact ((hq i d).mem_sub (hq j d)).mem_mul hic_ij

def gauge17FIvl (qI : Fin 8 → Fin 3 → QIvl) (ic : Fin 28 → QIvl) (lamI : QIvl) (r : Fin 17) : QIvl :=
  let bd := gauge17Var r
  (force8Ivl qI ic bd.1 bd.2).sub (lamI.mul (qI bd.1 bd.2))

def dForce8Ivl (qI : Fin 8 → Fin 3 → QIvl) (ic dic : Fin 28 → QIvl)
    (i : Fin 8) (d : Fin 3) (k : Fin 17) : QIvl :=
  QIvl.sumFin fun j : Fin 8 =>
    if j = i then QIvl.const 0
    else
      let c0 := diffCoeff i j 0 k
      let c1 := diffCoeff i j 1 k
      let c2 := diffCoeff i j 2 k
      if c0 = 0 ∧ c1 = 0 ∧ c2 = 0 then QIvl.const 0
      else
        let cd := diffCoeff i j d k
        let t1 := if cd = 0 then QIvl.const 0 else (lookup28 ic i j).scale cd
        let s0 := if c0 = 0 then QIvl.const 0 else ((qI i 0).sub (qI j 0)).scale (2 * c0)
        let s1 := if c1 = 0 then QIvl.const 0 else ((qI i 1).sub (qI j 1)).scale (2 * c1)
        let s2 := if c2 = 0 then QIvl.const 0 else ((qI i 2).sub (qI j 2)).scale (2 * c2)
        let dr2 := (s0.add s1).add s2
        let t2 := (((qI i d).sub (qI j d)).mul (lookup28 dic i j)).mul dr2
        t1.add t2

private lemma scale_if_zero_mem {x : ℝ} {I : QIvl} (hx : I.Mem x) (c : ℚ) :
    (if c = 0 then QIvl.const 0 else I.scale c).Mem ((c : ℝ) * x) := by
  by_cases hc : c = 0
  · subst hc; simp only [↓reduceIte, Rat.cast_zero, zero_mul]; simpa using QIvl.mem_const 0
  · simp only [hc, ↓reduceIte]; exact hx.mem_scale c

lemma dForce8Ivl_sound {q : Fin 8 → Fin 3 → ℝ} {qI : Fin 8 → Fin 3 → QIvl}
    {ic dic : Fin 28 → QIvl}
    (hq : ∀ i d, (qI i d).Mem (q i d))
    (hic : ∀ p : Fin 28, (ic p).Mem (invCube (distSq (q (pair28 p).1) (q (pair28 p).2))))
    (hdic : ∀ p : Fin 28, (dic p).Mem (dInvCube (distSq (q (pair28 p).1) (q (pair28 p).2))))
    (i : Fin 8) (d : Fin 3) (k : Fin 17) :
    (dForce8Ivl qI ic dic i d k).Mem (dForce8 q i d k) := by
  unfold dForce8Ivl dForce8
  refine QIvl.mem_sumFin fun j => ?_
  by_cases hji : j = i
  · simp only [hji, ↓reduceIte]; simpa using QIvl.mem_const 0
  · simp only [hji, ↓reduceIte]
    by_cases hall : diffCoeff i j 0 k = 0 ∧ diffCoeff i j 1 k = 0 ∧ diffCoeff i j 2 k = 0
    · simp only [hall, ↓reduceIte]
      rcases hall with ⟨hc0, hc1, hc2⟩
      have hcd : diffCoeff i j d k = 0 := by fin_cases d; exact hc0; exact hc1; exact hc2
      have hval : (diffCoeff i j d k : ℝ) * invCube (distSq (q i) (q j)) +
          (q i d - q j d) * dInvCube (distSq (q i) (q j)) *
            (2 * ∑ c : Fin 3, (q i c - q j c) * (diffCoeff i j c k : ℝ)) = 0 := by
        rw [Fin.sum_univ_three, hcd, hc0, hc1, hc2]; simp
      rw [hval]; simpa using QIvl.mem_const 0
    · simp only [hall, ↓reduceIte]
      have hne : pair28Idx i j ≠ none := by intro h; exact hji ((pair28Idx_none_iff i j).mp h).symm
      cases hidx : pair28Idx i j with
      | none => exact absurd hidx hne
      | some p =>
        have hd := pair28Idx_some_distSq q i j p hidx
        have hic_ij : (lookup28 ic i j).Mem (invCube (distSq (q i) (q j))) := by
          unfold lookup28; rw [hidx, hd]; exact hic p
        have hdic_ij : (lookup28 dic i j).Mem (dInvCube (distSq (q i) (q j))) := by
          unfold lookup28; rw [hidx, hd]; exact hdic p
        have ht1 := scale_if_zero_mem hic_ij (diffCoeff i j d k)
        have hsc : ∀ c : Fin 3,
            (if diffCoeff i j c k = 0 then QIvl.const 0
             else ((qI i c).sub (qI j c)).scale (2 * diffCoeff i j c k)).Mem
            (2 * ((q i c - q j c) * (diffCoeff i j c k : ℝ))) := by
          intro c
          by_cases hc : diffCoeff i j c k = 0
          · simp only [hc, ↓reduceIte, Rat.cast_zero, mul_zero]; simpa using QIvl.mem_const 0
          · simp only [hc, ↓reduceIte]
            exact (((hq i c).mem_sub (hq j c)).mem_scale (2 * diffCoeff i j c k)).congr (by push_cast; ring)
        have hdr2 : ((((if diffCoeff i j 0 k = 0 then QIvl.const 0
              else ((qI i 0).sub (qI j 0)).scale (2 * diffCoeff i j 0 k)).add
            (if diffCoeff i j 1 k = 0 then QIvl.const 0
              else ((qI i 1).sub (qI j 1)).scale (2 * diffCoeff i j 1 k))).add
            (if diffCoeff i j 2 k = 0 then QIvl.const 0
              else ((qI i 2).sub (qI j 2)).scale (2 * diffCoeff i j 2 k)))).Mem
            (2 * ∑ c : Fin 3, (q i c - q j c) * (diffCoeff i j c k : ℝ)) :=
          (((hsc 0).mem_add (hsc 1)).mem_add (hsc 2)).congr (by rw [Fin.sum_univ_three]; ring)
        have ht2 := (((hq i d).mem_sub (hq j d)).mem_mul hdic_ij).mem_mul hdr2
        exact ht1.mem_add ht2

def gauge17JacIvl (qI : Fin 8 → Fin 3 → QIvl) (ic dic : Fin 28 → QIvl)
    (lamI : QIvl) (dLamI : Fin 17 → QIvl) (r k : Fin 17) : QIvl :=
  let bd := gauge17Var r
  let pc := posCoeff bd.1 bd.2 k
  let t3 := if pc = 0 then QIvl.const 0 else lamI.scale pc
  ((dForce8Ivl qI ic dic bd.1 bd.2 k).sub ((dLamI k).mul (qI bd.1 bd.2))).sub t3

def tetDet6Ivl (p0 p1 p2 p3 : Fin 3 → QIvl) : QIvl :=
  let d10 := (p1 0).sub (p0 0); let d11 := (p1 1).sub (p0 1); let d12 := (p1 2).sub (p0 2)
  let d20 := (p2 0).sub (p0 0); let d21 := (p2 1).sub (p0 1); let d22 := (p2 2).sub (p0 2)
  let d30 := (p3 0).sub (p0 0); let d31 := (p3 1).sub (p0 1); let d32 := (p3 2).sub (p0 2)
  ((d10.mul ((d21.mul d32).sub (d22.mul d31))).sub
    (d11.mul ((d20.mul d32).sub (d22.mul d30)))).add
    (d12.mul ((d20.mul d31).sub (d21.mul d30)))

lemma tetDet6Ivl_sound {p0 p1 p2 p3 : Fin 3 → ℝ} {p0I p1I p2I p3I : Fin 3 → QIvl}
    (h0 : ∀ d, (p0I d).Mem (p0 d)) (h1 : ∀ d, (p1I d).Mem (p1 d))
    (h2 : ∀ d, (p2I d).Mem (p2 d)) (h3 : ∀ d, (p3I d).Mem (p3 d)) :
    (tetDet6Ivl p0I p1I p2I p3I).Mem (tetDet6 p0 p1 p2 p3) := by
  unfold tetDet6Ivl tetDet6
  have hd10 := (h1 0).mem_sub (h0 0); have hd11 := (h1 1).mem_sub (h0 1); have hd12 := (h1 2).mem_sub (h0 2)
  have hd20 := (h2 0).mem_sub (h0 0); have hd21 := (h2 1).mem_sub (h0 1); have hd22 := (h2 2).mem_sub (h0 2)
  have hd30 := (h3 0).mem_sub (h0 0); have hd31 := (h3 1).mem_sub (h0 1); have hd32 := (h3 2).mem_sub (h0 2)
  exact ((hd10.mem_mul ((hd21.mem_mul hd32).mem_sub (hd22.mem_mul hd31))).mem_sub
    (hd11.mem_mul ((hd20.mem_mul hd32).mem_sub (hd22.mem_mul hd30)))).mem_add
    (hd12.mem_mul ((hd20.mem_mul hd31).mem_sub (hd21.mem_mul hd30)))

def normDistIvls8 (qI : Fin 8 → Fin 3 → QIvl) : Fin 28 → QIvl :=
  let rI := dist28Ivls qI
  let SI := QIvl.sumFin rI
  fun p => ⟨(rI p).lo / SI.hi, (rI p).hi / SI.lo⟩

/-! ## Section 4: Ultra-Fast Pure-`Int` `Gauge17Cert` & Master Certification Theorem -/

/-- Complete finite certificate for a strictly 3D, nondegenerate equal-mass 8-body central
configuration in full 17-DOF gauge. All 17×17×17 matrix products (`hcenter`, `hcontr`, `hinv`)
execute in **pure `ℤ` arithmetic with zero `Nat.gcd`**, and `dicB`, `lamB`, `dLamB` are
pre-rounded once per certificate to prevent kernel recomputation! -/
structure Gauge17Cert where
  x0     : Fin 17 → ℚ
  δ      : ℚ
  DA     : ℕ
  DB     : ℕ
  DF     : ℕ
  DJ     : ℕ
  A_num  : Fin 17 → Fin 17 → ℤ
  B0_num : Fin 17 → Fin 17 → ℤ
  F0_lo  : Fin 17 → ℤ
  F0_hi  : Fin 17 → ℤ
  J_lo   : Fin 17 → Fin 17 → ℤ
  J_hi   : Fin 17 → Fin 17 → ℤ
  ic0    : Fin 28 → QIvl
  icB    : Fin 28 → QIvl
  dicB   : Fin 28 → QIvl
  lamB   : QIvl
  dLamB  : Fin 17 → QIvl
  ndB    : Fin 28 → QIvl
  tetIdx : Fin 8 × Fin 8 × Fin 8 × Fin 8

def checkInvCubeAll8 (rI ic : Fin 28 → QIvl) : Bool :=
  (List.finRange 28).all fun p =>
    decide (0 < (rI p).lo) &&
    decide (0 < (ic p).lo) &&
    decide (0 < (ic p).hi) &&
    decide ((ic p).lo ^ 2 * (rI p).hi ^ 3 ≤ 1) &&
    decide (1 ≤ (ic p).hi ^ 2 * (rI p).lo ^ 3)

def checkInvCubeAndDerivAll8 (rI ic dic : Fin 28 → QIvl) : Bool :=
  (List.finRange 28).all fun p =>
    let rp := rI p
    let ip := ic p
    decide (0 < rp.lo) &&
    decide (0 < ip.lo) &&
    decide (0 < ip.hi) &&
    decide (ip.lo ^ 2 * rp.hi ^ 3 ≤ 1) &&
    decide (1 ≤ ip.hi ^ 2 * rp.lo ^ 3) &&
    (QIvl.dInvCubeOf rp ip).subIvl (dic p)

def Gauge17Cert.boxIvl (C : Gauge17Cert) (k : Fin 17) : QIvl :=
  ⟨C.x0 k - C.δ, C.x0 k + C.δ⟩

/-- Purely decidable rational + pure-`Int` validity checker (`decide +kernel`, zero `native_decide`). -/
def Gauge17Cert.valid (C : Gauge17Cert) : Bool :=
  let u0I : Fin 17 → QIvl := fun k => QIvl.const (C.x0 k)
  let q0I := gauge17PosIvl u0I
  let r0I := dist28Ivls q0I
  let lam0I := force8Ivl q0I C.ic0 0 0
  let uBI := C.boxIvl
  let qBI := gauge17PosIvl uBI
  let rBI := dist28Ivls qBI
  let axI := (QIvl.const 1).sub (qBI 7 0)
  let det2I := (axI.mul ((uBI 1).sub (qBI 7 1))).add ((qBI 7 1).mul ((uBI 0).sub (qBI 7 0)))
  let tetI := tetDet6Ivl (qBI C.tetIdx.1) (qBI C.tetIdx.2.1) (qBI C.tetIdx.2.2.1) (qBI C.tetIdx.2.2.2)
  let rawNd := normDistIvls8 qBI
  let S_AJ : ℤ := (C.DA : ℤ) * (C.DJ : ℤ)
  let S_BA : ℤ := (C.DB : ℤ) * (C.DA : ℤ)
  decide (0 < C.δ) &&
  decide (0 < C.DA) &&
  decide (0 < C.DB) &&
  decide (0 < C.DF) &&
  decide (0 < C.DJ) &&
  checkInvCubeAll8 r0I C.ic0 &&
  checkInvCubeAndDerivAll8 rBI C.icB C.dicB &&
  (force8Ivl qBI C.icB 0 0).subIvl C.lamB &&
  (List.finRange 17).all (fun k => (dForce8Ivl qBI C.icB C.dicB 0 0 k).subIvl (C.dLamB k)) &&
  (decide (0 < axI.lo) || decide (axI.hi < 0)) &&
  (decide (0 < det2I.lo) || decide (det2I.hi < 0)) &&
  (decide (0 < tetI.lo) || decide (tetI.hi < 0)) &&
  (List.finRange 17).all (fun r => (gauge17FIvl q0I C.ic0 lam0I r).subIntScaled (C.F0_lo r) (C.F0_hi r) C.DF) &&
  (List.finRange 17).all (fun r => (List.finRange 17).all fun k =>
    (gauge17JacIvl qBI C.icB C.dicB C.lamB C.dLamB r k).subIntScaled (C.J_lo r k) (C.J_hi r k) C.DJ) &&
  (List.finRange 28).all (fun p => (rawNd p).subIvl (C.ndB p)) &&
  -- Pure-Int Center Newton step bound: `2 * |∑ k, A_num i k * F0_k| ≤ δ * (DA * DF)`
  (List.finRange 17).all (fun i =>
    let sLo : ℤ := ∑ k : Fin 17, intScaleLo (C.A_num i k) (C.F0_lo k) (C.F0_hi k)
    let sHi : ℤ := ∑ k : Fin 17, intScaleHi (C.A_num i k) (C.F0_lo k) (C.F0_hi k)
    decide (2 * (intAbsMax sLo sHi : ℚ) ≤ C.δ * ((C.DA * C.DF : ℕ) : ℚ))) &&
  -- Pure-Int Contraction bound: `2 * ∑ j, |(if i=j then S_AJ else 0) - ∑ k, A_num i k * J_kj| ≤ S_AJ`
  (List.finRange 17).all (fun i =>
    let rowSum : ℤ := ∑ j : Fin 17,
      let pLo : ℤ := ∑ k : Fin 17, intScaleLo (C.A_num i k) (C.J_lo k j) (C.J_hi k j)
      let pHi : ℤ := ∑ k : Fin 17, intScaleHi (C.A_num i k) (C.J_lo k j) (C.J_hi k j)
      let diag : ℤ := if i = j then S_AJ else 0
      intAbsMax (diag - pHi) (diag - pLo)
    decide (2 * rowSum ≤ S_AJ)) &&
  -- Pure-Int Non-singularity of `A`: `2 * ∑ j, |(if i=j then S_BA else 0) - ∑ k, B0_num i k * A_num k j| ≤ S_BA`
  (List.finRange 17).all (fun i =>
    let rowSum : ℤ := ∑ j : Fin 17,
      let p : ℤ := ∑ k : Fin 17, C.B0_num i k * C.A_num k j
      let diag : ℤ := if i = j then S_BA else 0
      intAbsMax (diag - p) (diag - p)
    decide (2 * rowSum ≤ S_BA))

private lemma list_all_finRange {n : ℕ} {P : Fin n → Bool}
    (h : (List.finRange n).all P = true) (i : Fin n) : P i = true :=
  List.all_eq_true.mp h i (List.mem_finRange i)

private lemma checkInvCubeAll8_sound {q : Fin 8 → Fin 3 → ℝ} {qI : Fin 8 → Fin 3 → QIvl}
    {ic : Fin 28 → QIvl}
    (hq : ∀ i d, (qI i d).Mem (q i d))
    (hchk : checkInvCubeAll8 (dist28Ivls qI) ic = true) :
    (∀ i j : Fin 8, i ≠ j → 0 < distSq (q i) (q j)) ∧
    (∀ p : Fin 28, (ic p).Mem (invCube (distSq (q (pair28 p).1) (q (pair28 p).2)))) := by
  have hp_all : ∀ p : Fin 28,
      0 < (dist28Ivls qI p).lo ∧ 0 < (ic p).lo ∧ 0 < (ic p).hi ∧
      (ic p).lo ^ 2 * (dist28Ivls qI p).hi ^ 3 ≤ 1 ∧
      1 ≤ (ic p).hi ^ 2 * (dist28Ivls qI p).lo ^ 3 := by
    intro p
    have h := list_all_finRange hchk p
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
  refine ⟨fun i j hij => ?_, fun p => ?_⟩
  · have hne : pair28Idx i j ≠ none := fun h => hij ((pair28Idx_none_iff i j).mp h)
    cases hidx : pair28Idx i j with
    | none => exact absurd hidx hne
    | some p =>
      rw [pair28Idx_some_distSq q i j p hidx]
      have hmem := distSqIvl_sound hq (pair28 p).1 (pair28 p).2
      have hlo : (0 : ℝ) < ((dist28Ivls qI p).lo : ℝ) := by exact_mod_cast (hp_all p).1
      exact lt_of_lt_of_le hlo hmem.1
  · have ⟨h1, h2, h3, h4, h5⟩ := hp_all p
    exact QIvl.mem_invCube (distSqIvl_sound hq (pair28 p).1 (pair28 p).2) h1 h2 h3 h4 h5

private lemma checkInvCubeAndDerivAll8_sound {q : Fin 8 → Fin 3 → ℝ} {qI : Fin 8 → Fin 3 → QIvl}
    {ic dic : Fin 28 → QIvl}
    (hq : ∀ i d, (qI i d).Mem (q i d))
    (hchk : checkInvCubeAndDerivAll8 (dist28Ivls qI) ic dic = true) :
    (∀ i j : Fin 8, i ≠ j → 0 < distSq (q i) (q j)) ∧
    (∀ p : Fin 28, (ic p).Mem (invCube (distSq (q (pair28 p).1) (q (pair28 p).2)))) ∧
    (∀ p : Fin 28, (dic p).Mem (dInvCube (distSq (q (pair28 p).1) (q (pair28 p).2)))) := by
  have hp_all : ∀ p : Fin 28,
      0 < (dist28Ivls qI p).lo ∧ 0 < (ic p).lo ∧ 0 < (ic p).hi ∧
      (ic p).lo ^ 2 * (dist28Ivls qI p).hi ^ 3 ≤ 1 ∧
      1 ≤ (ic p).hi ^ 2 * (dist28Ivls qI p).lo ^ 3 ∧
      (QIvl.dInvCubeOf (dist28Ivls qI p) (ic p)).subIvl (dic p) = true := by
    intro p
    have h := list_all_finRange hchk p
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
  have hcf : ∀ i j : Fin 8, i ≠ j → 0 < distSq (q i) (q j) := by
    intro i j hij
    have hne : pair28Idx i j ≠ none := fun h => hij ((pair28Idx_none_iff i j).mp h)
    cases hidx : pair28Idx i j with
    | none => exact absurd hidx hne
    | some p =>
      rw [pair28Idx_some_distSq q i j p hidx]
      have hmem := distSqIvl_sound hq (pair28 p).1 (pair28 p).2
      have hlo : (0 : ℝ) < ((dist28Ivls qI p).lo : ℝ) := by exact_mod_cast (hp_all p).1
      exact lt_of_lt_of_le hlo hmem.1
  have hic : ∀ p : Fin 28, (ic p).Mem (invCube (distSq (q (pair28 p).1) (q (pair28 p).2))) := by
    intro p; have ⟨h1, h2, h3, h4, h5, _⟩ := hp_all p
    exact QIvl.mem_invCube (distSqIvl_sound hq (pair28 p).1 (pair28 p).2) h1 h2 h3 h4 h5
  have hdic : ∀ p : Fin 28, (dic p).Mem (dInvCube (distSq (q (pair28 p).1) (q (pair28 p).2))) := by
    intro p; have ⟨h1, h2, _, _, _, h6⟩ := hp_all p
    exact (QIvl.mem_dInvCube (distSqIvl_sound hq (pair28 p).1 (pair28 p).2) (hic p) h1 h2).of_subIvl h6
  exact ⟨hcf, hic, hdic⟩

/-- **Universal Full-3D 17-DOF Equal-Mass 8-Body Certification Theorem:**
Any certificate `C : Gauge17Cert` with `C.valid = true` produces an exact root
`u ∈ closedBox C.x0 C.δ` satisfying ALL 24 Cartesian Newtonian equations (`IsNewtonian8CC`),
strict 3D non-coplanarity (`Strictly3D8`), and full 17-dimensional Jacobian nondegeneracy! -/
theorem certify_gauge17_root (C : Gauge17Cert) (hval : C.valid = true) :
    ∃ u : Fin 17 → ℝ,
      u ∈ closedBox (fun k => (C.x0 k : ℝ)) (C.δ : ℝ) ∧
      IsNewtonian8CC (gauge17Pos u) (fun _ => 1) (gauge17Lam u) ∧
      Strictly3D8 (gauge17Pos u) ∧
      (∀ v : Fin 17 → ℝ, (∀ r : Fin 17, ∑ k : Fin 17, gauge17Jac u r k * v k = 0) → v = 0) := by
  unfold Gauge17Cert.valid at hval
  simp only [Bool.and_eq_true] at hval
  rcases hval with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hδ_b, hDA_b⟩, hDB_b⟩, hDF_b⟩, hDJ_b⟩, h0_chk⟩, hB_chk⟩,
    hlamB_sub⟩, hdLamB_sub⟩, hax_b⟩, hdet2_b⟩, htet_b⟩, hF0_sub⟩, hJB_sub⟩, _hnd_sub⟩,
    hcenter_b⟩, hcontr_b⟩, hinv_b⟩
  have hδ_pos : (0 : ℝ) < (C.δ : ℝ) := by exact_mod_cast of_decide_eq_true hδ_b
  have hDA_nat : 0 < C.DA := of_decide_eq_true hDA_b
  have hDB_nat : 0 < C.DB := of_decide_eq_true hDB_b
  have hDF_nat : 0 < C.DF := of_decide_eq_true hDF_b
  have hDJ_nat : 0 < C.DJ := of_decide_eq_true hDJ_b
  have hDA_pos : (0 : ℝ) < (C.DA : ℝ) := by exact_mod_cast hDA_nat
  have hDB_pos : (0 : ℝ) < (C.DB : ℝ) := by exact_mod_cast hDB_nat
  have hDF_pos : (0 : ℝ) < (C.DF : ℝ) := by exact_mod_cast hDF_nat
  have hDJ_pos : (0 : ℝ) < (C.DJ : ℝ) := by exact_mod_cast hDJ_nat
  let x0R : Fin 17 → ℝ := fun k => (C.x0 k : ℝ)
  let AR : Fin 17 → Fin 17 → ℝ := fun i k => (C.A_num i k : ℝ) / (C.DA : ℝ)
  let B0R : Fin 17 → Fin 17 → ℝ := fun i k => (C.B0_num i k : ℝ) / (C.DB : ℝ)
  let qBI := gauge17PosIvl C.boxIvl
  have hbox_mem : ∀ u ∈ closedBox x0R (C.δ : ℝ), ∀ k : Fin 17, (C.boxIvl k).Mem (u k) := by
    intro u hu k
    have hk := abs_le.mp (hu k)
    simp only [Gauge17Cert.boxIvl, QIvl.Mem, Rat.cast_sub, Rat.cast_add]
    exact ⟨by linarith [hk.1], by linarith [hk.2]⟩
  -- 1. Directional derivative along every segment in the box
  have hderiv : ∀ x ∈ closedBox x0R (C.δ : ℝ), ∀ y ∈ closedBox x0R (C.δ : ℝ),
      ∀ r : Fin 17, ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s => gauge17F (fun l => x l + s * (y l - x l)) r)
        (∑ k : Fin 17, gauge17Jac (fun l => x l + t * (y l - x l)) r k * (y k - x k)) t := by
    intro x hx y hy r t ht
    have hpt := closedBox_convex_seg hx hy ht.1 ht.2
    have hq := fun i d => gauge17PosIvl_sound (hbox_mem _ hpt) i d
    have ⟨hcf, _, _⟩ := checkInvCubeAndDerivAll8_sound hq hB_chk
    exact gauge17_hasDerivAt_seg x y t hcf r
  -- 2. Center Newton step bound (pure Int!)
  have hcenter : ∀ i : Fin 17, |∑ k : Fin 17, AR i k * gauge17F x0R k| ≤ (C.δ : ℝ) / 2 := by
    intro i
    have hq0 := fun a d => gauge17PosIvl_sound (fun k => QIvl.mem_const (C.x0 k)) a d
    have ⟨_, hic0⟩ := checkInvCubeAll8_sound hq0 h0_chk
    have hlam0 := force8Ivl_sound hq0 hic0 0 0
    have hF0_mem : ∀ k : Fin 17,
        (C.F0_lo k : ℝ) ≤ gauge17F x0R k * (C.DF : ℝ) ∧ gauge17F x0R k * (C.DF : ℝ) ≤ (C.F0_hi k : ℝ) := by
      intro k
      have hraw : (gauge17FIvl (gauge17PosIvl fun l => QIvl.const (C.x0 l)) C.ic0
          (force8Ivl (gauge17PosIvl fun l => QIvl.const (C.x0 l)) C.ic0 0 0) k).Mem (gauge17F x0R k) := by
        unfold gauge17FIvl gauge17F gauge17Lam
        exact (force8Ivl_sound hq0 hic0 (gauge17Var k).1 (gauge17Var k).2).mem_sub
          (hlam0.mem_mul (hq0 (gauge17Var k).1 (gauge17Var k).2))
      exact hraw.of_subIntScaled hDF_nat (list_all_finRange hF0_sub k)
    have hprod : ∀ k : Fin 17,
        (intScaleLo (C.A_num i k) (C.F0_lo k) (C.F0_hi k) : ℝ) ≤
          (C.A_num i k : ℝ) * (gauge17F x0R k * (C.DF : ℝ)) ∧
        (C.A_num i k : ℝ) * (gauge17F x0R k * (C.DF : ℝ)) ≤
          (intScaleHi (C.A_num i k) (C.F0_lo k) (C.F0_hi k) : ℝ) :=
      fun k => intScale_bounds (hF0_mem k).1 (hF0_mem k).2
    let sLo : ℤ := ∑ k : Fin 17, intScaleLo (C.A_num i k) (C.F0_lo k) (C.F0_hi k)
    let sHi : ℤ := ∑ k : Fin 17, intScaleHi (C.A_num i k) (C.F0_lo k) (C.F0_hi k)
    have hsum_lo : (sLo : ℝ) ≤ ∑ k : Fin 17, (C.A_num i k : ℝ) * (gauge17F x0R k * (C.DF : ℝ)) := by
      simp only [sLo, Int.cast_sum]; exact Finset.sum_le_sum fun k _ => (hprod k).1
    have hsum_hi : ∑ k : Fin 17, (C.A_num i k : ℝ) * (gauge17F x0R k * (C.DF : ℝ)) ≤ (sHi : ℝ) := by
      simp only [sHi, Int.cast_sum]; exact Finset.sum_le_sum fun k _ => (hprod k).2
    have habs : |∑ k : Fin 17, (C.A_num i k : ℝ) * (gauge17F x0R k * (C.DF : ℝ))| ≤ (intAbsMax sLo sHi : ℝ) :=
      abs_le_intAbsMax hsum_lo hsum_hi
    have hrew : ∑ k : Fin 17, AR i k * gauge17F x0R k =
        (∑ k : Fin 17, (C.A_num i k : ℝ) * (gauge17F x0R k * (C.DF : ℝ))) / ((C.DA : ℝ) * (C.DF : ℝ)) := by
      rw [eq_div_iff (mul_pos hDA_pos hDF_pos).ne', Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [AR]; field_simp [hDA_pos.ne', hDF_pos.ne']
    have hleQ := of_decide_eq_true (list_all_finRange hcenter_b i)
    have hleR : 2 * (intAbsMax sLo sHi : ℝ) ≤ (C.δ : ℝ) * ((C.DA : ℝ) * (C.DF : ℝ)) := by
      have h0 : ((2 * (intAbsMax sLo sHi : ℚ) : ℚ) : ℝ) ≤ ((C.δ * ((C.DA * C.DF : ℕ) : ℚ) : ℚ) : ℝ) := by
        exact_mod_cast hleQ
      simpa only [Rat.cast_mul, Rat.cast_ofNat, Rat.cast_intCast, Rat.cast_natCast, Nat.cast_mul] using h0
    rw [hrew, abs_div, abs_of_pos (mul_pos hDA_pos hDF_pos), div_le_iff₀ (mul_pos hDA_pos hDF_pos)]
    linarith
  -- 3. Contraction bound on the entire box (pure Int!)
  have hcontr : ∀ u ∈ closedBox x0R (C.δ : ℝ), ∀ i : Fin 17,
      ∑ j : Fin 17, |(if i = j then (1 : ℝ) else 0) - ∑ k : Fin 17, AR i k * gauge17Jac u k j| ≤ 1 / 2 := by
    intro u hu i
    have hq := fun a d => gauge17PosIvl_sound (hbox_mem u hu) a d
    have ⟨_, hicB, hdicB⟩ := checkInvCubeAndDerivAll8_sound hq hB_chk
    have hlamB : C.lamB.Mem (force8 (gauge17Pos u) 0 0) :=
      (force8Ivl_sound hq hicB 0 0).of_subIvl hlamB_sub
    have hdLamB : ∀ k : Fin 17, (C.dLamB k).Mem (dForce8 (gauge17Pos u) 0 0 k) :=
      fun k => (dForce8Ivl_sound hq hicB hdicB 0 0 k).of_subIvl (list_all_finRange hdLamB_sub k)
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
      exact hraw.of_subIntScaled hDJ_nat (list_all_finRange (list_all_finRange hJB_sub r) k)
    let S_AJ : ℤ := (C.DA : ℤ) * (C.DJ : ℤ)
    have hS_pos : (0 : ℝ) < (S_AJ : ℝ) := by
      simp only [S_AJ, Int.cast_mul, Int.cast_natCast]; exact mul_pos hDA_pos hDJ_pos
    let errJ : Fin 17 → ℤ := fun j =>
      intAbsMax ((if i = j then S_AJ else 0) - ∑ k : Fin 17, intScaleHi (C.A_num i k) (C.J_lo k j) (C.J_hi k j))
                ((if i = j then S_AJ else 0) - ∑ k : Fin 17, intScaleLo (C.A_num i k) (C.J_lo k j) (C.J_hi k j))
    have hterm : ∀ j : Fin 17,
        |(if i = j then (1 : ℝ) else 0) - ∑ k : Fin 17, AR i k * gauge17Jac u k j| * (S_AJ : ℝ) ≤ (errJ j : ℝ) := by
      intro j
      have hprod : ∀ k : Fin 17,
          (intScaleLo (C.A_num i k) (C.J_lo k j) (C.J_hi k j) : ℝ) ≤
            (C.A_num i k : ℝ) * (gauge17Jac u k j * (C.DJ : ℝ)) ∧
          (C.A_num i k : ℝ) * (gauge17Jac u k j * (C.DJ : ℝ)) ≤
            (intScaleHi (C.A_num i k) (C.J_lo k j) (C.J_hi k j) : ℝ) :=
        fun k => intScale_bounds (hJ_mem k j).1 (hJ_mem k j).2
      have hrew : ((if i = j then (1 : ℝ) else 0) - ∑ k : Fin 17, AR i k * gauge17Jac u k j) * (S_AJ : ℝ) =
          ((if i = j then S_AJ else 0 : ℤ) : ℝ) - ∑ k : Fin 17, (C.A_num i k : ℝ) * (gauge17Jac u k j * (C.DJ : ℝ)) := by
        have hdiag : (if i = j then (1 : ℝ) else 0) * (S_AJ : ℝ) = ((if i = j then S_AJ else 0 : ℤ) : ℝ) := by
          split_ifs <;> simp
        have hsum : (∑ k : Fin 17, AR i k * gauge17Jac u k j) * (S_AJ : ℝ) =
            ∑ k : Fin 17, (C.A_num i k : ℝ) * (gauge17Jac u k j * (C.DJ : ℝ)) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => ?_
          simp only [AR, S_AJ, Int.cast_mul, Int.cast_natCast]; field_simp [hDA_pos.ne']
        rw [sub_mul, hdiag, hsum]
      rw [← abs_of_pos hS_pos, ← abs_mul, hrew]
      refine abs_le_intAbsMax ?_ ?_
      · simp only [Int.cast_sub, Int.cast_sum]
        linarith [Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => (hprod k).2]
      · simp only [Int.cast_sub, Int.cast_sum]
        linarith [Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => (hprod k).1]
    have hleZ : 2 * (∑ j : Fin 17, errJ j) ≤ S_AJ := of_decide_eq_true (list_all_finRange hcontr_b i)
    have hleR : 2 * (∑ j : Fin 17, (errJ j : ℝ)) ≤ (S_AJ : ℝ) := by
      have h0 : ((2 * (∑ j : Fin 17, errJ j) : ℤ) : ℝ) ≤ (S_AJ : ℝ) := by exact_mod_cast hleZ
      simpa only [Int.cast_mul, Int.cast_ofNat, Int.cast_sum] using h0
    have hsum_le : (∑ j : Fin 17, |(if i = j then (1 : ℝ) else 0) - ∑ k : Fin 17, AR i k * gauge17Jac u k j|) * (S_AJ : ℝ) ≤
        ∑ j : Fin 17, (errJ j : ℝ) := by
      rw [Finset.sum_mul]; exact Finset.sum_le_sum fun j _ => hterm j
    have hmul : (∑ j : Fin 17, |(if i = j then (1 : ℝ) else 0) - ∑ k : Fin 17, AR i k * gauge17Jac u k j|) * (S_AJ : ℝ) ≤
        (1 / 2 : ℝ) * (S_AJ : ℝ) := by linarith
    exact le_of_mul_le_mul_right hmul hS_pos
  -- 4. Non-singularity of `A` (pure Int!)
  have hinv : ∀ i : Fin 17,
      ∑ j : Fin 17, |(if i = j then (1 : ℝ) else 0) - ∑ k : Fin 17, B0R i k * AR k j| ≤ 1 / 2 := by
    intro i
    let S_BA : ℤ := (C.DB : ℤ) * (C.DA : ℤ)
    have hS_pos : (0 : ℝ) < (S_BA : ℝ) := by
      simp only [S_BA, Int.cast_mul, Int.cast_natCast]; exact mul_pos hDB_pos hDA_pos
    let errB : Fin 17 → ℤ := fun j =>
      intAbsMax ((if i = j then S_BA else 0) - ∑ k : Fin 17, C.B0_num i k * C.A_num k j)
                ((if i = j then S_BA else 0) - ∑ k : Fin 17, C.B0_num i k * C.A_num k j)
    have hterm : ∀ j : Fin 17,
        |(if i = j then (1 : ℝ) else 0) - ∑ k : Fin 17, B0R i k * AR k j| * (S_BA : ℝ) ≤ (errB j : ℝ) := by
      intro j
      have hrew : ((if i = j then (1 : ℝ) else 0) - ∑ k : Fin 17, B0R i k * AR k j) * (S_BA : ℝ) =
          (((if i = j then S_BA else 0) - ∑ k : Fin 17, C.B0_num i k * C.A_num k j : ℤ) : ℝ) := by
        have hdiag : (if i = j then (1 : ℝ) else 0) * (S_BA : ℝ) = ((if i = j then S_BA else 0 : ℤ) : ℝ) := by
          split_ifs <;> simp
        have hsum : (∑ k : Fin 17, B0R i k * AR k j) * (S_BA : ℝ) =
            ∑ k : Fin 17, (C.B0_num i k : ℝ) * (C.A_num k j : ℝ) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => ?_
          simp only [B0R, AR, S_BA, Int.cast_mul, Int.cast_natCast]; field_simp [hDB_pos.ne', hDA_pos.ne']
        rw [sub_mul, hdiag, hsum]; simp only [Int.cast_sub, Int.cast_sum, Int.cast_mul]
      rw [← abs_of_pos hS_pos, ← abs_mul, hrew]
      exact abs_le_intAbsMax le_rfl le_rfl
    have hleZ : 2 * (∑ j : Fin 17, errB j) ≤ S_BA := of_decide_eq_true (list_all_finRange hinv_b i)
    have hleR : 2 * (∑ j : Fin 17, (errB j : ℝ)) ≤ (S_BA : ℝ) := by
      have h0 : ((2 * (∑ j : Fin 17, errB j) : ℤ) : ℝ) ≤ (S_BA : ℝ) := by exact_mod_cast hleZ
      simpa only [Int.cast_mul, Int.cast_ofNat, Int.cast_sum] using h0
    have hsum_le : (∑ j : Fin 17, |(if i = j then (1 : ℝ) else 0) - ∑ k : Fin 17, B0R i k * AR k j|) * (S_BA : ℝ) ≤
        ∑ j : Fin 17, (errB j : ℝ) := by
      rw [Finset.sum_mul]; exact Finset.sum_le_sum fun j _ => hterm j
    have hmul : (∑ j : Fin 17, |(if i = j then (1 : ℝ) else 0) - ∑ k : Fin 17, B0R i k * AR k j|) * (S_BA : ℝ) ≤
        (1 / 2 : ℝ) * (S_BA : ℝ) := by linarith
    exact le_of_mul_le_mul_right hmul hS_pos
  -- 5. Invoke Banach–Krawczyk fixed-point theorem
  rcases banach_krawczyk_fin gauge17F gauge17Jac x0R (C.δ : ℝ) hδ_pos AR B0R hderiv hcenter hcontr hinv with
    ⟨u, hu_box, hu_zero, hu_nondeg⟩
  have hq := fun a d => gauge17PosIvl_sound (hbox_mem u hu_box) a d
  have ⟨hcf, _, _⟩ := checkInvCubeAndDerivAll8_sound hq hB_chk
  have h1_mem : (QIvl.const 1).Mem (1 : ℝ) := by simpa using QIvl.mem_const 1
  have hax : 1 - gauge17Pos u 7 0 ≠ 0 :=
    QIvl.ne_zero_of_pos_or_neg (h1_mem.mem_sub (hq 7 0)) hax_b
  have hdet2 : (1 - gauge17Pos u 7 0) * (u 1 - gauge17Pos u 7 1) +
      gauge17Pos u 7 1 * (u 0 - gauge17Pos u 7 0) ≠ 0 := by
    have hax_mem := h1_mem.mem_sub (hq 7 0)
    have hmem := (hax_mem.mem_mul ((hbox_mem u hu_box 1).mem_sub (hq 7 1))).mem_add
      ((hq 7 1).mem_mul ((hbox_mem u hu_box 0).mem_sub (hq 7 0)))
    exact QIvl.ne_zero_of_pos_or_neg hmem hdet2_b
  have hcc := gauge17_reconstruction_24eq u hcf hax hdet2 (fun k => congrFun hu_zero k)
  have h3d : Strictly3D8 (gauge17Pos u) := by
    refine ⟨C.tetIdx.1, C.tetIdx.2.1, C.tetIdx.2.2.1, C.tetIdx.2.2.2, ?_⟩
    have hmem := tetDet6Ivl_sound (hq C.tetIdx.1) (hq C.tetIdx.2.1) (hq C.tetIdx.2.2.1) (hq C.tetIdx.2.2.2)
    exact QIvl.ne_zero_of_pos_or_neg hmem htet_b
  exact ⟨u, hu_box, hcc, h3d, hu_nondeg⟩

/-! ## Section 5: Scale-, `O(3)`-, Translation-, and `S_8`-Invariant Cut-Witness Non-Similarity Theorem -/

def totalDistSq8 (q : Fin 8 → Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 8, ∑ j : Fin 8, distSq (q i) (q j)

theorem areSimilar8_card_lt_eq {p q : Fin 8 → Fin 3 → ℝ}
    (hsim : AreSimilar8 p q) (hq_pos : 0 < totalDistSq8 q) (t : ℝ) :
    ((Finset.univ : Finset (Fin 8 × Fin 8)).filter
      fun ij => 2 * distSq (p ij.1) (p ij.2) / totalDistSq8 p < t).card =
    ((Finset.univ : Finset (Fin 8 × Fin 8)).filter
      fun ij => 2 * distSq (q ij.1) (q ij.2) / totalDistSq8 q < t).card := by
  classical
  rcases hsim with ⟨s, σ, hs_pos, hdist⟩
  have htot : totalDistSq8 p = s * totalDistSq8 q := by
    unfold totalDistSq8
    have h1 : ∑ i : Fin 8, ∑ j : Fin 8, distSq (p i) (p j) =
        ∑ i : Fin 8, ∑ j : Fin 8, distSq (p (σ i)) (p (σ j)) := by
      rw [← Equiv.sum_comp σ]
      refine Finset.sum_congr rfl fun i _ => (Equiv.sum_comp σ fun j => distSq (p (σ i)) (p j)).symm
    rw [h1]
    simp_rw [hdist, ← Finset.mul_sum]
  symm
  refine Finset.card_bij (fun ij _ => (σ ij.1, σ ij.2)) ?_ ?_ ?_
  · intro ij hij
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hij ⊢
    rw [hdist ij.1 ij.2, htot]
    have heq : 2 * (s * distSq (q ij.1) (q ij.2)) / (s * totalDistSq8 q) =
        2 * distSq (q ij.1) (q ij.2) / totalDistSq8 q := by
      have hs0 : s ≠ 0 := hs_pos.ne'
      have hq0 : totalDistSq8 q ≠ 0 := hq_pos.ne'
      field_simp [hs0, hq0]
    rwa [heq]
  · intro a _ b _ hab
    simp only [Prod.mk.injEq] at hab
    exact Prod.ext (σ.injective hab.1) (σ.injective hab.2)
  · intro ab hab
    refine ⟨(σ.symm ab.1, σ.symm ab.2), ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab ⊢
    have hd := hdist (σ.symm ab.1) (σ.symm ab.2)
    simp only [Equiv.apply_symm_apply] at hd
    rw [hd, htot] at hab
    have heq : 2 * (s * distSq (q (σ.symm ab.1)) (q (σ.symm ab.2))) / (s * totalDistSq8 q) =
        2 * distSq (q (σ.symm ab.1)) (q (σ.symm ab.2)) / totalDistSq8 q := by
      have hs0 : s ≠ 0 := hs_pos.ne'
      have hq0 : totalDistSq8 q ≠ 0 := hq_pos.ne'
      field_simp [hs0, hq0]
    rwa [heq] at hab

def countMinLt8 (nd : Fin 28 → QIvl) (t : ℚ) : ℕ :=
  ∑ p : Fin 28, if (nd p).hi < t then 1 else 0

def countMaxLt8 (nd : Fin 28 → QIvl) (t : ℚ) : ℕ :=
  ∑ p : Fin 28, if (nd p).lo < t then 1 else 0

def pairSeparated8 (ndA ndB : Fin 28 → QIvl) (t : ℚ) : Bool :=
  decide (0 < t) &&
    (decide (countMaxLt8 ndB t < countMinLt8 ndA t) || decide (countMaxLt8 ndA t < countMinLt8 ndB t))

private lemma pair28Idx_card_none :
    ((Finset.univ : Finset (Fin 8 × Fin 8)).filter fun ij => pair28Idx ij.1 ij.2 = none).card = 8 := by
  decide

private lemma pair28Idx_card_some (p : Fin 28) :
    ((Finset.univ : Finset (Fin 8 × Fin 8)).filter fun ij => pair28Idx ij.1 ij.2 = some p).card = 2 := by
  fin_cases p <;> decide

private lemma totalDistSq8_eq_two_sum28 (q : Fin 8 → Fin 3 → ℝ) :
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
    have heq := (pair28Idx_none_iff ij.1 ij.2).mp (Finset.mem_filter.mp hij).2
    rw [heq, distSq_self]
  rw [h0, zero_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hconst : ∑ ij ∈ Finset.univ.filter (fun ij : Fin 8 × Fin 8 => pair28Idx ij.1 ij.2 = some p),
      distSq (q ij.1) (q ij.2) =
      ∑ _ij ∈ Finset.univ.filter (fun ij : Fin 8 × Fin 8 => pair28Idx ij.1 ij.2 = some p),
        distSq (q (pair28 p).1) (q (pair28 p).2) :=
    Finset.sum_congr rfl fun ij hij => pair28Idx_some_distSq q ij.1 ij.2 p (Finset.mem_filter.mp hij).2
  rw [hconst, Finset.sum_const, pair28Idx_card_some p, nsmul_eq_mul]; norm_num

private lemma gauge17Cert_valid_extract {C : Gauge17Cert} (hval : C.valid = true) :
    checkInvCubeAndDerivAll8 (dist28Ivls (gauge17PosIvl C.boxIvl)) C.icB C.dicB = true ∧
    (decide (0 < (tetDet6Ivl (gauge17PosIvl C.boxIvl C.tetIdx.1) (gauge17PosIvl C.boxIvl C.tetIdx.2.1)
      (gauge17PosIvl C.boxIvl C.tetIdx.2.2.1) (gauge17PosIvl C.boxIvl C.tetIdx.2.2.2)).lo) ||
     decide ((tetDet6Ivl (gauge17PosIvl C.boxIvl C.tetIdx.1) (gauge17PosIvl C.boxIvl C.tetIdx.2.1)
      (gauge17PosIvl C.boxIvl C.tetIdx.2.2.1) (gauge17PosIvl C.boxIvl C.tetIdx.2.2.2)).hi < 0)) = true ∧
    (List.finRange 28).all (fun p => (normDistIvls8 (gauge17PosIvl C.boxIvl) p).subIvl (C.ndB p)) = true := by
  unfold Gauge17Cert.valid at hval
  simp only [Bool.and_eq_true] at hval
  rcases hval with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, hB_chk⟩, _⟩, _⟩, _⟩, _⟩, htet_b⟩, _⟩, _⟩, hnd_sub⟩, _⟩, _⟩, _⟩
  exact ⟨hB_chk, htet_b, hnd_sub⟩

lemma gauge17Cert_ndB_card_bounds (C : Gauge17Cert) (hval : C.valid = true)
    {u : Fin 17 → ℝ} (hu : u ∈ closedBox (fun k => (C.x0 k : ℝ)) (C.δ : ℝ))
    {t : ℚ} (ht : 0 < t) :
    0 < totalDistSq8 (gauge17Pos u) ∧
    8 + 2 * countMinLt8 C.ndB t ≤
      ((Finset.univ : Finset (Fin 8 × Fin 8)).filter
        fun ij => 2 * distSq (gauge17Pos u ij.1) (gauge17Pos u ij.2) / totalDistSq8 (gauge17Pos u) < (t : ℝ)).card ∧
    ((Finset.univ : Finset (Fin 8 × Fin 8)).filter
        fun ij => 2 * distSq (gauge17Pos u ij.1) (gauge17Pos u ij.2) / totalDistSq8 (gauge17Pos u) < (t : ℝ)).card ≤
      8 + 2 * countMaxLt8 C.ndB t := by
  classical
  have ⟨hB_chk, _, hnd_sub⟩ := gauge17Cert_valid_extract hval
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
    have h := list_all_finRange hB_chk p
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact_mod_cast h.1.1.1.1.1
  have hd_pos : ∀ p : Fin 28, 0 < dR p := fun p => lt_of_lt_of_le (hr_pos p) (hd_mem p).1
  have hS_mem : SI.Mem SR := QIvl.mem_sumFin hd_mem
  have hSI_lo_pos : (0 : ℝ) < (SI.lo : ℝ) := by
    simp only [SI, QIvl.sumFin, Rat.cast_sum]
    exact Finset.sum_pos (fun p _ => hr_pos p) Finset.univ_nonempty
  have hSR_pos : 0 < SR := lt_of_lt_of_le hSI_lo_pos hS_mem.1
  have hSI_hi_pos : (0 : ℝ) < (SI.hi : ℝ) := lt_of_lt_of_le hSR_pos hS_mem.2
  have htot : totalDistSq8 q = 2 * SR := totalDistSq8_eq_two_sum28 q
  have hnd_mem : ∀ p : Fin 28, (C.ndB p).Mem (dR p / SR) := by
    intro p
    have hraw : (normDistIvls8 qBI p).Mem (dR p / SR) := by
      dsimp only [normDistIvls8, QIvl.Mem]
      simp only [Rat.cast_div]
      constructor
      · rw [div_le_div_iff₀ hSI_hi_pos hSR_pos]
        exact le_trans (mul_le_mul_of_nonneg_right (hd_mem p).1 hSR_pos.le)
          (mul_le_mul_of_nonneg_left hS_mem.2 (hd_pos p).le)
      · rw [div_le_div_iff₀ hSR_pos hSI_lo_pos]
        exact le_trans (mul_le_mul_of_nonneg_left hS_mem.1 (hd_pos p).le)
          (mul_le_mul_of_nonneg_right (hd_mem p).2 hSR_pos.le)
    exact hraw.of_subIvl (list_all_finRange hnd_sub p)
  let P : Fin 8 × Fin 8 → Prop := fun ij => 2 * distSq (q ij.1) (q ij.2) / totalDistSq8 q < (t : ℝ)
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
    rw [hnone_eq]
    simp_rw [hsome_eq]
  have hnone : ((Finset.univ.filter fun ij : Fin 8 × Fin 8 => pair28Idx ij.1 ij.2 = none).filter P).card = 8 := by
    rw [Finset.filter_true_of_mem, pair28Idx_card_none]
    intro ij hij
    have heq := (pair28Idx_none_iff ij.1 ij.2).mp (Finset.mem_filter.mp hij).2
    dsimp only [P]; rw [heq, distSq_self]
    have htR : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
    simpa using htR
  have hsome_val : ∀ (p : Fin 28) (ij : Fin 8 × Fin 8), pair28Idx ij.1 ij.2 = some p →
      2 * distSq (q ij.1) (q ij.2) / totalDistSq8 q = dR p / SR := by
    intro p ij hcls
    rw [pair28Idx_some_distSq q ij.1 ij.2 p hcls, htot]
    have hS0 : SR ≠ 0 := hSR_pos.ne'
    dsimp only [dR]; field_simp [hS0]
  refine ⟨by rw [htot]; positivity, ?_, ?_⟩
  · rw [hpart, hnone]
    have hle : 2 * countMinLt8 C.ndB t ≤
        ∑ p : Fin 28, ((Finset.univ.filter fun ij : Fin 8 × Fin 8 => pair28Idx ij.1 ij.2 = some p).filter P).card := by
      unfold countMinLt8
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p _ => ?_
      split_ifs with hlt
      · have hltR : ((C.ndB p).hi : ℝ) < (t : ℝ) := by exact_mod_cast hlt
        have htrue : dR p / SR < (t : ℝ) := lt_of_le_of_lt (hnd_mem p).2 hltR
        rw [Finset.filter_true_of_mem, pair28Idx_card_some]
        · norm_num
        · intro ij hij; dsimp only [P]; rw [hsome_val p ij (Finset.mem_filter.mp hij).2]; exact htrue
      · simp
    omega
  · rw [hpart, hnone]
    have hge : ∑ p : Fin 28, ((Finset.univ.filter fun ij : Fin 8 × Fin 8 => pair28Idx ij.1 ij.2 = some p).filter P).card ≤
        2 * countMaxLt8 C.ndB t := by
      unfold countMaxLt8
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p _ => ?_
      split_ifs with hlt
      · calc ((Finset.univ.filter fun ij : Fin 8 × Fin 8 => pair28Idx ij.1 ij.2 = some p).filter P).card
            ≤ (Finset.univ.filter fun ij : Fin 8 × Fin 8 => pair28Idx ij.1 ij.2 = some p).card :=
              Finset.card_filter_le _ _
          _ = 2 * 1 := by rw [pair28Idx_card_some p]
      · have hgeR : (t : ℝ) ≤ ((C.ndB p).lo : ℝ) := by
          have : t ≤ (C.ndB p).lo := le_of_not_gt hlt
          exact_mod_cast this
        have hfalse : ¬ (dR p / SR < (t : ℝ)) := not_lt.mpr (le_trans hgeR (hnd_mem p).1)
        rw [Finset.filter_false_of_mem]
        · simp
        · intro ij hij; dsimp only [P]; rw [hsome_val p ij (Finset.mem_filter.mp hij).2]; exact hfalse
    omega

theorem not_areSimilar8_of_cut {CA CB : Gauge17Cert}
    (hA : CA.valid = true) (hB : CB.valid = true)
    {uA uB : Fin 17 → ℝ}
    (huA : uA ∈ closedBox (fun k => (CA.x0 k : ℝ)) (CA.δ : ℝ))
    (huB : uB ∈ closedBox (fun k => (CB.x0 k : ℝ)) (CB.δ : ℝ))
    {t : ℚ} (hsep : pairSeparated8 CA.ndB CB.ndB t = true) :
    ¬ AreSimilar8 (gauge17Pos uA) (gauge17Pos uB) := by
  unfold pairSeparated8 at hsep
  rcases Bool.and_eq_true_iff.mp hsep with ⟨ht_b, hcmp_b⟩
  have ht : 0 < t := of_decide_eq_true ht_b
  have ⟨_, hA_lo, hA_hi⟩ := gauge17Cert_ndB_card_bounds CA hA huA ht
  have ⟨hB_pos, hB_lo, hB_hi⟩ := gauge17Cert_ndB_card_bounds CB hB huB ht
  intro hsim
  have heq := areSimilar8_card_lt_eq hsim hB_pos (t : ℝ)
  rcases Bool.or_eq_true_iff.mp hcmp_b with h1 | h2
  · have hlt := of_decide_eq_true h1; omega
  · have hlt := of_decide_eq_true h2; omega

/-! ## Section 6: Formal Chirality (`IsChiral8`) & Total Asymmetry (`IsAsymmetric8`) Certification -/

/-- Exact body distance-sum invariant `ρ_i(q) = ∑_j ‖q_i - q_j‖^2` (equals `8 ‖q_i‖^2 + I` at COM = 0). -/
def rho8 (q : Fin 8 → Fin 3 → ℝ) (i : Fin 8) : ℝ :=
  ∑ j : Fin 8, distSq (q i) (q j)

/-- Interval enclosure for `rho8 q i`. -/
def rho8Ivl (qI : Fin 8 → Fin 3 → QIvl) (i : Fin 8) : QIvl :=
  QIvl.sumFin fun j : Fin 8 => if j = i then QIvl.const 0 else distSqIvl qI i j

lemma rho8Ivl_sound {q : Fin 8 → Fin 3 → ℝ} {qI : Fin 8 → Fin 3 → QIvl}
    (hq : ∀ i d, (qI i d).Mem (q i d)) (i : Fin 8) :
    (rho8Ivl qI i).Mem (rho8 q i) := by
  unfold rho8Ivl rho8
  refine QIvl.mem_sumFin fun j => ?_
  by_cases hji : j = i
  · subst hji; simp only [↓reduceIte, distSq_self]; simpa using QIvl.mem_const 0
  · simp only [hji, ↓reduceIte]; exact distSqIvl_sound hq i j

/-- Any distance-scaling self-similarity `distSq (q (σ i)) (q (σ j)) = s^2 * distSq (q i) (q j)`
on a non-collapsed configuration forces `s = 1`, exact distance preservation, and `rho8 q (σ i) = rho8 q i`. -/
lemma distSq_perm_forces_scale_one_and_rho8 {q : Fin 8 → Fin 3 → ℝ} {s : ℝ}
    {σ : Equiv.Perm (Fin 8)} (hs : 0 < s) (htot_pos : 0 < totalDistSq8 q)
    (hdist : ∀ i j : Fin 8, distSq (q (σ i)) (q (σ j)) = s ^ 2 * distSq (q i) (q j)) :
    s = 1 ∧ (∀ i j : Fin 8, distSq (q (σ i)) (q (σ j)) = distSq (q i) (q j)) ∧
      (∀ i : Fin 8, rho8 q (σ i) = rho8 q i) := by
  have htot_eq : totalDistSq8 q = s ^ 2 * totalDistSq8 q := by
    unfold totalDistSq8
    calc ∑ i : Fin 8, ∑ j : Fin 8, distSq (q i) (q j)
        = ∑ i : Fin 8, ∑ j : Fin 8, distSq (q (σ i)) (q (σ j)) := by
          rw [← Equiv.sum_comp σ]
          refine Finset.sum_congr rfl fun i _ => (Equiv.sum_comp σ fun j => distSq (q (σ i)) (q j)).symm
      _ = ∑ i : Fin 8, ∑ j : Fin 8, s ^ 2 * distSq (q i) (q j) := by simp_rw [hdist]
      _ = s ^ 2 * ∑ i : Fin 8, ∑ j : Fin 8, distSq (q i) (q j) := by
          simp_rw [← Finset.mul_sum]
  have hs2 : s ^ 2 = 1 := by nlinarith
  have hs1 : s = 1 := by nlinarith
  have hd1 : ∀ i j : Fin 8, distSq (q (σ i)) (q (σ j)) = distSq (q i) (q j) := by
    intro i j; rw [hdist i j, hs1]; ring
  have hrho : ∀ i : Fin 8, rho8 q (σ i) = rho8 q i := by
    intro i; unfold rho8
    rw [← Equiv.sum_comp σ (fun j => distSq (q (σ i)) (q j))]
    exact Finset.sum_congr rfl fun j _ => hd1 i j
  exact ⟨hs1, hd1, hrho⟩

/-- 3×3 Cramer nullspace lemma: if `tetDet6 p0 p1 p2 p3 ≠ 0`, any linear functional vanishing on
`p1 - p0`, `p2 - p0`, `p3 - p0` is identically zero. -/
private lemma cramer3_zero_of_tetDet6_ne_zero {p0 p1 p2 p3 : Fin 3 → ℝ}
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

/-- Decidable check that all 8 body distance-sum intervals `rho8Ivl` are pairwise disjoint. -/
def checkAllRhoDisjoint8 (C : Gauge17Cert) : Bool :=
  let qBI := gauge17PosIvl C.boxIvl
  let rhoI := rho8Ivl qBI
  (List.finRange 8).all fun i =>
    (List.finRange 8).all fun j =>
      decide (i = j) || (rhoI i).disjoint (rhoI j)

/-- **Formal Certification Theorem for Total Asymmetry (`C_1`) and Strict Chirality:**
If all 8 body `rho8Ivl` intervals on the certified box of `C` are pairwise disjoint, then the
certified configuration `gauge17Pos u` is **BOTH totally asymmetric (`IsAsymmetric8`, full `O(3)`
point group `{I}`)** AND **strictly chiral (`IsChiral8`)**! (Certifies `P27`!) -/
theorem certify_asymmetric_and_chiral_8 (C : Gauge17Cert)
    (hval : C.valid = true) (hdisj : checkAllRhoDisjoint8 C = true)
    {u : Fin 17 → ℝ} (hu : u ∈ closedBox (fun k => (C.x0 k : ℝ)) (C.δ : ℝ)) :
    IsAsymmetric8 (gauge17Pos u) ∧ IsChiral8 (gauge17Pos u) := by
  have ⟨_, htet_b, _⟩ := gauge17Cert_valid_extract hval
  have ⟨htot_pos, _, _⟩ := gauge17Cert_ndB_card_bounds C hval hu (by norm_num : (0 : ℚ) < 1)
  let q := gauge17Pos u
  let qBI := gauge17PosIvl C.boxIvl
  have hbox_mem : ∀ k : Fin 17, (C.boxIvl k).Mem (u k) := fun k => by
    have hk := abs_le.mp (hu k)
    simp only [Gauge17Cert.boxIvl, QIvl.Mem, Rat.cast_sub, Rat.cast_add]
    exact ⟨by linarith [hk.1], by linarith [hk.2]⟩
  have hq : ∀ i d, (qBI i d).Mem (q i d) := fun i d => gauge17PosIvl_sound hbox_mem i d
  have hrho_mem : ∀ i : Fin 8, (rho8Ivl qBI i).Mem (rho8 q i) := fun i => rho8Ivl_sound hq i
  have hdet : tetDet6 (q C.tetIdx.1) (q C.tetIdx.2.1) (q C.tetIdx.2.2.1) (q C.tetIdx.2.2.2) ≠ 0 := by
    have hmem := tetDet6Ivl_sound (hq C.tetIdx.1) (hq C.tetIdx.2.1) (hq C.tetIdx.2.2.1) (hq C.tetIdx.2.2.2)
    exact QIvl.ne_zero_of_pos_or_neg hmem htet_b
  have hsigma_id : ∀ (σ : Equiv.Perm (Fin 8)), (∀ i : Fin 8, rho8 q (σ i) = rho8 q i) → σ = 1 := by
    intro σ hrho
    ext i
    by_contra hne
    have hchk := list_all_finRange (list_all_finRange hdisj (σ i)) i
    rcases Bool.or_eq_true_iff.mp hchk with heq_b | hdisj_b
    · exact hne (of_decide_eq_true heq_b)
    · exact QIvl.ne_of_disjoint (hrho_mem (σ i)) (hrho_mem i) hdisj_b (hrho i)
  constructor
  · -- Part 1: Total Asymmetry (`IsAsymmetric8 q`)
    intro s R t σ hs hO hmap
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
      let a := C.tetIdx.1; let b := C.tetIdx.2.1; let c0 := C.tetIdx.2.2.1; let d0 := C.tetIdx.2.2.2
      have hdiff : ∀ k : Fin 8,
          (R r 0 - if r = 0 then 1 else 0) * (q k 0 - q a 0) +
          (R r 1 - if r = 1 then 1 else 0) * (q k 1 - q a 1) +
          (R r 2 - if r = 2 then 1 else 0) * (q k 2 - q a 2) = 0 := by
        intro k
        fin_cases r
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
      have ⟨h0, h1, h2⟩ := cramer3_zero_of_tetDet6_ne_zero hdet (hdiff b) (hdiff c0) (hdiff d0)
      intro c; fin_cases c
      · change R r 0 = if r = 0 then 1 else 0; linarith
      · change R r 1 = if r = 1 then 1 else 0; linarith
      · change R r 2 = if r = 2 then 1 else 0; linarith
    have ht : ∀ d : Fin 3, t d = 0 := by
      intro d
      fin_cases d
      · have ha := hfix C.tetIdx.1 0; unfold mulVec3 at ha
        rw [Fin.sum_univ_three, hR 0 0, hR 0 1, hR 0 2] at ha
        simp at ha; change t 0 = 0; linarith
      · have ha := hfix C.tetIdx.1 1; unfold mulVec3 at ha
        rw [Fin.sum_univ_three, hR 1 0, hR 1 1, hR 1 2] at ha
        simp at ha; change t 1 = 0; linarith
      · have ha := hfix C.tetIdx.1 2; unfold mulVec3 at ha
        rw [Fin.sum_univ_three, hR 2 0, hR 2 1, hR 2 2] at ha
        simp at ha; change t 2 = 0; linarith
    exact ⟨hs1, hR, ht, hσ1⟩
  · -- Part 2: Strict Chirality (`IsChiral8 q`)
    rintro ⟨s, R, t, σ, hs, ⟨hO, hdetR⟩, hmap⟩
    have hdist : ∀ i j : Fin 8, distSq (q (σ i)) (q (σ j)) = s ^ 2 * distSq (q i) (q j) := by
      intro i j
      have hi : q (σ i) = fun d => s * mulVec3 R (reflect3 (q i)) d + t d := funext (hmap i)
      have hj : q (σ j) = fun d => s * mulVec3 R (reflect3 (q j)) d + t d := funext (hmap j)
      rw [hi, hj, distSq_apply_orth hO s t (reflect3 (q i)) (reflect3 (q j)), distSq_reflect3]
    have ⟨hs1, _, hrho⟩ := distSq_perm_forces_scale_one_and_rho8 hs htot_pos hdist
    have hσ1 : σ = 1 := hsigma_id σ hrho
    let a := C.tetIdx.1; let b := C.tetIdx.2.1; let c0 := C.tetIdx.2.2.1; let d0 := C.tetIdx.2.2.2
    have hfa : q a = fun d => s * mulVec3 R (reflect3 (q a)) d + t d := by
      have := funext (hmap a); rwa [hσ1] at this
    have hfb : q b = fun d => s * mulVec3 R (reflect3 (q b)) d + t d := by
      have := funext (hmap b); rwa [hσ1] at this
    have hfc : q c0 = fun d => s * mulVec3 R (reflect3 (q c0)) d + t d := by
      have := funext (hmap c0); rwa [hσ1] at this
    have hfd : q d0 = fun d => s * mulVec3 R (reflect3 (q d0)) d + t d := by
      have := funext (hmap d0); rwa [hσ1] at this
    have hvol : tetDet6 (q a) (q b) (q c0) (q d0) = -(tetDet6 (q a) (q b) (q c0) (q d0)) := by
      conv_lhs => rw [hfa, hfb, hfc, hfd]
      rw [tetDet6_apply_lin_add, tetDet6_reflect3, hs1, hdetR]; ring
    exact hdet (by linarith)

/-- Candidate bijection on `Fin 8` indexed by a 4-bit mask `mask : Fin 16` choosing whether to swap
each of the 4 disjoint orbit pairs `{reps r, pairOf (reps r)}`. -/
def candPermC2 (pairOf : Fin 8 → Fin 8) (reps : Fin 4 → Fin 8) (mask : Fin 16) (i : Fin 8) : Fin 8 :=
  let swap0 := (mask.val % 2 == 1)
  let swap1 := ((mask.val / 2) % 2 == 1)
  let swap2 := ((mask.val / 4) % 2 == 1)
  let swap3 := ((mask.val / 8) % 2 == 1)
  if i = reps 0 ∨ i = pairOf (reps 0) then (if swap0 then pairOf i else i)
  else if i = reps 1 ∨ i = pairOf (reps 1) then (if swap1 then pairOf i else i)
  else if i = reps 2 ∨ i = pairOf (reps 2) then (if swap2 then pairOf i else i)
  else (if swap3 then pairOf i else i)

/-- Decidable check certifying strict chirality (`IsChiral8`) for any `C_2` polyhedron whose 8
`rho8Ivl` intervals split into 4 disjoint orbit pairs `{reps r, pairOf (reps r)}`. -/
def checkC2Chiral8 (C : Gauge17Cert) (pairOf : Fin 8 → Fin 8) (reps : Fin 4 → Fin 8) : Bool :=
  let qBI := gauge17PosIvl C.boxIvl
  let rhoI := rho8Ivl qBI
  let a := C.tetIdx.1; let b := C.tetIdx.2.1; let c := C.tetIdx.2.2.1; let d := C.tetIdx.2.2.2
  let tet0 := tetDet6Ivl (qBI a) (qBI b) (qBI c) (qBI d)
  -- 1. `pairOf` is a fixed-point-free involution
  (List.finRange 8).all (fun i => decide (pairOf (pairOf i) = i) && decide (pairOf i ≠ i)) &&
  -- 2. The 4 pairs `{reps r, pairOf (reps r)}` partition `Fin 8` (cover + pairwise disjoint)
  (List.finRange 8).all (fun i => (List.finRange 4).any fun r => decide (i = reps r) || decide (i = pairOf (reps r))) &&
  (List.finRange 4).all (fun r => (List.finRange 4).all fun s =>
    decide (r = s) || (decide (reps r ≠ reps s) && decide (reps r ≠ pairOf (reps s)))) &&
  -- 3. Any two bodies not in the same pair have strictly disjoint `rho8Ivl`
  (List.finRange 8).all (fun i => (List.finRange 8).all fun j =>
    decide (j = i) || decide (j = pairOf i) || (rhoI i).disjoint (rhoI j)) &&
  -- 4. Every one of the 16 candidate bijections `f = candPermC2 pairOf reps mask` is ruled out
  --    either by a pairwise distance mismatch OR by preserving the strict sign of `tetDet6`!
  (List.finRange 16).all fun mask =>
    let f := candPermC2 pairOf reps mask
    let distFail := (List.finRange 8).any fun i => (List.finRange 8).any fun j =>
      (distSqIvl qBI i j).disjoint (distSqIvl qBI (f i) (f j))
    let tetF := tetDet6Ivl (qBI (f a)) (qBI (f b)) (qBI (f c)) (qBI (f d))
    let sameSign := (decide (0 < tet0.lo) && decide (0 < tetF.lo)) ||
                    (decide (tet0.hi < 0) && decide (tetF.hi < 0))
    distFail || sameSign

/-- **Formal Certification Theorem for `C_2` Strict Chirality:**
If `checkC2Chiral8 C pairOf reps = true`, then the certified configuration `gauge17Pos u` is
**strictly chiral (`IsChiral8`)** — not directly similar (`SO(3) × S_8`) to its mirror image!
(Certifies `P35`!) -/
theorem certify_c2_chiral_8 (C : Gauge17Cert)
    (pairOf : Fin 8 → Fin 8) (reps : Fin 4 → Fin 8)
    (hval : C.valid = true) (hchk : checkC2Chiral8 C pairOf reps = true)
    {u : Fin 17 → ℝ} (hu : u ∈ closedBox (fun k => (C.x0 k : ℝ)) (C.δ : ℝ)) :
    IsChiral8 (gauge17Pos u) := by
  have ⟨htot_pos, _, _⟩ := gauge17Cert_ndB_card_bounds C hval hu (by norm_num : (0 : ℚ) < 1)
  unfold checkC2Chiral8 at hchk
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨hinv_b, hcov_b⟩, hdisjR_b⟩, hrho_b⟩, hmasks_b⟩
  let q := gauge17Pos u
  let qBI := gauge17PosIvl C.boxIvl
  have hbox_mem : ∀ k : Fin 17, (C.boxIvl k).Mem (u k) := fun k => by
    have hk := abs_le.mp (hu k)
    simp only [Gauge17Cert.boxIvl, QIvl.Mem, Rat.cast_sub, Rat.cast_add]
    exact ⟨by linarith [hk.1], by linarith [hk.2]⟩
  have hq : ∀ i d, (qBI i d).Mem (q i d) := fun i d => gauge17PosIvl_sound hbox_mem i d
  have hrho_mem : ∀ i : Fin 8, (rho8Ivl qBI i).Mem (rho8 q i) := fun i => rho8Ivl_sound hq i
  have hpair_inv : ∀ i : Fin 8, pairOf (pairOf i) = i ∧ pairOf i ≠ i := by
    intro i
    have h := list_all_finRange hinv_b i
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h
  have hrep_disj : ∀ r s : Fin 4, r ≠ s → reps r ≠ reps s ∧ reps r ≠ pairOf (reps s) := by
    intro r s hrs
    have h := list_all_finRange (list_all_finRange hdisjR_b r) s
    rcases Bool.or_eq_true_iff.mp h with heq | hne
    · exact absurd (of_decide_eq_true heq) hrs
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hne; exact hne
  rintro ⟨s, R, t, σ, hs, ⟨hO, hdetR⟩, hmap⟩
  have hdist_s : ∀ i j : Fin 8, distSq (q (σ i)) (q (σ j)) = s ^ 2 * distSq (q i) (q j) := by
    intro i j
    have hi : q (σ i) = fun d => s * mulVec3 R (reflect3 (q i)) d + t d := funext (hmap i)
    have hj : q (σ j) = fun d => s * mulVec3 R (reflect3 (q j)) d + t d := funext (hmap j)
    rw [hi, hj, distSq_apply_orth hO s t (reflect3 (q i)) (reflect3 (q j)), distSq_reflect3]
  have ⟨hs1, hdist, hrho⟩ := distSq_perm_forces_scale_one_and_rho8 hs htot_pos hdist_s
  -- Every body stays in its own orbit pair `{i, pairOf i}`
  have hσ_pair : ∀ i : Fin 8, σ i = i ∨ σ i = pairOf i := by
    intro i
    have h := list_all_finRange (list_all_finRange hrho_b i) (σ i)
    rcases Bool.or_eq_true_iff.mp h with h12 | hdisj
    · rcases Bool.or_eq_true_iff.mp h12 with h1 | h2
      · exact Or.inl (of_decide_eq_true h1)
      · exact Or.inr (of_decide_eq_true h2)
    · exact absurd (hrho i).symm (QIvl.ne_of_disjoint (hrho_mem i) (hrho_mem (σ i)) hdisj)
  -- Since `σ` is injective, swapping `reps r` forces swapping `pairOf (reps r)` too
  have hσ_pair_eq : ∀ i : Fin 8,
      (σ i = pairOf i → σ (pairOf i) = i) ∧ (σ i = i → σ (pairOf i) = pairOf i) := by
    intro i
    have hpi := hσ_pair (pairOf i)
    rw [(hpair_inv i).1] at hpi
    constructor
    · intro hsw
      rcases hpi with hfix | hback
      · exact absurd (σ.injective (hfix.trans hsw.symm)) (hpair_inv i).2
      · exact hback
    · intro hfix
      rcases hpi with hstay | hback
      · exact hstay
      · exact absurd (σ.injective (hback.trans hfix.symm)) (hpair_inv i).2
  -- Build the exact 4-bit mask matching `σ`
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
    have hcov_i := list_all_finRange hcov_b i
    rcases List.any_eq_true.mp hcov_i with ⟨r, _, hr_b⟩
    have hr_mem : i = reps r ∨ i = pairOf (reps r) := by
      rcases Bool.or_eq_true_iff.mp hr_b with h1 | h2
      · exact Or.inl (of_decide_eq_true h1)
      · exact Or.inr (of_decide_eq_true h2)
    have hpair_apply : ∀ (s0 : Fin 4), i = reps s0 ∨ i = pairOf (reps s0) →
        σ i = if decide (σ (reps s0) = pairOf (reps s0)) then pairOf i else i := by
      intro s0 hi_s
      rcases hi_s with rfl | rfl
      · rcases hσ_pair (reps s0) with hfix | hsw
        · have hne : σ (reps s0) ≠ pairOf (reps s0) := by rw [hfix]; exact (hpair_inv _).2.symm
          simp [hfix, hne]
        · simp [hsw]
      · rcases hσ_pair (reps s0) with hfix | hsw
        · have hne : σ (reps s0) ≠ pairOf (reps s0) := by rw [hfix]; exact (hpair_inv _).2.symm
          simp [hne, (hσ_pair_eq (reps s0)).2 hfix]
        · simp [hsw, (hσ_pair_eq (reps s0)).1 hsw, (hpair_inv _).1]
    have hnot_in : ∀ s0 : Fin 4, s0 ≠ r → ¬ (i = reps s0 ∨ i = pairOf (reps s0)) := by
      intro s0 hne hi_s
      have ⟨h1, h2⟩ := hrep_disj s0 r hne
      have ⟨h3, h4⟩ := hrep_disj r s0 hne.symm
      rcases hr_mem with rfl | rfl <;> rcases hi_s with heq | heq
      · exact h3 heq
      · exact h4 heq
      · exact h2 heq.symm
      · have : reps r = reps s0 := by
          have := congrArg pairOf heq; rwa [(hpair_inv _).1, (hpair_inv _).1] at this
        exact h3 this
    unfold candPermC2
    rw [hm0, hm1, hm2, hm3]
    fin_cases r
    · have hr0 : i = reps 0 ∨ i = pairOf (reps 0) := hr_mem
      rw [if_pos hr0]; exact hpair_apply 0 hr0
    · have h0 := hnot_in 0 (by decide)
      have hr1 : i = reps 1 ∨ i = pairOf (reps 1) := hr_mem
      rw [if_neg h0, if_pos hr1]; exact hpair_apply 1 hr1
    · have h0 := hnot_in 0 (by decide); have h1 := hnot_in 1 (by decide)
      have hr2 : i = reps 2 ∨ i = pairOf (reps 2) := hr_mem
      rw [if_neg h0, if_neg h1, if_pos hr2]; exact hpair_apply 2 hr2
    · have h0 := hnot_in 0 (by decide); have h1 := hnot_in 1 (by decide); have h2 := hnot_in 2 (by decide)
      have hr3 : i = reps 3 ∨ i = pairOf (reps 3) := hr_mem
      rw [if_neg h0, if_neg h1, if_neg h2]; exact hpair_apply 3 hr3
  -- Now evaluate the certified mask check and derive a contradiction!
  have hmask_ok := list_all_finRange hmasks_b mask
  rcases Bool.or_eq_true_iff.mp hmask_ok with hdist_fail | hsame_sign
  · rcases List.any_eq_true.mp hdist_fail with ⟨i, _, hi⟩
    rcases List.any_eq_true.mp hi with ⟨j, _, hij⟩
    have hm1 := distSqIvl_sound hq i j
    have hm2 := distSqIvl_sound hq (candPermC2 pairOf reps mask i) (candPermC2 pairOf reps mask j)
    rw [← hσ_eq_cand i, ← hσ_eq_cand j] at hm2 hij
    exact QIvl.ne_of_disjoint hm1 hm2 hij (hdist i j).symm
  · let a := C.tetIdx.1; let b := C.tetIdx.2.1; let c0 := C.tetIdx.2.2.1; let d0 := C.tetIdx.2.2.2
    have hvol : tetDet6 (q (σ a)) (q (σ b)) (q (σ c0)) (q (σ d0)) = -(tetDet6 (q a) (q b) (q c0) (q d0)) := by
      have hfa : q (σ a) = fun d => s * mulVec3 R (reflect3 (q a)) d + t d := funext (hmap a)
      have hfb : q (σ b) = fun d => s * mulVec3 R (reflect3 (q b)) d + t d := funext (hmap b)
      have hfc : q (σ c0) = fun d => s * mulVec3 R (reflect3 (q c0)) d + t d := funext (hmap c0)
      have hfd : q (σ d0) = fun d => s * mulVec3 R (reflect3 (q d0)) d + t d := funext (hmap d0)
      rw [hfa, hfb, hfc, hfd, tetDet6_apply_lin_add, tetDet6_reflect3, hs1, hdetR]; ring
    have hm0 := tetDet6Ivl_sound (hq a) (hq b) (hq c0) (hq d0)
    have hmF := tetDet6Ivl_sound (hq (candPermC2 pairOf reps mask a)) (hq (candPermC2 pairOf reps mask b))
      (hq (candPermC2 pairOf reps mask c0)) (hq (candPermC2 pairOf reps mask d0))
    rw [← hσ_eq_cand a, ← hσ_eq_cand b, ← hσ_eq_cand c0, ← hσ_eq_cand d0] at hmF
    rcases Bool.or_eq_true_iff.mp hsame_sign with hpos | hneg
    · rcases Bool.and_eq_true_iff.mp hpos with ⟨h1, h2⟩
      have h1R : (0 : ℝ) < ((tetDet6Ivl (qBI a) (qBI b) (qBI c0) (qBI d0)).lo : ℝ) := by
        exact_mod_cast of_decide_eq_true h1
      have h2R : (0 : ℝ) < ((tetDet6Ivl (qBI (candPermC2 pairOf reps mask a)) (qBI (candPermC2 pairOf reps mask b))
        (qBI (candPermC2 pairOf reps mask c0)) (qBI (candPermC2 pairOf reps mask d0))).lo : ℝ) := by
        exact_mod_cast of_decide_eq_true h2
      rw [← hσ_eq_cand a, ← hσ_eq_cand b, ← hσ_eq_cand c0, ← hσ_eq_cand d0] at h2R
      linarith [hm0.1, hmF.1]
    · rcases Bool.and_eq_true_iff.mp hneg with ⟨h1, h2⟩
      have h1R : ((tetDet6Ivl (qBI a) (qBI b) (qBI c0) (qBI d0)).hi : ℝ) < 0 := by
        exact_mod_cast of_decide_eq_true h1
      have h2R : ((tetDet6Ivl (qBI (candPermC2 pairOf reps mask a)) (qBI (candPermC2 pairOf reps mask b))
        (qBI (candPermC2 pairOf reps mask c0)) (qBI (candPermC2 pairOf reps mask d0))).hi : ℝ) < 0 := by
        exact_mod_cast of_decide_eq_true h2
      rw [← hσ_eq_cand a, ← hσ_eq_cand b, ← hσ_eq_cand c0, ← hσ_eq_cand d0] at h2R
      linarith [hm0.2, hmF.2]

end Spatial8
