import StrictIsing.QuadDef

/-! Euclidean comparisons for the rounded and unrounded quadratures. -/
noncomputable section
namespace StrictIsing.Cubic.Quad
open Finset
open scoped Classical

def D (x y : Pt) : ℝ := Real.sqrt (sqD x y)
def lattice (R : ℝ) (x : Pt) : Site := fun i => ⌊R * x i⌋
def realPoint (R : ℝ) (z : Site) : Pt := fun i => (z i : ℝ) / R

theorem D_coord (x y : Pt) (j : Fin 3) : |x j - y j| ≤ D x y := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (single_le_sum (f := fun i => (x i - y i)^2)
    (fun _ _ => sq_nonneg _) (mem_univ j))

theorem D_symm (x y : Pt) : D x y = D y x := by
  unfold D sqD
  congr 1
  exact sum_congr rfl fun _ _ => by ring

theorem D_triangle (x y z : Pt) : D x z ≤ D x y + D y z := by
  let f (i : Fin 3) : ℝ := x i - y i
  let g (i : Fin 3) : ℝ := y i - z i
  have hf : 0 ≤ ∑ i, f i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  have hg : 0 ≤ ∑ i, g i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  have he : (∑ i, (x i - z i) ^ 2) =
      (∑ i, f i ^ 2) + (∑ i, g i ^ 2) + 2 * ∑ i, f i * g i := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by unfold f g; ring
  have hh : (∑ i, f i * g i) ≤ Real.sqrt (∑ i, f i ^ 2) * Real.sqrt (∑ i, g i ^ 2) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt hf, Real.sq_sqrt hg]
    exact sum_mul_sq_le_sq_mul_sq _ _ _
  unfold D sqD
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity, ?_⟩
  change _ ≤ (Real.sqrt (∑ i, f i ^ 2) + Real.sqrt (∑ i, g i ^ 2)) ^ 2
  rw [he, add_sq, Real.sq_sqrt hf, Real.sq_sqrt hg]
  linarith only [hh]

theorem D_grid {R : ℝ} (hr : 0 < R) (x y : Site) :
    D (realPoint R x) (realPoint R y) = separation x y R := by
  unfold D sqD realPoint separation
  simp_rw [← sub_div, div_pow]
  rw [← sum_div, Real.sqrt_div (sum_nonneg (fun _ _ => sq_nonneg _)), Real.sqrt_sq hr.le]

theorem rounding {R : ℝ} (hr : 0 < R) (x : Pt) (j : Fin 3) :
    |realPoint R (lattice R x) j - x j| ≤ 1 / R := by
  unfold realPoint lattice
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ hr,add_mul,neg_mul,div_mul_cancel₀ _ hr.ne']
    linarith [Int.lt_floor_add_one (R * x j)]
  · rw [sub_le_iff_le_add, div_le_iff₀ hr, add_mul,div_mul_cancel₀ _ hr.ne']
    linarith [Int.floor_le (R * x j)]

theorem D_round {R : ℝ} (hr : 0 < R) (x : Pt) :
    D (realPoint R (lattice R x)) x ≤ 2/R := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, (sum_le_sum (s := Finset.univ)
    (fun j _ => sq_le_sq' (abs_le.mp (rounding hr x j)).1 (abs_le.mp (rounding hr x j)).2)).trans ?_⟩
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  field_simp
  norm_num

theorem kernel_round {R d : ℝ} (hr : 0 < R) (hd : 0 < d) {x : Pt} {y : Site}
    (hs : d ≤ separation (lattice R x) y R) (hx : d ≤ D x (realPoint R y)) :
    |(separation (lattice R x) y R)⁻¹ - kernel (realPoint R y) x| ≤ (2/d^2)/R := by
  rw [← D_grid hr] at hs ⊢
  let a := realPoint R (lattice R x)
  let b := realPoint R y
  have h : |D x b - D a b| ≤ 2/R := by
    have e : D a x ≤ 2/R := D_round hr x
    have f := D_triangle x a b
    rw [D_symm x a] at f
    exact abs_le.mpr ⟨by linarith [D_triangle a x b],by linarith⟩
  have ha : 0 < D a b := hd.trans_le hs
  have hb : 0 < D x b := hd.trans_le hx
  change |(D a b)⁻¹ - (D x b)⁻¹| ≤ _
  rw [show (D a b)⁻¹ - (D x b)⁻¹ = (D x b - D a b)/(D a b * D x b) by field_simp,
    abs_div, abs_of_pos (mul_pos ha hb),div_right_comm]
  exact (div_le_div_of_nonneg_right h (mul_pos ha hb).le).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by rw [sq]; exact mul_le_mul hs hx hd.le ha.le))

theorem rho_square (x : Pt) : rho x ^ 2 = x 0 ^ 2 + x 1 ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem dominant (x : Pt) :
    2/3 * rho x ≤ |x 0| ∨ 2/3 * rho x ≤ |x 1| := by
  have h := rho_square x
  by_contra! hlt
  have a := pow_lt_pow_left₀ hlt.1 (abs_nonneg _) (by decide : (2 : ℕ) ≠ 0)
  have b := pow_lt_pow_left₀ hlt.2 (abs_nonneg _) (by decide : (2 : ℕ) ≠ 0)
  rw [sq_abs] at a b
  linarith [sq_nonneg (rho x)]

theorem near_coord {x u : Pt} (h : sqD u x ≤ (rho x / 4)^2) (j : Fin 3) :
    |u j - x j| ≤ rho x / 4 :=
  (D_coord _ _ _).trans ((Real.sqrt_le_sqrt h).trans_eq
    (Real.sqrt_sq (div_nonneg (Real.sqrt_nonneg _) (by norm_num))))

theorem rho_near {x u : Pt} (hx : 0 < rho x) (h : sqD u x ≤ (rho x / 4)^2) :
    0 < rho u := by
  have e (i : Fin 3) (hi : 2/3 * rho x ≤ |x i|) : u i ≠ 0 := by
    intro he
    have hu := near_coord h i
    rw [he, zero_sub, abs_neg] at hu
    linarith
  apply Real.sqrt_pos.mpr
  rcases dominant x with a | b
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (e 0 a)) (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (e 1 b))

end StrictIsing.Cubic.Quad
