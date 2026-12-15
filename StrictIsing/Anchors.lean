import StrictIsing.Geometry

/-! Estimates for the moving outer marks. -/
noncomputable section
namespace StrictIsing.Cubic
open Filter
open scoped Topology

variable {K R h : ℕ → ℝ} {A : ℝ}

theorem anchor_dist {r : ℝ} (hr : 2 ≤ r) :
    (1/2 ≤ separation 0 (third r) r ∧ separation 0 (third r) r ≤ 3) ∧
    (1/2 ≤ separation (-third r) (third r) r ∧ separation (-third r) (third r) r ≤ 3) ∧
    (1/2 ≤ separation (-third r) 0 r ∧ separation (-third r) 0 r ≤ 3) := by
  have hp : 0 < r := by linarith
  have hu := Nat.floor_le hp.le
  have hl := Nat.lt_floor_add_one r
  have hnn : (0 : ℝ) ≤ ⌊r⌋₊ := by positivity
  norm_num [separation, Fin.sum_univ_succ, third, show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 2 by decide, Real.sqrt_sq_eq_abs,
    abs_of_nonneg hnn, abs_of_nonpos (by linarith : -(⌊r⌋₊ : ℝ) - ⌊r⌋₊ ≤ 0),
    le_div_iff₀ hp, div_le_iff₀ hp]
  repeat' first | constructor | linarith

theorem outer_bound (ha : 0 < A) (hc : Coulomb K R h A) {L : ℝ} (hl : 3 ≤ L) :
    ∀ᶠ n in atTop, ∀ x y, 1/2 ≤ separation x y (R n) → separation x y (R n) ≤ L →
      pair (K n) x y / h n ≤ 2*A / separation x y (R n) := by
  have hp : 0 < L := by linarith
  filter_upwards [hc (1/2) L (A/L) (by norm_num) (by linarith) (by positivity)] with n he
  intro x y h1 h2
  have hu := (abs_lt.mp (he _ _ h1 h2)).2
  have hb := div_le_div_of_nonneg_left ha.le (by linarith : 0 < separation x y (R n)) h2
  rw [mul_div_assoc]
  linarith

theorem anchor_bound (ha : 0 < A) (hs : BubbleScales bubble Kχ K R h)
    (hc : Coulomb K R h A) :
    ∀ᶠ n in atTop,
      pair (K n) 0 (third (R n)) / h n ≤ 4*A ∧
      pair (K n) (-third (R n)) (third (R n)) / h n ≤ 4*A ∧
      pair (K n) (-third (R n)) 0 / h n ≤ 4*A := by
  filter_upwards [hs.2.1.eventually (eventually_ge_atTop 2), outer_bound ha hc le_rfl]
    with n hr he
  obtain ⟨p,q,s⟩ := anchor_dist hr
  have hb (x y : Site) (d : 1/2 ≤ separation x y (R n) ∧ separation x y (R n) ≤ 3) :
      pair (K n) x y / h n ≤ 4*A := by
    refine (he x y d.1 d.2).trans ?_
    have h1 := div_le_div_of_nonneg_left (by positivity : 0 ≤ 2*A)
      (by norm_num : (0:ℝ) < 1/2) d.1
    linarith
  exact ⟨hb _ _ p,hb _ _ q,hb _ _ s⟩

theorem pair_product_zero (hs : BubbleScales bubble Kχ K R h)
    {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0)) {x y : ℕ → Site}
    (hv : ∀ᶠ n in atTop, pair (K n) (x n) (y n) / h n ≤ 4*A) :
    Tendsto (fun n => u n * (pair (K n) (x n) (y n) / h n)) atTop (𝓝 0) := by
  have ht : Tendsto (fun n => |u n| * (4*A)) atTop (𝓝 0) := by
    simpa using hu.abs.mul_const (4*A)
  have he : ∀ᶠ n in atTop, |u n * (pair (K n) (x n) (y n) / h n)| ≤ |u n| * (4*A) := by
    filter_upwards [hv] with n hn
    rw [abs_mul, abs_of_nonneg (div_nonneg (pair_bounds (hs.1 n).1 (x n) (y n)).1
      (hs.1 n).2.2.2.le)]
    exact mul_le_mul_of_nonneg_left hn (abs_nonneg _)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using ht.neg) ht
    (he.mono fun _ h' => (abs_le.mp h').1) (he.mono fun _ h' => (abs_le.mp h').2)

end StrictIsing.Cubic
