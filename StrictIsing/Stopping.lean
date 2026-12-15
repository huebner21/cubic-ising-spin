import StrictIsing.Newton

/-!
## A stopping estimate for a finite tree of spherical averages

The state may store a vertex's entire history. A stopped branch retains
its mass at later levels. For a sphere of radius ρ/4 centered at transverse
radius ρ, the transverse square increases in mean by ρ²/24, and log ρ
is harmonic on the ball. We use these moment properties as hypotheses.
No probability space or continuum limiting argument is needed here.
-/
noncomputable section
namespace StrictIsing.Cubic
open Finset
open scoped Classical

def activeMass {ι : Type*} (δ T : ℝ) (s : Finset ι) (w ρ : ι → ℝ) :=
  ∑ i ∈ s, if δ < ρ i ∧ ρ i < T then w i else 0

/-- Finite-level moment data. Both a hit of the inner cylinder and a hit
of the outer cylinder remove a particle from the active mass. -/
structure StoppedTree (ι : Type*) (δ T r : ℝ) (N : ℕ) where
  s : ℕ → Finset ι
  w : ℕ → ι → ℝ
  ρ : ι → ℝ
  nonneg : ∀ n ≤ N, ∀ i ∈ s n, 0 ≤ w n i
  prob : ∀ n ≤ N, (∑ i ∈ s n, w n i) = 1
  radii : ∀ i ∈ s N, 0 < ρ i ∧ ρ i ≤ 5*T/4
  start : (∑ i ∈ s 0, w 0 i * Real.log (ρ i)) = Real.log r
  harmonic : ∀ n < N, (∑ i ∈ s (n+1), w (n+1) i * Real.log (ρ i)) =
    ∑ i ∈ s n, w n i * Real.log (ρ i)
  stopping : ∀ n < N, activeMass δ T (s (n+1)) (w (n+1)) ρ ≤
    activeMass δ T (s n) (w n) ρ
  growth : ∀ n < N, (∑ i ∈ s n, w n i * ρ i ^ 2) +
    δ ^ 2 / 24 * activeMass δ T (s n) (w n) ρ ≤
    ∑ i ∈ s (n+1), w (n+1) i * ρ i ^ 2

namespace StoppedTree
variable {ι : Type*} {δ T r : ℝ} {N : ℕ} (p : StoppedTree ι δ T r N)

theorem log_final : (∑ i ∈ p.s N, p.w N i * Real.log (p.ρ i)) = Real.log r := by
  suffices hh : ∀ n ≤ N, (∑ i ∈ p.s n, p.w n i * Real.log (p.ρ i)) = Real.log r from
    hh N le_rfl
  intro n
  induction n with
  | zero => exact fun _ => p.start
  | succ n ih =>
    intro hn
    exact (p.harmonic n hn).trans (ih (Nat.le_of_succ_le hn))

theorem active_bound :
    (N : ℝ) * (δ ^ 2 / 24) * activeMass δ T (p.s N) (p.w N) p.ρ ≤ (5*T/4)^2 := by
  have hh : ∀ n ≤ N, (n : ℝ) * (δ^2/24) * activeMass δ T (p.s n) (p.w n) p.ρ ≤
      ∑ i ∈ p.s n, p.w n i * p.ρ i ^ 2 := by
    intro n
    induction n with
    | zero =>
      intro hn
      simp only [Nat.cast_zero, zero_mul]
      exact sum_nonneg fun i hi => mul_nonneg (p.nonneg _ hn i hi) (sq_nonneg _)
    | succ n ih =>
      intro hn
      apply le_trans (mul_le_mul_of_nonneg_left (p.stopping n hn) (by positivity))
      refine le_trans ?_ (p.growth n hn)
      rw [Nat.cast_succ, add_mul, one_mul, add_mul]
      exact add_le_add (ih (Nat.le_of_succ_le hn)) le_rfl
  refine (hh N le_rfl).trans ?_
  calc
    _ ≤ ∑ i ∈ p.s N, p.w N i * (5*T/4)^2 := by
      exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (p.radii i hi).1.le (p.radii i hi).2 2) (p.nonneg N le_rfl i hi)
    _ = _ := by rw [← sum_mul, p.prob N le_rfl, one_mul]

theorem low_bound :
    (∑ i ∈ (p.s N).filter (fun i => p.ρ i ≤ δ), p.w N i) *
      (Real.log (5*T/4) - Real.log δ) ≤ Real.log (5*T/4) - Real.log r := by
  rw [sum_mul]
  calc
    _ ≤ ∑ i ∈ p.s N, p.w N i * (Real.log (5*T/4) - Real.log (p.ρ i)) := by
      rw [sum_filter]
      refine sum_le_sum fun i hi => ?_
      split
      · rename_i h
        exact mul_le_mul_of_nonneg_left
          (sub_le_sub_left (Real.log_le_log (p.radii i hi).1 h) _) (p.nonneg N le_rfl i hi)
      · exact mul_nonneg (p.nonneg N le_rfl i hi)
          (sub_nonneg.mpr (Real.log_le_log (p.radii i hi).1 (p.radii i hi).2))
    _ = _ := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, p.prob N le_rfl, one_mul, p.log_final]

/-- Terminal mass pushed onto the grid. Distinct states may round to the same site. -/
def terminal (grid : ι → Site) (x : Site) :=
  ∑ i ∈ p.s N with grid i = x, p.w N i

/-- Sufficient inequalities for a prescribed cost. Fix T first, then δ,
then the number N of levels. The high-radius cost allows for rounding. -/
theorem terminal_cost {ε R : ℝ} (hδ : 0 < δ) (hT : δ < T) (hN : 0 < N)
    (high : 2/T ≤ ε/3)
    (low : Real.log (5*T/4) - Real.log r ≤
      (ε/6) * (Real.log (5*T/4) - Real.log δ))
    (late : (5*T/4)^2 ≤ (N : ℝ) * (δ^2/24) * (ε/6))
    (grid : ι → Site) (U : Finset Site) (hU : ∀ i ∈ p.s N, grid i ∈ U)
    (hmin : ∀ i ∈ p.s N, 1/2 ≤ farRadius R (grid i))
    (hfar : ∀ i ∈ p.s N, T ≤ p.ρ i → T/2 ≤ farRadius R (grid i)) :
    (∑ x ∈ U, p.terminal grid x / farRadius R x) ≤ ε := by
  have ht := hδ.trans hT
  have hlo : (∑ i ∈ (p.s N).filter (fun i => p.ρ i ≤ δ), p.w N i) ≤ ε/6 := by
    have hg : Real.log δ < Real.log (5*T/4) := Real.log_lt_log hδ (by linarith)
    exact le_of_mul_le_mul_right (p.low_bound.trans low) (sub_pos.mpr hg)
  have hac : activeMass δ T (p.s N) (p.w N) p.ρ ≤ ε/6 :=
    le_of_mul_le_mul_left (p.active_bound.trans late) (by positivity)
  have he : (∑ x ∈ U, p.terminal grid x / farRadius R x) =
      ∑ i ∈ p.s N, p.w N i / farRadius R (grid i) := by
    rw [← sum_fiberwise_of_maps_to hU (fun i => p.w N i / farRadius R (grid i))]
    refine sum_congr rfl fun x _ => ?_
    unfold terminal
    rw [Finset.sum_div]
    exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
  rw [he]
  refine le_trans (b := (∑ i ∈ p.s N, p.w N i) * (2/T) +
    (∑ i ∈ (p.s N).filter (fun i => p.ρ i ≤ δ), p.w N i) * 2 +
    activeMass δ T (p.s N) (p.w N) p.ρ * 2) ?_ ?_
  · unfold activeMass
    rw [sum_filter, sum_mul, sum_mul, sum_mul, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    have hw := p.nonneg N le_rfl i hi
    have hb : p.w N i / farRadius R (grid i) ≤ p.w N i * 2 := by
      exact (div_le_div_of_nonneg_left hw (by norm_num : (0:ℝ) < 1/2)
        (hmin i hi)).trans_eq (by ring)
    have hnn : 0 ≤ p.w N i * (2/T) := by positivity
    by_cases h : p.ρ i ≤ δ
    · rw [if_pos h, if_neg (fun h' => h.not_gt h'.1)]
      linarith
    rw [if_neg h]
    by_cases hh : p.ρ i < T
    · rw [if_pos ⟨lt_of_not_ge h,hh⟩]
      linarith
    rw [if_neg (fun h' => hh h'.2), zero_mul, add_zero, add_zero]
    exact (div_le_div_of_nonneg_left hw (half_pos ht)
      (hfar i hi (le_of_not_gt hh))).trans_eq (by ring)
  · rw [p.prob N le_rfl, one_mul]
    linarith only [high,hlo,hac]


/-- The three tolerance conditions can be met for any positive starting radius.
Neither the number of grid points nor the lattice scale enters the choice. -/
theorem parameters {ε r : ℝ} (he : 0 < ε) (hr : 0 < r) :
    ∃ (T δ : ℝ) (N : ℕ), 0 < δ ∧ δ < r ∧ r < T ∧ 0 < N ∧
      2/T ≤ ε/3 ∧
      Real.log (5*T/4) - Real.log r ≤ (ε/6) * (Real.log (5*T/4) - Real.log δ) ∧
      (5*T/4)^2 ≤ (N : ℝ) * (δ^2/24) * (ε/6) := by
  let T := max (r+1) (2/(ε/3))
  have hrT : r < T := lt_of_lt_of_le (by linarith : r < r+1) (le_max_left _ _)
  have ht := hr.trans hrT
  let B := Real.log (5*T/4)
  let δ := min (r/2) (Real.exp (B - (B - Real.log r)/(ε/6)))
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : δ < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hg : Real.log δ ≤ B - (B - Real.log r)/(ε/6) := by
    exact (Real.log_le_log hd (min_le_right _ _)).trans_eq (Real.log_exp _)
  let q := (δ ^ 2 / 24) * (ε/6)
  have hq : 0 < q := by unfold q; positivity
  obtain ⟨N,hN⟩ := exists_nat_gt ((5*T/4)^2 / q)
  have hn : (0:ℝ) < N := lt_trans (by positivity) hN
  refine ⟨T,δ,N,hd,hd',hrT,by exact_mod_cast hn,?_,?_,?_⟩
  · rw [div_le_iff₀ ht, mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < ε/3)).mp (le_max_right _ _)
  · rw [mul_comm (ε/6), ← div_le_iff₀ (by positivity : 0 < ε/6)]
    change (B - Real.log r)/(ε/6) ≤ B - Real.log δ
    linarith
  · rw [mul_assoc]
    exact (div_lt_iff₀ hq).mp hN |>.le


private theorem coord {R : ℝ} (hR : 0 < R) (x y : Site) (i : Fin 3) :
    |(x i : ℝ) - y i| ≤ separation x y R * R := by
  unfold separation
  rw [div_mul_cancel₀ _ hR.ne']
  have hs := Finset.single_le_sum (f := fun j => ((x j : ℝ) - y j)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hs

theorem far_min {R : ℝ} (hR : 2 ≤ R) (x : Site) : 1/2 ≤ farRadius R x := by
  have hp : 0 < R := by linarith
  have a := (coord hp x (-third R) 2).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ (separation x (third R) R)) hp.le)
  have b := (coord hp x (third R) 2).trans
    (mul_le_mul_of_nonneg_right (le_max_right (separation x (-third R) R) _) hp.le)
  change |(x 2 : ℝ) - ((-third R) 2 : ℝ)| ≤ farRadius R x * R at a
  change |(x 2 : ℝ) - ((third R) 2 : ℝ)| ≤ farRadius R x * R at b
  simp only [Pi.neg_apply, third, if_true, Int.cast_neg, Int.cast_natCast] at a b
  apply le_of_mul_le_mul_right _ hp
  linarith only [(abs_le.mp a).2, (abs_le.mp b).1, Nat.lt_floor_add_one R, hR]

theorem far_coord {R : ℝ} (hR : 0 < R) (x : Site) (i : Fin 3) (hi : i ≠ 2) :
    |(x i : ℝ)| / R ≤ farRadius R x := by
  apply (div_le_iff₀ hR).mpr
  have b := (coord hR x (third R) i).trans
    (mul_le_mul_of_nonneg_right (le_max_right (separation x (-third R) R) _) hR.le)
  rwa [show third R i = 0 by simp [third,hi], Int.cast_zero,sub_zero] at b


/-- Only one transverse coordinate has to witness a high-radius stop after rounding. -/
theorem grid_cost {ε R : ℝ} (hδ : 0 < δ) (hT : δ < T) (hN : 0 < N)
    (high : 2/T ≤ ε/3)
    (low : Real.log (5*T/4) - Real.log r ≤
      (ε/6) * (Real.log (5*T/4) - Real.log δ))
    (late : (5*T/4)^2 ≤ (N : ℝ) * (δ^2/24) * (ε/6))
    (hR : 2 ≤ R) (grid : ι → Site) (U : Finset Site) (hU : ∀ i ∈ p.s N, grid i ∈ U)
    (hg : ∀ i ∈ p.s N, T ≤ p.ρ i →
      ∃ j : Fin 3, j ≠ 2 ∧ T/2 ≤ |(grid i j : ℝ)| / R) :
    (∑ x ∈ U, p.terminal grid x / farRadius R x) ≤ ε := by
  refine p.terminal_cost hδ hT hN high low late grid U hU (fun _ _ => far_min hR _) ?_
  intro i hi h
  obtain ⟨j, hj, hj'⟩ := hg i hi h
  exact hj'.trans (far_coord (by linarith : 0 < R) _ j hj)

end StoppedTree
end StrictIsing.Cubic
