import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
## From finite positivity to mass on the plane

Averaging a finite energy over a diffuse measure on a bounded ball gives
a diagonal term of order n and an off-diagonal term of order n². Sending
the sample size to infinity forces the double integral to be nonnegative.
Only then do we expand the ball. After rescaling its outer variable to
the unit ball, the inner integral tends to the total mass by dominated
convergence. A second dominated convergence argument gives the claim.
-/
noncomputable section
namespace StrictIsing.Plane
open Finset MeasureTheory Filter Metric
open scoped Topology Pointwise Classical

abbrev P := ℝ × ℝ

local instance : Measure.IsAddHaarMeasure (volume : Measure P) := by
  change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod volume)
  infer_instance

private def energy (G : P → ℝ) (s : Finset P) : ℝ :=
  ∑ x ∈ s, ∑ y ∈ s, G (x - y)

private def cross (G : P → ℝ) (x y : P) := G (x - y) + G (y - x)

private theorem add_point (G : P → ℝ) (s : Finset P) (z : P) (hz : z ∉ s) :
    energy G (insert z s) =
      energy G s + G 0 + ∑ x ∈ s, cross G x z := by
  unfold energy cross
  simp only [sum_insert hz, sub_self, sum_add_distrib]
  ring

/-- Integrating new points one at a time avoids constructing a product
probability on arbitrarily long samples. Coincidences occur on null sets. -/
private theorem samples (G : P → ℝ) (hp : ∀ s, 0 ≤ energy G s)
    (μ : Measure P) [IsFiniteMeasure μ] [NoAtoms μ]
    (hm : 0 < μ.real Set.univ)
    (hc : ∀ x, Integrable (cross G x) μ)
    (ha : Integrable (fun x => ∫ z, cross G x z ∂μ) μ)
    (n : ℕ) (s : Finset P) :
    let M := μ.real Set.univ
    let A := fun x => ∫ z, cross G x z ∂μ
    0 ≤ M^2 * energy G s + n * M * (M * G 0 + ∑ x ∈ s, A x) +
      (n:ℝ) * (n - 1 : ℝ) / 2 * ∫ z, A z ∂μ := by
  let M := μ.real Set.univ
  let A := fun x => ∫ z, cross G x z ∂μ
  let q := ∫ z, A z ∂μ
  change 0 ≤ M^2 * energy G s + n * M * (M * G 0 + ∑ x ∈ s, A x) +
    (n:ℝ) * (n - 1 : ℝ) / 2 * q
  induction n generalizing s with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, zero_div, add_zero]
    exact mul_nonneg (sq_nonneg _) (hp s)
  | succ n ih =>
    let C := M^2 * (energy G s + G 0) + n * M * (M * G 0 + ∑ x ∈ s, A x) +
      (n:ℝ) * (n - 1 : ℝ) / 2 * q
    have h : 0 ≤ ∫ z, C + M^2 * (∑ x ∈ s, cross G x z) + (n:ℝ) * M * A z ∂μ := by
      apply integral_nonneg_of_ae
      have hzs : ∀ᵐ z ∂μ, z ∉ s := by
        rw [ae_iff]
        simpa using s.measure_zero μ
      filter_upwards [hzs] with z hz
      have h := ih (insert z s)
      rw [add_point G s z hz, sum_insert hz] at h
      unfold C
      convert h using 1
      ring
    have hi : Integrable (fun z => ∑ x ∈ s, cross G x z) μ :=
      integrable_finset_sum s (fun x _ => hc x)
    have hi' : Integrable (fun z => C + M^2 * (∑ x ∈ s, cross G x z)) μ :=
      (integrable_const C).add (hi.const_mul _)
    have ha' : Integrable A μ := ha
    rw [integral_add hi' (ha'.const_mul _),
      integral_add (integrable_const C) (hi.const_mul _),
      integral_const, smul_eq_mul, integral_const_mul, integral_const_mul,
      integral_finset_sum s (fun x _ => hc x)] at h
    apply nonneg_of_mul_nonneg_left _ hm
    rw [Nat.cast_succ]
    change 0 ≤ M * C + M^2 * (∑ x ∈ s, A x) + (n:ℝ) * M * q at h
    unfold C at h
    change 0 ≤ _ * M
    convert h using 1
    ring

private theorem mean_nonneg (G : P → ℝ) (hp : ∀ s, 0 ≤ energy G s)
    (μ : Measure P) [IsFiniteMeasure μ] [NoAtoms μ]
    (hm : 0 < μ.real Set.univ)
    (hc : ∀ x, Integrable (cross G x) μ)
    (ha : Integrable (fun x => ∫ z, cross G x z ∂μ) μ) :
    0 ≤ ∫ x, ∫ z, cross G x z ∂μ ∂μ := by
  let q := ∫ x, ∫ z, cross G x z ∂μ ∂μ
  let M := μ.real Set.univ
  change 0 ≤ q
  by_contra! hq
  obtain ⟨n,hn⟩ := exists_nat_gt (2 * M * (M * G 0) / -q)
  have he := (div_lt_iff₀ (neg_pos.mpr hq)).mp hn
  have h := samples G hp μ hm hc ha (n+1) ∅
  simp only [energy, sum_empty, Nat.cast_add, Nat.cast_one, mul_zero, zero_add, add_zero] at h
  change 0 ≤ (n + 1 : ℝ) * M * (M * G 0) + (n + 1 : ℝ) * (n + 1 - 1 : ℝ) / 2 * q at h
  have hneg := mul_neg_of_pos_of_neg (show 0 < (n : ℝ) + 1 by positivity)
    (show M * (M * G 0) + n * q / 2 < 0 by linarith only [he])
  linarith only [h,hneg]

private theorem ball_average (G : P → ℝ) (hp : ∀ s, 0 ≤ energy G s)
    (hg : Continuous G) {R : ℝ} (hr : 0 < R) :
    0 ≤ ∫ x in ball (0 : P) R, ∫ y in ball (0 : P) R, G (x - y) := by
  let μ : Measure P := volume.restrict (ball 0 R)
  haveI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hm : 0 < μ.real Set.univ := by
    rw [Measure.real_def, Measure.restrict_apply_univ]
    exact ENNReal.toReal_pos (measure_ball_pos _ _ hr).ne' measure_ball_lt_top.ne
  have hi : ∀ f : P → ℝ, Continuous f → Integrable f μ := by
    intro f hf
    exact (hf.continuousOn.integrableOn_compact
      (isCompact_closedBall (0:P) R)).mono_set ball_subset_closedBall
  have hxy : ∀ x, Integrable (fun z => G (x - z)) μ :=
    fun x => hi _ (hg.comp (continuous_const.sub continuous_id))
  have hyx : ∀ x, Integrable (fun z => G (z - x)) μ :=
    fun x => hi _ (hg.comp (continuous_id.sub continuous_const))
  have hj : Integrable (Function.uncurry (fun x z => G (x - z))) (μ.prod μ) := by
    unfold μ
    rw [Measure.prod_restrict]
    have h : Continuous (Function.uncurry (fun x z => G (x - z))) :=
      hg.comp (continuous_fst.sub continuous_snd)
    exact (h.continuousOn.integrableOn_compact
      ((isCompact_closedBall (0:P) R).prod (isCompact_closedBall (0:P) R))).mono_set
        (Set.prod_mono ball_subset_closedBall ball_subset_closedBall)
  have hs : (fun x => ∫ z, cross G x z ∂μ) =
      fun x => (∫ z, G (x - z) ∂μ) + (∫ z, G (z - x) ∂μ) := by
    funext x
    exact integral_add (hxy x) (hyx x)
  have hl : Integrable (fun x => ∫ z, G (x - z) ∂μ) μ := hj.integral_prod_left
  have hr' : Integrable (fun x => ∫ z, G (z - x) ∂μ) μ := hj.integral_prod_right
  have h := mean_nonneg G hp μ hm (fun x => (hxy x).add (hyx x)) (by
    rw [hs]
    exact hl.add hr')
  rw [hs, integral_add hl hr', ← integral_integral_swap hj] at h
  change 0 ≤ ∫ x, ∫ z, G (x - z) ∂μ ∂μ
  linarith only [h]

private def window (R : ℝ) (x : P) := {z : P | R • x - z ∈ ball (0 : P) R}

private theorem window_meas (R : ℝ) (x : P) : MeasurableSet (window R x) :=
  measurableSet_ball.preimage (measurable_const.sub measurable_id)

private def inner (G : P → ℝ) (R : ℝ) (x : P) :=
  ∫ y in ball (0 : P) R, G (R • x - y)

private theorem inner_eq (G : P → ℝ) (R : ℝ) (x : P) :
    inner G R x = ∫ z, (window R x).indicator G z := by
  rw [← integral_sub_left_eq_self _ volume (R • x)]
  unfold inner
  rw [← integral_indicator measurableSet_ball]
  apply integral_congr_ae
  filter_upwards with z
  simp only [Set.indicator_apply, window, Set.mem_setOf, sub_sub_cancel]

private theorem inner_bound (G : P → ℝ) (hi : Integrable G) (R : ℝ) (x : P) :
    ‖inner G R x‖ ≤ ∫ z, ‖G z‖ := by
  rw [inner_eq]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hi.norm ?_)
  filter_upwards with z
  change ‖(window R x).indicator G z‖ ≤ ‖G z‖
  simp only [Set.indicator_apply]
  split <;> simp

private theorem inner_limit (G : P → ℝ) (hi : Integrable G)
    {x : P} (hx : x ∈ ball (0 : P) 1) :
    Tendsto (fun n : ℕ => inner G (n:ℝ) x) atTop (𝓝 (∫ z, G z)) := by
  simp_rw [inner_eq]
  refine tendsto_integral_of_dominated_convergence (fun z => ‖G z‖)
    (fun n => (hi.indicator (window_meas n x)).aestronglyMeasurable) hi.norm ?_ ?_
  · intro n
    filter_upwards with z
    simp only [Set.indicator_apply]
    split <;> simp
  · filter_upwards with z
    apply tendsto_const_nhds.congr'
    rw [mem_ball, dist_zero_right] at hx
    have h : ∀ᶠ n : ℕ in atTop, ‖z‖ / (1 - ‖x‖) < (n:ℝ) :=
      tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
    filter_upwards [h] with n hn
    symm
    apply Set.indicator_of_mem
    change (n:ℝ) • x - z ∈ ball (0 : P) n
    rw [mem_ball, dist_zero_right]
    refine (norm_sub_le _ _).trans_lt ?_
    rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
    linarith only [(div_lt_iff₀ (sub_pos.mpr hx)).mp hn]

/-- Integrable continuous kernels with nonnegative unweighted finite
energies have nonnegative total mass. -/
theorem integral_nonneg_of_finite (G : P → ℝ) (hg : Continuous G) (hi : Integrable G)
    (hp : ∀ s : Finset P, 0 ≤ ∑ x ∈ s, ∑ y ∈ s, G (x - y)) :
    0 ≤ ∫ z, G z := by
  haveI : IsFiniteMeasure ((volume : Measure P).restrict (ball 0 1)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have lim : Tendsto (fun n : ℕ => ∫ x in ball (0 : P) 1, inner G (n:ℝ) x)
      atTop (𝓝 (∫ _x in ball (0 : P) 1, ∫ z, G z)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => ∫ z, ‖G z‖)
      ?_ (integrable_const _) (fun n => Eventually.of_forall (inner_bound G hi n)) ?_
    · intro n
      have h : Continuous (Function.uncurry (fun x z => G ((n:ℝ) • x - z))) :=
        hg.comp ((continuous_const.smul continuous_fst).sub continuous_snd)
      exact h.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      exact inner_limit G hi hx
  have h : 0 ≤ ∫ _x in ball (0 : P) 1, ∫ z, G z := by
    refine ge_of_tendsto lim ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hr : 0 < (n : ℝ) := by exact_mod_cast hn
    unfold inner
    rw [Measure.setIntegral_comp_smul_of_pos volume
      (fun x => ∫ y in ball (0 : P) (n:ℝ), G (x - y)) _ hr,
      _root_.smul_ball hr.ne', smul_zero, mul_one, Real.norm_of_nonneg hr.le, smul_eq_mul]
    exact mul_nonneg (by positivity) (ball_average G hp hg hr)
  rw [setIntegral_const, smul_eq_mul] at h
  exact nonneg_of_mul_nonneg_right h
    (ENNReal.toReal_pos (measure_ball_pos _ _ (by norm_num : (0:ℝ) < 1)).ne'
      measure_ball_lt_top.ne)

/-- Positive definiteness on arbitrary finite supports suffices. -/
theorem integral_nonneg_of_posDef (G : P → ℝ) (hg : Continuous G) (hi : Integrable G)
    (hp : ∀ (s : Finset P) (w : P → ℝ),
      0 ≤ ∑ x ∈ s, ∑ y ∈ s, w x * w y * G (x - y)) :
    0 ≤ ∫ z, G z := by
  apply integral_nonneg_of_finite G hg hi
  intro s
  simpa only [one_mul] using hp s (fun _ => 1)

end StrictIsing.Plane
