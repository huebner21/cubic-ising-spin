import StrictIsing.Spatial
import StrictIsing.Comparison

/-!
## Radial profiles of spatial limits

The profile parameter is squared distance. Sampling on the positive first
axis preserves the lattice coordinate order, even after flooring. The case
of zero coupling uses the exact independent-spin correlation.
-/
noncomputable section
namespace StrictIsing.Cubic
open Filter Set IsingModel IsingModel.Ambient
open scoped symmDiff Topology Classical

namespace AxisProfile

private def axis (t : Ioi (0 : ℝ)) : Punctured :=
  ⟨fun i => if i = 0 then Real.sqrt t else 0, by
    intro he
    have hz : Real.sqrt t = 0 := congrFun he 0
    exact (Real.sqrt_pos_of_pos t.property).ne' hz⟩

private theorem axis_continuous : Continuous axis := by
  apply Continuous.subtype_mk
  refine continuous_pi fun i => ?_
  by_cases h : i = 0
  · simp only [h, if_true]
    exact Real.continuous_sqrt.comp continuous_subtype_val
  · simp only [if_neg h]
    exact continuous_const

private theorem compare {k : ℝ} (hk : 0 ≤ k) {x y : Site} (h : ∀ i, |y i| ≤ |x i|) :
    pair k 0 x ≤ pair k 0 y := by
  rcases hk.eq_or_lt with rfl | hpos
  · by_cases hx : (0 : Site) = x
    · have hy : (0 : Site) = y := by
        ext i
        have hi := h i
        rw [← hx, Pi.zero_apply, abs_zero] at hi
        exact (abs_nonpos_iff.mp hi).symm
      rw [← hx, ← hy]
    have ha : (({0} : Finset Site) ∆ {x}).Nonempty := ⟨0, by simp [symmDiff,hx]⟩
    exact (correlationInfinite_beta_zero_vanish (latticeGraph 3)
      (cubicExhaustion 3) 1 0 _ ha).le.trans (pair_bounds le_rfl 0 y).1
  · exact Folding.compare_abs hpos h

private theorem grid_order {a b : Ioi (0:ℝ)} (hab : (a:ℝ) ≤ b) {R : ℝ} (hr : 0 < R)
    (i : Fin 3) : |grid R (axis a) i| ≤ |grid R (axis b) i| := by
  by_cases h : i = 0
  · simp only [grid, axis, h, if_true]
    rw [abs_of_nonneg (Int.floor_nonneg.mpr (mul_nonneg hr.le (Real.sqrt_nonneg _))),
      abs_of_nonneg (Int.floor_nonneg.mpr (mul_nonneg hr.le (Real.sqrt_nonneg _)))]
    exact Int.floor_mono (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hab) hr.le)
  · simp [grid,axis,h]

end AxisProfile
open AxisProfile

/-- All analytic hypotheses of the polar mass formula follow from radiality
of an actual spatial limit. No normalization beyond the spatial envelope
is required. -/
theorem SpatialLimit.profile_properties {K R h : ℕ → ℝ} {f : Punctured → ℝ} {F : ℝ → ℝ}
    (hf : SpatialLimit K R h f) (rad : ∀ x : Punctured, f x = F (∑ i, x.val i^2)) :
    ContinuousOn F (Ioi 0) ∧ (∀ t, 0 < t → 0 ≤ F t) ∧ AntitoneOn F (Ioi 0) ∧
      Tendsto F atTop (𝓝 0) := by
  have he (t : Ioi (0:ℝ)) : f (axis t) = F t := by
    rw [rad, Fin.sum_univ_three]
    simp [axis, Real.sq_sqrt t.property.le]
  have hn (t : ℝ) (ht : 0 < t) : 0 ≤ F t :=
    (hf.envelope (axis ⟨t,ht⟩)).1.trans_eq (he _)
  refine ⟨?_,hn,?_,?_⟩
  · apply continuousOn_iff_continuous_restrict.mpr
    exact (hf.continuous.comp axis_continuous).congr he
  · intro a ha b hb hab
    rw [← he ⟨b,hb⟩, ← he ⟨a,ha⟩]
    have ht (x : Punctured) := hf.convergence.tendstoLocallyUniformlyOn.tendsto_at
      (Set.mem_univ x)
    refine le_of_tendsto_of_tendsto' (ht _) (ht _) fun n => ?_
    obtain ⟨hk,_,hr,hh⟩ := hf.scales.1 n
    exact div_le_div_of_nonneg_right (compare hk (grid_order hab hr)) hh.le
  · have hh : Tendsto (fun t : ℝ => 21 / Real.sqrt t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
      ((eventually_gt_atTop 0).mono hn) ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    rw [← he ⟨t,ht⟩]
    refine (hf.envelope _).2.trans (div_le_div_of_nonneg_left (by norm_num)
      (Real.sqrt_pos_of_pos ht) ?_)
    exact (le_abs_self (Real.sqrt t)).trans (by
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm (axis ⟨t,ht⟩).val 0)

end StrictIsing.Cubic
