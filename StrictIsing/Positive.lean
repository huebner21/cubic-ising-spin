import StrictIsing.Shells

/-!
# Positivity from the mirror representations

The axial Stieltjes representations and one permutation suffice to prove
nonnegativity off the origin. No Fourier positivity hypothesis is needed.
-/

namespace StrictIsing

open MeasureTheory Filter Set
open scoped Topology
noncomputable section

/-- A Stieltjes slice is nonnegative, including at the transverse point
where the integral identity itself is not assumed. -/
theorem StieltjesSlice.nonneg {a b : ℝ} {G : ℝ → ℝ}
    (S : StieltjesSlice a b G) (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    0 ≤ G t := by
  obtain ⟨hc, μ, _, hs, repr⟩ := S
  have hoff (u : ℝ) (hu : u ≠ 0) : 0 ≤ G u := by
    rw [repr u hu]
    apply integral_nonneg_of_ae
    filter_upwards [hs] with s h
    exact div_nonneg zero_le_one (by positivity)
  by_cases ht : t = 0
  · subst t
    haveI : (nhdsWithin (0:ℝ) (Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    have hlim := tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0:ℝ)) hc.tendsto
    have hprod : 0 ≤ (b*0^2+a) * G 0 := by
      apply ge_of_tendsto hlim
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact mul_nonneg (by positivity) (hoff u (ne_of_gt hu))
    by_contra! hneg
    exact (mul_neg_of_pos_of_neg (by positivity : 0 < b*0^2+a) hneg).not_ge hprod
  · exact hoff t ht

/-- At every punctured frequency there is an axial line through the point
whose transverse distance from zero is positive. -/
theorem MirrorLines.nonneg {F : ℝ → ℝ → ℝ → ℝ} (S : MirrorLines F)
    (x y z : ℝ) (hp : 0 < x^2+y^2+z^2) : 0 ≤ F x y z := by
  by_cases h : 0 < y^2+z^2
  · exact (S.axis y z h).nonneg h zero_lt_one x
  have hx : 0 < x^2+z^2 := by nlinarith [sq_nonneg z]
  rw [S.swap12 x y z]
  exact (S.axis x z hx).nonneg hx zero_lt_one y

end
end StrictIsing
