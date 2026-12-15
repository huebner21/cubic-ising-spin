import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
## Exact mass of a radial difference on a transverse plane

The individual profiles need not be integrable. The primitive for the
difference uses only finite intervals. Its remaining term at radius r
is a translated window of fixed length and tends to zero.
-/
noncomputable section
namespace StrictIsing.Cubic
open MeasureTheory Set Real Filter
open scoped Topology Real

private theorem radial_window {F : ℝ → ℝ} (hc : ContinuousOn F (Ioi 0))
    (hn : ∀ t, 0 < t → 0 ≤ F t) (hm : AntitoneOn F (Ioi 0))
    (ht : Tendsto F atTop (𝓝 0)) {A B : ℝ} (ha : 0 < A) (hab : A ≤ B) :
    (∫ r in Ioi (0 : ℝ), r * (F (A + r^2) - F (B + r^2))) =
      (∫ t in A..B, F t) / 2 := by
  let G (c r : ℝ) := ∫ t in A..c+r^2, F t
  let H (r : ℝ) := (G A r - G B r) / 2
  have he (c r : ℝ) (h : A ≤ c) : A ≤ c + r^2 :=
    h.trans (le_add_of_nonneg_right (sq_nonneg _))
  have hi {l u : ℝ} (hl : 0 < l) (hu : l ≤ u) : IntervalIntegrable F volume l u :=
    ContinuousOn.intervalIntegrable_of_Icc hu (hc.mono fun _ hx => hl.trans_le hx.1)
  have hd (c r : ℝ) (h : A ≤ c) :
      HasDerivAt (G c) (F (c + r^2) * (2*r)) r := by
    have hu := ha.trans_le (he c r h)
    have h₁ := intervalIntegral.integral_hasDerivAt_right (hi ha (he c r h))
      (hc.stronglyMeasurableAtFilter isOpen_Ioi _ hu) (hc.continuousAt (Ioi_mem_nhds hu))
    have h₂ : HasDerivAt (fun x : ℝ => c + x^2) (2*r) r := by
      simpa using (hasDerivAt_pow 2 r).const_add c
    exact h₁.comp r h₂
  have hder (r : ℝ) (_ : r ∈ Ici (0:ℝ)) :
      HasDerivAt H (r * (F (A + r^2) - F (B + r^2))) r := by
    convert ((hd A r le_rfl).sub (hd B r hab)).div_const 2 using 1
    ring
  have hpos (r : ℝ) (hr : r ∈ Ioi (0:ℝ)) :
      0 ≤ r * (F (A + r^2) - F (B + r^2)) :=
    mul_nonneg (le_of_lt hr) (sub_nonneg.mpr (hm (ha.trans_le (he A r le_rfl))
      (ha.trans_le (he B r hab)) (add_le_add_left hab _)))
  have hlim : Tendsto (fun r : ℝ => ∫ t in A+r^2..B+r^2, F t) atTop (𝓝 0) := by
    have hh : Tendsto (fun r : ℝ => (B-A) * F (A + r^2)) atTop (𝓝 0) := by
      simpa using (ht.comp (tendsto_atTop_add_const_left atTop A
        (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)))).const_mul (B-A)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh ?_ ?_
    · intro r
      exact intervalIntegral.integral_nonneg (add_le_add_left hab _)
        fun t h => hn t ((ha.trans_le (he A r le_rfl)).trans_le h.1)
    · intro r
      have hp := ha.trans_le (he A r le_rfl)
      have hu : A+r^2 ≤ B+r^2 := add_le_add_left hab _
      have h := intervalIntegral.integral_mono_on (g := fun _ => F (A+r^2)) hu
        (hi hp hu) (by simp) (fun _ hx => hm hp (hp.trans_le hx.1) hx.1)
      rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_add_right_eq_sub] at h
      exact h
  have hh : Tendsto H atTop (𝓝 0) := by
    have heq (r : ℝ) : H r = -(∫ t in A+r^2..B+r^2, F t) / 2 := by
      rw [← intervalIntegral.integral_interval_sub_left
        (hi ha (he B r hab)) (hi ha (he A r le_rfl)), neg_sub]
    simp_rw [funext heq]
    simpa using hlim.neg.div_const 2
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hder hpos hh]
  simp [H,G,neg_div]

/-- The polar mass formula with arbitrary ordered positive shifts. It also
asserts absolute integrability, including when both shifts are equal. -/
theorem polar_mass_add {F : ℝ → ℝ} (hc : ContinuousOn F (Ioi 0))
    (hn : ∀ t, 0 < t → 0 ≤ F t) (hm : AntitoneOn F (Ioi 0))
    (ht : Tendsto F atTop (𝓝 0)) {A B : ℝ} (ha : 0 < A) (hab : A ≤ B) :
    Integrable (fun x : ℝ × ℝ => F (A + x.1^2 + x.2^2) - F (B + x.1^2 + x.2^2)) ∧
    (∫ x : ℝ × ℝ, F (A + x.1^2 + x.2^2) - F (B + x.1^2 + x.2^2)) =
      π * ∫ t in A..B, F t := by
  let f (x : ℝ × ℝ) := F (A + x.1^2 + x.2^2) - F (B + x.1^2 + x.2^2)
  have he : (∫ x, f x) = π * ∫ t in A..B, F t := by
    calc
      _ = ∫ p in polarCoord.target, p.1 • f (polarCoord.symm p) :=
        (integral_comp_polarCoord_symm f).symm
      _ = (∫ r in Ioi (0 : ℝ), r * (F (A + r^2) - F (B + r^2))) *
          ∫ _θ in Ioo (-π) π, (1:ℝ) := by
        rw [← setIntegral_prod_mul, polarCoord_target]
        refine integral_congr_ae (Eventually.of_forall fun p => ?_)
        have hs (c : ℝ) : c + (p.1 * cos p.2)^2 + (p.1 * sin p.2)^2 = c + p.1^2 := by
          rw [add_assoc, mul_pow, mul_pow, ← mul_add, cos_sq_add_sin_sq, mul_one]
        simp only [f, polarCoord_symm_apply, smul_eq_mul, hs, mul_one]
      _ = _ := by
        rw [radial_window hc hn hm ht ha hab, setIntegral_const, smul_eq_mul,
          volume_real_Ioo_of_le (by linarith [pi_pos])]
        ring
  refine ⟨?_,he⟩
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  by_cases hp : 0 < F A
  · have hI : 0 < ∫ t in A..B, F t := intervalIntegral.integral_pos hlt
      (hc.mono fun _ hx => ha.trans_le hx.1) (fun _ hx => hn _ (ha.trans hx.1))
      ⟨A, left_mem_Icc.mpr hab, hp⟩
    exact Integrable.of_integral_ne_zero (show (∫ x, f x) ≠ 0 from he.symm ▸ (mul_pos pi_pos hI).ne')
  · have hz (t : ℝ) (h : A ≤ t) : F t = 0 :=
      le_antisymm ((hm ha (ha.trans_le h) h).trans (not_lt.mp hp)) (hn _ (ha.trans_le h))
    have hzero : f = fun _ => 0 := by
      ext x
      unfold f
      rw [hz _ (by linarith [sq_nonneg x.1, sq_nonneg x.2]),
        hz _ (by linarith [sq_nonneg x.1, sq_nonneg x.2]), sub_self]
    change Integrable f
    rw [hzero]
    exact integrable_zero _ _ _

/-- Exact transverse integral in terms of the two longitudinal lengths. -/
theorem polar_mass {F : ℝ → ℝ} (hc : ContinuousOn F (Ioi 0))
    (hn : ∀ t, 0 < t → 0 ≤ F t) (hm : AntitoneOn F (Ioi 0))
    (ht : Tendsto F atTop (𝓝 0)) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Integrable (fun x : ℝ × ℝ => F (a^2 + x.1^2 + x.2^2) - F (b^2 + x.1^2 + x.2^2)) ∧
    (∫ x : ℝ × ℝ, F (a^2 + x.1^2 + x.2^2) - F (b^2 + x.1^2 + x.2^2)) =
      π * ∫ t in a^2..b^2, F t :=
  polar_mass_add hc hn hm ht (sq_pos_of_pos ha) (pow_le_pow_left₀ ha.le hab 2)

/-- Three-layer combination used for two reflected layers with opposite
weights. The middle length can in particular be the arithmetic mean. -/
theorem polar_mass_three {F : ℝ → ℝ} (hc : ContinuousOn F (Ioi 0))
    (hn : ∀ t, 0 < t → 0 ≤ F t) (hm : AntitoneOn F (Ioi 0))
    (ht : Tendsto F atTop (𝓝 0)) {a b c : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) :
    Integrable (fun x : ℝ × ℝ =>
      F (a^2 + x.1^2 + x.2^2) - 2 * F (b^2 + x.1^2 + x.2^2) + F (c^2 + x.1^2 + x.2^2)) ∧
    (∫ x : ℝ × ℝ,
      F (a^2 + x.1^2 + x.2^2) - 2 * F (b^2 + x.1^2 + x.2^2) + F (c^2 + x.1^2 + x.2^2)) =
      π * ((∫ t in a^2..b^2, F t) - ∫ t in b^2..c^2, F t) := by
  obtain ⟨hl,el⟩ := polar_mass hc hn hm ht ha hab
  obtain ⟨hr,er⟩ := polar_mass hc hn hm ht (ha.trans_le hab) hbc
  have he (A B C : ℝ) : A - 2 * B + C = (A-B) - (B-C) := by ring
  simp_rw [he]
  refine ⟨hl.sub hr, ?_⟩
  rw [integral_sub hl hr, el, er, mul_sub]

end StrictIsing.Cubic
