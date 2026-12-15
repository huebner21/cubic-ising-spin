import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
## Midpoint integral inequalities and the normalized radial profile

Halve the intervals at the left and right ends of a chord simultaneously.
Midpoint concavity makes the left increment dominate the right increment
at each scale. Passing to the two derivatives gives the desired order.
The primitive starts at 1, so integrability at the origin is unnecessary.
-/

noncomputable section
namespace StrictIsing.Cubic
open Filter Set MeasureTheory
open scoped Topology

private theorem midpoint_derivatives {G : ℝ → ℝ} (hd : ∀ r : ℝ, 0 < r → DifferentiableAt ℝ G r)
    (hm : ∀ a c : ℝ, 0 < a → a ≤ c → G c - G ((a+c)/2) ≤ G ((a+c)/2) - G a)
    {a c : ℝ} (ha : 0 < a) (hac : a < c) : deriv G c ≤ deriv G a := by
  let d (n : ℕ) := (c-a) * (1/2 : ℝ)^n
  have hd0 : d 0 = c-a := by simp [d]
  have hstep (n : ℕ) : d (n+1) = d n / 2 := by simp only [d,pow_succ]; ring
  have hp (n : ℕ) : 0 < d n := mul_pos (sub_pos.mpr hac) (by positivity)
  have he (n : ℕ) : d n ≤ c - a ∧ G c - G (c - d n) ≤ G (a + d n) - G a := by
    induction n with
    | zero => simp [hd0]
    | succ n ih =>
      have h₁ := hm a (a + d n) ha (by linarith [hp n])
      have h₂ := hm (c - d n) c (by linarith [ih.1]) (by linarith [hp n])
      rw [show (a + (a + d n)) / 2 = a + d (n+1) by rw [hstep]; ring] at h₁
      rw [show (c - d n + c) / 2 = c - d (n+1) by rw [hstep]; ring] at h₂
      exact ⟨by linarith [ih.1,hstep n,hp n], by linarith [ih.2]⟩
  have hs (n : ℕ) : dslope G c (c - d n) ≤ dslope G a (a + d n) := by
    apply le_of_mul_le_mul_left _ (hp n)
    have h₁ := sub_smul_dslope G a (a + d n)
    have h₂ := sub_smul_dslope G c (c - d n)
    rw [smul_eq_mul, add_sub_cancel_left] at h₁
    rw [smul_eq_mul, show c - d n - c = -d n by ring, neg_mul] at h₂
    linarith only [h₁,h₂,(he n).2]
  have ht : Tendsto d atTop (𝓝 0) := by
    simpa [d] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)).const_mul (c-a)
  have ht₁ : Tendsto (fun n => a + d n) atTop (𝓝 a) := by simpa using ht.const_add a
  have ht₂ : Tendsto (fun n => c - d n) atTop (𝓝 c) := by simpa using ht.const_sub c
  have ht₃ := (continuousAt_dslope_same.mpr (hd a ha)).tendsto.comp ht₁
  have ht₄ := (continuousAt_dslope_same.mpr (hd c (ha.trans hac))).tendsto.comp ht₂
  rw [dslope_same] at ht₃ ht₄
  exact le_of_tendsto_of_tendsto ht₄ ht₃ (Eventually.of_forall hs)

/-- An integral inequality at all positive midpoint triples forces the
amplitude r F(r²) to be nonincreasing. -/
theorem antitone_of_midpoint {F : ℝ → ℝ} (hc : ContinuousOn F (Ioi 0))
    (hm : ∀ a c : ℝ, 0 < a → a ≤ c →
      (∫ t in ((a+c)/2)^2..c^2, F t) ≤ ∫ t in a^2..((a+c)/2)^2, F t) :
    AntitoneOn (fun r : ℝ => r * F (r^2)) (Ioi 0) := by
  let G (r : ℝ) := ∫ t in (1 : ℝ)..r^2, F t
  have hi {r : ℝ} (hr : 0 < r) : IntervalIntegrable F volume 1 (r^2) := by
    apply ContinuousOn.intervalIntegrable
    apply hc.mono
    intro x hx
    exact (lt_min (by norm_num : (0 : ℝ) < 1) (by positivity : 0 < r^2)).trans_le hx.1
  have hd (r : ℝ) (hr : 0 < r) : HasDerivAt G (F (r^2) * (2*r)) r := by
    have hu : 0 < r^2 := by positivity
    have h₁ := intervalIntegral.integral_hasDerivAt_right (hi hr)
      (hc.stronglyMeasurableAtFilter isOpen_Ioi _ hu) (hc.continuousAt (Ioi_mem_nhds hu))
    have h₂ : HasDerivAt (fun x : ℝ => x^2) (2*r) r := by simpa using hasDerivAt_pow 2 r
    exact h₁.comp_of_eq r h₂ rfl
  have hmid (a c : ℝ) (ha : 0 < a) (hac : a ≤ c) :
      G c - G ((a+c)/2) ≤ G ((a+c)/2) - G a := by
    have hcp := ha.trans_le hac
    have hp : 0 < (a+c)/2 := by positivity
    unfold G
    rw [intervalIntegral.integral_interval_sub_left (hi hcp) (hi hp),
      intervalIntegral.integral_interval_sub_left (hi hp) (hi ha)]
    exact hm a c ha hac
  intro a ha c hcp hac
  rcases hac.eq_or_lt with he | hlt
  · rw [he]
  have h := midpoint_derivatives (fun x hx => (hd x hx).differentiableAt) hmid ha hlt
  rw [(hd c hcp).deriv, (hd a ha).deriv] at h
  linarith

end StrictIsing.Cubic
