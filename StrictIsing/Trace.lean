import StrictIsing.QuadDef
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
## Vanishing central-difference traces away from the pole

For a coordinate displacement t the squared radius has the form
q + 2at + t². Rationalizing the product of the two opposite radii
leaves an exact factor t². The same identity handles the logarithmic
and Newton kernels, including coordinates with vanishing linear term.
-/

noncomputable section
namespace StrictIsing.Cubic.Quad
open Filter Finset
open scoped Topology Classical

private def rad (q a t : ℝ) := Real.sqrt (q + 2*a*t + t^2)
private def coeff (q a t : ℝ) :=
  (2*q - 4*a^2 + t^2) / (rad q a t * rad q a (-t) + q)

private theorem rad_limit (q a : ℝ) :
    Tendsto (rad q a) (𝓝[≠] (0 : ℝ)) (𝓝 (Real.sqrt q)) := by
  have hc : Continuous (rad q a) := by
    unfold rad
    fun_prop
  simpa [rad] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds
    (s := ({0} : Set ℝ)ᶜ))

private theorem rad_neg_limit (q a : ℝ) :
    Tendsto (fun t => rad q a (-t)) (𝓝[≠] (0 : ℝ)) (𝓝 (Real.sqrt q)) := by
  have hc : Continuous (fun t => rad q a (-t)) := by
    unfold rad
    fun_prop
  simpa [rad] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds
    (s := ({0} : Set ℝ)ᶜ))

private theorem coeff_limit {q : ℝ} (hq : 0 < q) (a : ℝ) :
    Tendsto (coeff q a) (𝓝[≠] (0 : ℝ)) (𝓝 ((q - 2*a^2) / q)) := by
  have hu : Tendsto (fun t : ℝ => 2*q - 4*a^2 + t^2) (𝓝[≠] (0 : ℝ))
      (𝓝 (2*q - 4*a^2)) := by
    have ht : Tendsto (fun t : ℝ => t) (𝓝[≠] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (ht.pow 2).const_add (2*q - 4*a^2)
  have he : Real.sqrt q * Real.sqrt q + q = 2*q := by
    rw [Real.mul_self_sqrt hq.le]; ring
  have hv := ((rad_limit q a).mul (rad_neg_limit q a)).add_const q
  rw [he] at hv
  have h := hu.div hv (by positivity)
  rw [show (2*q - 4*a^2) / (2*q) = (q - 2*a^2)/q by field_simp; ring] at h
  exact h

private theorem product_eq {q a t : ℝ} (hq : 0 < q)
    (hp : 0 < rad q a t) (hm : 0 < rad q a (-t)) :
    rad q a t * rad q a (-t) - q = t^2 * coeff q a t := by
  have h₁ := Real.sq_sqrt (Real.sqrt_pos.mp hp).le
  have h₂ := Real.sq_sqrt (Real.sqrt_pos.mp hm).le
  unfold coeff
  rw [← mul_div_assoc, eq_div_iff (by positivity)]
  calc
    _ = (rad q a t)^2 * (rad q a (-t))^2 - q^2 := by ring
    _ = _ := by unfold rad; rw [h₁,h₂]; ring

private theorem log_limit {q : ℝ} (hq : 0 < q) (a : ℝ) :
    Tendsto (fun t => (Real.log (rad q a t) + Real.log (rad q a (-t)) -
      2 * Real.log (Real.sqrt q)) / t^2)
      (𝓝[≠] (0 : ℝ)) (𝓝 ((q - 2*a^2) / q^2)) := by
  have hp := rad_limit q a
  have hm := rad_neg_limit q a
  have hab := hp.mul hm
  rw [Real.mul_self_sqrt hq.le] at hab
  have hder := Real.hasDerivAt_log hq.ne'
  have hs := (continuousAt_dslope_same.mpr hder.differentiableAt).tendsto
  rw [dslope_same, hder.deriv] at hs
  have h := (coeff_limit hq a).mul (hs.comp hab)
  rw [show (q - 2*a^2) / q * q⁻¹ = (q - 2*a^2) / q^2 by ring] at h
  apply h.congr'
  have hr := Real.sqrt_pos.mpr hq
  filter_upwards [self_mem_nhdsWithin, hp.eventually (lt_mem_nhds hr),
    hm.eventually (lt_mem_nhds hr)] with t ht ht₁ ht₂
  have htn : t ≠ 0 := ht
  change 0 < rad q a t at ht₁
  change 0 < rad q a (-t) at ht₂
  have hds := sub_smul_dslope Real.log q (rad q a t * rad q a (-t))
  rw [smul_eq_mul, product_eq hq ht₁ ht₂, Real.log_mul ht₁.ne' ht₂.ne'] at hds
  simp only [Function.comp_apply, Real.log_sqrt hq.le]
  rw [show 2 * (Real.log q / 2) = Real.log q by ring, ← hds]
  field_simp

private theorem inv_eq {A B C t D : ℝ} (ha : 0 < A) (hb : 0 < B) (hc : 0 < C)
    (ht : t ≠ 0) (h₁ : A + B - 2*C = t^2 * ((2 + 2*D) / (A+B+2*C)))
    (h₂ : A*B - C^2 = t^2 * D) :
    ((2 + 2*D) / (A+B+2*C) - 2*D/C) / (A*B) = (A⁻¹ + B⁻¹ - 2*C⁻¹) / t^2 := by
  have he : A⁻¹ + B⁻¹ - 2*C⁻¹ = ((A+B-2*C) - 2*(A*B-C^2)/C) / (A*B) := by
    field_simp
    ring
  rw [he, h₁, h₂]
  field_simp


private theorem newton_limit {q : ℝ} (hq : 0 < q) (a : ℝ) :
    Tendsto (fun t => ((rad q a t)⁻¹ + (rad q a (-t))⁻¹ - 2 * (Real.sqrt q)⁻¹) / t^2)
      (𝓝[≠] (0 : ℝ)) (𝓝 ((3*a^2 - q) / (q^2 * Real.sqrt q))) := by
  have hp := rad_limit q a
  have hm := rad_neg_limit q a
  have hr := Real.sqrt_pos.mpr hq
  have hab := hp.mul hm
  rw [Real.mul_self_sqrt hq.le] at hab
  have hd := coeff_limit hq a
  have h := ((((hd.const_mul 2).const_add 2).div
    ((hp.add hm).add_const (2 * Real.sqrt q)) (by positivity)).sub
    ((hd.const_mul 2).div_const (Real.sqrt q))).div hab hq.ne'
  rw [show ((2 + 2*((q - 2*a^2) / q)) / (Real.sqrt q + Real.sqrt q + 2 * Real.sqrt q) -
    2*((q - 2*a^2) / q) / Real.sqrt q) / q =
      (3*a^2 - q) / (q^2 * Real.sqrt q) by field_simp; ring] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin, hp.eventually (lt_mem_nhds hr),
    hm.eventually (lt_mem_nhds hr)] with t ht ht₁ ht₂
  have htn : t ≠ 0 := ht
  change 0 < rad q a t at ht₁
  change 0 < rad q a (-t) at ht₂
  have he := product_eq hq ht₁ ht₂
  refine inv_eq ht₁ ht₂ hr htn ?_ (by rw [Real.sq_sqrt hq.le, he])
  have h₁ : (rad q a t)^2 = q + 2*a*t + t^2 := Real.sq_sqrt (Real.sqrt_pos.mp ht₁).le
  have h₂ : (rad q a (-t))^2 = q + 2*a*(-t) + (-t)^2 :=
    Real.sq_sqrt (Real.sqrt_pos.mp ht₂).le
  rw [← mul_div_assoc, eq_div_iff (by positivity)]
  linarith only [h₁, h₂, he, Real.sq_sqrt hq.le]

private theorem sqD_shift (u y : Pt) (i : Fin 3) (t : ℝ) :
    sqD (shift u i t) y = sqD u y + 2 * (u i - y i) * t + t^2 := by
  unfold sqD
  calc
    _ = ∑ j, ((u j - y j)^2 + (if i = j then 2 * (u i - y i) * t + t^2 else 0)) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j = i
      · subst j
        simp [shift]
        ring
      · simp [shift,hj, Ne.symm hj]
    _ = _ := by rw [Finset.sum_add_distrib]; simp [add_assoc]

/-- The Newton kernel has vanishing central-difference trace at every nonsingular point. -/
theorem trace_kernel {u y : Pt} (h : 0 < sqD u y) : TraceZero (kernel y) u := by
  have hd (i : Fin 3) : Tendsto (diff (kernel y) u i) (𝓝[≠] (0 : ℝ))
      (𝓝 ((3*(u i - y i)^2 - sqD u y) / ((sqD u y)^2 * Real.sqrt (sqD u y)))) := by
    unfold diff kernel
    simp only [sqD_shift]
    exact newton_limit h (u i - y i)
  have he : (∑ i, (3*(u i - y i)^2 - sqD u y) / ((sqD u y)^2 * Real.sqrt (sqD u y))) = 0 := by
    rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num [sqD]
  have hs := tendsto_finset_sum Finset.univ (fun i _ => hd i)
  rw [he] at hs
  exact hs


private theorem rho_sq (u : Pt) : rho u ^ 2 = u 0 ^ 2 + u 1 ^ 2 :=
  Real.sq_sqrt (by positivity)

private theorem rho_shift₀ (u : Pt) (t : ℝ) :
    rho (shift u 0 t) = rad (u 0 ^ 2 + u 1 ^ 2) (u 0) t := by
  norm_num [shift, rho, rad, Pi.single_apply]
  congr 1
  ring

private theorem rho_shift₁ (u : Pt) (t : ℝ) :
    rho (shift u 1 t) = rad (u 0 ^ 2 + u 1 ^ 2) (u 1) t := by
  norm_num [shift, rho, rad, Pi.single_apply]
  congr 1
  ring

private theorem rho_shift₂ (u : Pt) (t : ℝ) : rho (shift u 2 t) = rho u := by
  norm_num [shift, rho, Pi.single_apply, show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 2 by decide]

/-- The logarithm of the transverse radius has vanishing trace off the axis. -/
theorem trace_log {u : Pt} (h : 0 < rho u) :
    TraceZero (fun x => Real.log (rho x)) u := by
  have hq : 0 < u 0 ^ 2 + u 1 ^ 2 := Real.sqrt_pos.mp h
  have hz (t : ℝ) : diff (fun x => Real.log (rho x)) u 2 t = 0 := by
    simp only [diff, rho_shift₂]
    ring
  have hs := (log_limit hq (u 0)).add (log_limit hq (u 1))
  have he (a b : ℝ) : (a^2 + b^2 - 2*a^2) / (a^2 + b^2)^2 +
      (a^2 + b^2 - 2*b^2) / (a^2 + b^2)^2 = 0 := by ring
  rw [he] at hs
  unfold TraceZero
  simp only [Fin.sum_univ_three, hz, add_zero]
  simp only [diff, rho_shift₀, rho_shift₁]
  exact hs

/-- The quadratic correction cancels the three central differences exactly. -/
theorem trace_corrected (a u : Pt) : TraceZero (corrected a) u := by
  unfold TraceZero
  apply tendsto_const_nhds.congr'
  filter_upwards with t
  simp only [Fin.sum_univ_three, diff, corrected, rho_sq, sqD_shift]
  norm_num [shift, Pi.single_apply, show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 2 by decide]
  ring

end StrictIsing.Cubic.Quad
