import StrictIsing.MaxQuad
import StrictIsing.Trace
import StrictIsing.Euclidean

/-!
## Simultaneous one-step matching

The test vector contains the logarithm of transverse radius, the corrected
transverse square, and each target potential. The radius is exactly ρ/4,
so adding back two thirds of the squared step length contributes ρ²/24.
-/
noncomputable section
namespace StrictIsing.Cubic.Quad
open Finset
open scoped Classical

private def tests (x : Pt) (Y : Finset Pt) (u : Pt) : Option (Option Y) → ℝ
  | none => Real.log (rho u)
  | some none => corrected x u
  | some (some y) => kernel y u

private theorem sq_cont (x : Pt) : Continuous (fun u => sqD u x) := by
  unfold sqD
  exact continuous_finset_sum _ (fun i _ =>
    ((continuous_apply i).sub continuous_const).pow 2)

private theorem rho_cont : Continuous rho := by
  unfold rho
  exact ((continuous_apply 0).pow 2 |>.add ((continuous_apply 1).pow 2)).sqrt

private theorem square_avg {x : Pt} {q : Law}
    (hs : ∀ u ∈ q.s, sqD u x = (rho x / 4)^2)
    (ht : q.avg (corrected x) = corrected x x) :
    q.avg (fun u => rho u ^ 2) = rho x ^ 2 + rho x ^ 2 / 24 := by
  have he : q.avg (corrected x) = q.avg (fun u => rho u ^ 2) - (2/3:ℝ) * (rho x/4)^2 := by
    unfold Law.avg corrected
    simp only [mul_sub, sum_sub_distrib]
    apply congrArg
    calc
      _ = ∑ u ∈ q.s, q.w u * ((2/3:ℝ) * (rho x/4)^2) := by
        exact sum_congr rfl fun u hu => by rw [hs u hu]
      _ = _ := by rw [← sum_mul, q.mass, one_mul]
  have hx : corrected x x = rho x^2 := by simp [corrected, sqD]
  rw [hx,he] at ht
  linarith only [ht]

/-- Every finite target set disjoint from the closed ball admits one
positive atomic rule with all three required types of moments. -/
theorem local_step {x : Pt} (hx : 0 < rho x) (Y : Finset Pt)
    (hY : ∀ y ∈ Y, ∀ u, sqD u x ≤ (rho x / 4)^2 → 0 < sqD u y) :
    Nonempty (Step x Y) := by
  have hc : ∀ i, ContinuousOn (fun u => tests x Y u i) {u | sqD u x ≤ (rho x / 4)^2} := by
    rintro (_ | (_ | y))
    · exact rho_cont.continuousOn.log (fun _ hu => (rho_near hx hu).ne')
    · exact ((rho_cont.pow 2).sub (continuous_const.mul (sq_cont x))).continuousOn
    · exact (sq_cont y).sqrt.continuousOn.inv₀
        (fun u hu => (Real.sqrt_pos.mpr (hY _ y.property u hu)).ne')
  have ht : ∀ i u, sqD u x < (rho x / 4)^2 → TraceZero (fun z => tests x Y z i) u := by
    rintro (_ | (_ | y)) u hu
    · exact trace_log (rho_near hx hu.le)
    · exact trace_corrected x u
    · exact trace_kernel (hY _ y.property u hu.le)
  obtain ⟨q,hs,hm⟩ := quadrature x (by positivity : 0 < rho x / 4) (tests x Y) hc ht
  exact ⟨⟨q,hs,hm none,square_avg hs (hm (some none)),
    fun y hy => hm (some (some ⟨y,hy⟩))⟩⟩

end StrictIsing.Cubic.Quad
