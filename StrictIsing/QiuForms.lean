import StrictIsing.QiuEnd
import StrictIsing.KernelDef

/-!
## Indexed reflection forms for the abstract kernel theorem

Combine the weights of repeated sites before applying each finite-support
form. The ordinary two-point form with weights 1 and −1 gives the bound
at arbitrary displacement, including the origin.
-/

noncomputable section
namespace StrictIsing.Cubic
open Finset
open scoped Classical

private theorem PositiveForm.indexed {g : Site → ℝ} {r : Site → Site}
    {H : Site → Prop} (hp : PositiveForm g r H)
    {ι : Type} [Fintype ι] (x : ι → Site) (hx : ∀ i, H (x i)) (c : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, c i * c j * g (x i - r (x j)) := by
  let s := univ.image x
  let w (a : Site) := ∑ i, if x i = a then c i else 0
  have he (f : Site → ℝ) : ∑ a ∈ s, w a * f a = ∑ i, c i * f (x i) := by
    simp only [w, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    have hi : x i ∈ s := mem_image_of_mem x (mem_univ i)
    simp [ite_mul, hi]
  have hs : ∀ a ∈ s, H a := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact hx i
  have h := hp s hs w
  simp only [mul_assoc, ← mul_sum] at h ⊢
  simp_rw [he] at h
  exact h

private theorem StrongKernel.unit_bound {g : Site → ℝ} (h : StrongKernel g)
    (z : Site) : |g z| ≤ 1 := by
  have hs : g (-z) = g z := h.symm (Equiv.refl _) z (-z) (by simp)
  have he := h.pd.indexed (ι := Fin 2) ![0,z] (fun _ => trivial) ![1,-1]
  simp [Fin.sum_univ_two, hs, h.origin] at he
  rw [abs_of_nonneg (h.nonneg z)]
  linarith only [he]

/-- The nontrivial form and symmetry inputs of Qiu's pointwise theorem.
Its remaining sign hypotheses follow from `h.nonneg` and `h.origin`. -/
theorem StrongKernel.qiu {g : Site → ℝ} (h : StrongKernel g) :
    (∀ z, |g z| ≤ 1) ∧ IsingScaling.Packet.CubicKernel g ∧
    IsingScaling.SpatialEnvelope.StationaryPositive g ∧
    IsingScaling.Packet.SiteReflectedPositive g (fun v => v 0)
      (IsingScaling.signedPerm (Equiv.refl _) (fun l => decide (l = 0))) ∧
    IsingScaling.Packet.SiteReflectedPositive g (fun v => v 0 - v 1)
      (IsingScaling.signedPerm (Equiv.swap 0 1) (fun _ => false)) ∧
    IsingScaling.RawLatticeOscillation.AxialBondForm g := by
  refine ⟨h.unit_bound, ?_, ?_, ?_, ?_, ?_⟩
  · intro p s x
    apply h.symm p
    intro i
    change |(if s i then -x (p i) else x (p i))| = |x (p i)|
    split <;> simp
  · intro ι _ x c
    exact h.pd.indexed x (fun _ => trivial) c
  · intro ι _ x hx c
    have e : (IsingScaling.signedPerm (Equiv.refl _) (fun l => decide (l = 0)) :
        Site → Site) = Folding.axial 0 0 := by
      funext a i
      change (if decide (i = 0) then -a i else a i) = _
      by_cases hi : i = 0 <;> simp [Folding.axial, hi]
    rw [e]
    exact h.axis.indexed x hx c
  · intro ι _ x hx c
    have e : (IsingScaling.signedPerm (Equiv.swap 0 1) (fun _ => false) :
        Site → Site) = Folding.diag 0 1 false 0 := by
      funext a i
      change a (Equiv.swap 0 1 i) = _
      by_cases hi : i = 0
      · subst i
        simp [Folding.diag, Folding.flip]
      by_cases hj : i = 1
      · subst i
        simp [Folding.diag, Folding.flip]
      · simp [Equiv.swap_apply_of_ne_of_ne hi hj, Folding.diag, hi, hj]
    rw [e]
    exact h.diagonal.indexed x (fun i => sub_nonneg.mp (hx i)) c
  · intro ι _ x hx c
    have e (a : Site) : (![1-a 0,a 1,a 2] : Site) = Folding.axial 0 1 a := by
      funext i
      fin_cases i <;> rfl
    simp_rw [e]
    exact h.bond.indexed x (fun i => sub_nonneg.mp (hx i)) c

end StrictIsing.Cubic
