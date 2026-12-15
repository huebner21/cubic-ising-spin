import StrictIsing.KernelDef

/-! Convexity and closure of the finite kernel tests in the topology
of pointwise convergence. Each test uses only finitely many coordinates. -/
noncomputable section
namespace StrictIsing.Cubic
open Finset
open scoped Classical

variable {g f : Site → ℝ} {a b : ℝ} {θ : Site → Site} {H : Site → Prop}

theorem PositiveForm.mix (hg : PositiveForm g θ H) (hf : PositiveForm f θ H)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : PositiveForm (a • g + b • f) θ H := by
  intro s hs w
  refine (add_nonneg (mul_nonneg ha (hg s hs w)) (mul_nonneg hb (hf s hs w))).trans_eq ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  ring

theorem StrongKernel.mix (hg : StrongKernel g) (hf : StrongKernel f)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) : StrongKernel (a • g + b • f) := by
  refine ⟨⟨hg.pd.mix hf.pd ha hb, hg.axis.mix hf.axis ha hb,
    hg.diagonal.mix hf.diagonal ha hb, hg.bond.mix hf.bond ha hb⟩, ?_, ?_, ?_⟩
  · intro x
    exact add_nonneg (mul_nonneg ha (hg.nonneg x)) (mul_nonneg hb (hf.nonneg x))
  · simp [hg.origin, hf.origin, hab]
  · intro σ x y h
    simp only [Pi.add_apply, Pi.smul_apply, hg.symm σ x y h, hf.symm σ x y h]

theorem convex_strong : Convex ℝ {g | StrongKernel g} :=
  fun _ hg _ hf _ _ ha hb hab => StrongKernel.mix hg hf ha hb hab

variable {S : Set (Site → ℝ)}

theorem positiveForm_closure (h : ∀ g ∈ S, PositiveForm g θ H) {g : Site → ℝ}
    (hg : g ∈ closure S) : PositiveForm g θ H := by
  intro s hs w
  have hc : Continuous (fun f : Site → ℝ =>
      ∑ x ∈ s, ∑ y ∈ s, w x * w y * f (x - θ y)) := by
    refine continuous_finset_sum s fun x _ => continuous_finset_sum s fun y _ => ?_
    exact continuous_const.mul (continuous_apply _)
  exact closure_minimal (fun f hf => h f hf s hs w)
    (isClosed_le (continuous_const (y := (0:ℝ))) hc) hg

theorem strong_of_mem_closure (h : ∀ g ∈ S, StrongKernel g) {g : Site → ℝ}
    (hg : g ∈ closure S) : StrongKernel g := by
  refine ⟨⟨positiveForm_closure (fun f hf => (h f hf).pd) hg,
    positiveForm_closure (fun f hf => (h f hf).axis) hg,
    positiveForm_closure (fun f hf => (h f hf).diagonal) hg,
    positiveForm_closure (fun f hf => (h f hf).bond) hg⟩, ?_, ?_, ?_⟩
  · intro x
    exact closure_minimal (fun f hf => (h f hf).nonneg x)
      (isClosed_le (continuous_const (y := (0:ℝ))) (continuous_apply x)) hg
  · exact closure_minimal (fun f hf => (h f hf).origin)
      (isClosed_eq (continuous_apply (0:Site)) (continuous_const (y := (1:ℝ)))) hg
  · intro σ x y he
    exact closure_minimal (fun f hf => (h f hf).symm σ x y he)
      (isClosed_eq (continuous_apply y) (continuous_apply x)) hg

theorem closed_strong : IsClosed {g | StrongKernel g} :=
  isClosed_of_closure_subset fun _ hg => strong_of_mem_closure (fun _ hf => hf) hg

theorem strong_closure {S : Set (Site → ℝ)} (h : ∀ g ∈ S, StrongKernel g) :
    ∀ g ∈ closure (convexHull ℝ S), StrongKernel g :=
  fun _ hg => closure_minimal (convexHull_min h convex_strong) closed_strong hg

end StrictIsing.Cubic
