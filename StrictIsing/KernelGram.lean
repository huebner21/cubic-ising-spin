import StrictIsing.KernelDef
import StrictIsing.Reflect

/-!
## Positivity for the even sublattice

Under dilation by two the half-integral mirror becomes a site mirror in
the original lattice. Ordinary positivity is the special case of the
identity involution with the entire lattice as fixed set.
-/
noncomputable section
namespace StrictIsing.Cubic
open Finset Folding IsingModel IsingModel.Ambient
open scoped symmDiff Classical

private def halfSite (x : Site) : Site := fun i => x i / 2

private theorem half_twice (x : Site) : halfSite (twice x) = x := by
  funext i
  simp only [halfSite, twice]
  omega

private def lifted (s : Finset Site) (w : Site → ℝ) (θ : Site → Site) : Probe :=
  ⟨s.image twice, w ∘ halfSite, θ⟩

private theorem lift_form
    (st : ∀ k : ℝ, 0 ≤ k → ∀ z y, pair k z y = pair k 0 (y-z))
    {k : ℝ} (hk : 0 < k)
    (σ θ : Site → Site) (side : Site → Prop)
    (hm : ∀ x, θ (twice x) = twice (σ x))
    (h : ∀ (s : Finset Site), (∀ x ∈ s, side x) → ∀ w,
      0 ≤ (lifted s w θ).single k) :
    PositiveForm (doubled k) σ side := by
  intro s hs w
  have inj : Function.Injective twice := Function.LeftInverse.injective half_twice
  have he (x y : Site) : pair k (twice x) (θ (twice y)) = doubled k (x - σ y) := by
    have sym (x y : Site) : pair k x y = pair k y x := by
      unfold pair
      rw [symmDiff_comm]
    have sub : twice x - twice (σ y) = twice (x - σ y) := by
      funext i
      simp only [twice, Pi.sub_apply, mul_sub]
    rw [sym, st k hk.le, hm, sub]
    rfl
  have hh := h s hs w
  simp only [Probe.single, lifted, sum_image inj.injOn, Function.comp_apply,
    half_twice, he] at hh
  exact hh

private theorem axial_twice (m : ℤ) (x : Site) :
    axial 0 (2*m) (twice x) = twice (axial 0 m x) := by
  funext i
  by_cases hi : i = 0 <;> simp [axial, twice, hi, mul_sub]

private theorem axial_form
    (st : ∀ k : ℝ, 0 ≤ k → ∀ z y, pair k z y = pair k 0 (y-z))
    {k : ℝ} (hk : 0 < k) {m : ℤ} (hm : 0 ≤ m) :
    PositiveForm (doubled k) (axial 0 m) (fun x => m ≤ x 0) := by
  refine lift_form st hk _ _ _ (axial_twice m) ?_
  intro s hs w
  let p := lifted s w (axial 0 (2*m))
  have mirror : ∀ x j, p.mirror x j = if j = 0 then 2*m - x j else x j := by
    intro x j
    by_cases hj : j = 0 <;> simp [p, lifted, axial, hj]
  have support : ∀ x ∈ p.U, m ≤ x 0 := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    have h := hs x hx
    change m ≤ 2 * x 0
    omega
  exact (p.schwarz_axis hk 0 0 0 0 m mirror (Or.inl ⟨support,hm,hm,hm⟩)).1

private theorem diag_twice (x : Site) :
    Folding.diag 0 1 false 0 (twice x) = twice (Folding.diag 0 1 false 0 x) := by
  funext i
  simp only [twice, Folding.diag]
  split_ifs <;> simp [Folding.flip]

private theorem diagonal_plane (s : Finset Site) (w : Site → ℝ)
    (hs : ∀ x ∈ s, x 1 ≤ x 0) :
    (lifted s w (Folding.diag 0 1 false 0)).Plane 0 0 0 (fun x => x 0 - x 1) := by
  have neq : (0 : Fin 3) ≠ 1 := by decide
  have order := diag_order neq false 0
  refine ⟨order.inv, order.adj, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    change Folding.diag 0 1 false 0 x 0 - Folding.diag 0 1 false 0 x 1 = -(x 0 - x 1)
    simp [Folding.diag, Folding.flip]
  · intro x hx
    have e : x 0 = x 1 := sub_eq_zero.mp hx
    funext j
    simp only [lifted, Folding.diag]
    split_ifs with h h
    · subst j
      simp [Folding.flip,e]
    · subst j
      simp [Folding.flip,e]
    · rfl
  · intro x y hxy hpos
    have h := two_steps hxy neq
    have h₀ := le_abs_self (x 0 - y 0)
    have h₁ := neg_le_abs (x 1 - y 1)
    omega
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    have h := hs x hx
    change 0 ≤ 2 * x 0 - 2 * x 1
    omega
  · simp

/-- Translation invariance transfers the four infinite-volume Gram
inequalities to the single displacement kernel on the even sublattice. -/
theorem doubled_forms (st : ∀ k : ℝ, 0 ≤ k → ∀ z y, pair k z y = pair k 0 (y-z))
    {k : ℝ} (hk : 0 < k) : KernelForms (doubled k) := by
  refine ⟨?_, axial_form st hk le_rfl, ?_, axial_form st hk zero_le_one⟩
  · refine lift_form st hk id id _ (fun _ => rfl) ?_
    intro s _ w
    let p := lifted s w id
    have he : p.Plane 0 0 0 (fun _ => 0) := by
      exact ⟨fun _ => rfl, fun _ _ => Iff.rfl, fun _ => (neg_zero).symm,
        fun _ _ => rfl, fun _ _ _ _ => le_rfl, fun _ _ => le_rfl,
        le_rfl, le_rfl, le_rfl⟩
    exact (p.schwarz hk 0 0 0 he).1
  · refine lift_form st hk _ _ _ diag_twice ?_
    intro s hs w
    exact ((lifted s w _).schwarz hk 0 0 0 (diagonal_plane s w hs)).1

end StrictIsing.Cubic
