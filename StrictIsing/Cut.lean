import StrictIsing.MaskDef

/-!
## Exact factorization across a cut

Swap the spins of two replicas on one side of the cut. Independence of
the two restricted interactions under counting measure gives a product
identity. Every term keeps the same full-box partition denominator.
-/

noncomputable section
namespace StrictIsing.Words
open StrictIsing.Cubic IsingModel IsingModel.Ambient
open scoped symmDiff Classical

namespace Cut

variable {V : Type} (inside : V → Prop)

private def combine (σ τ : Config V) : Config V := fun i =>
  if inside i then σ i else τ i

private def exchange : Equiv.Perm (Config V × Config V) :=
  let f := fun t : Config V × Config V =>
    (combine inside t.1 t.2, combine inside t.2 t.1)
  have he : Function.Involutive f := by
    rintro ⟨σ,τ⟩
    apply Prod.ext <;> funext i <;> by_cases hi : inside i <;> simp [f, combine, hi]
  ⟨f,f,he,he⟩

/-- Two observables supported on opposite sides have product expectation
under uniform counting, including when one side is empty. -/
theorem sum_identity [Fintype V] [DecidableEq V] (F G : Config V → ℝ)
    (hF : ∀ σ τ : Config V, (∀ i, inside i → σ i = τ i) → F σ = F τ)
    (hG : ∀ σ τ : Config V, (∀ i, ¬ inside i → σ i = τ i) → G σ = G τ) :
    (∑ σ, F σ * G σ) * (∑ _τ : Config V, (1 : ℝ)) = (∑ σ, F σ) * (∑ τ, G τ) := by
  calc
    _ = ∑ t : Config V × Config V, F t.1 * G t.1 := by
      rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
      simp only [mul_one]
    _ = ∑ t : Config V × Config V, F t.1 * G t.2 := by
      rw [← Equiv.sum_comp (exchange inside) (fun t : Config V × Config V => F t.1 * G t.2)]
      apply Finset.sum_congr rfl
      intro t _
      change F t.1 * G t.1 = F (combine inside t.1 t.2) * G (combine inside t.2 t.1)
      apply congrArg₂ (· * ·)
      · exact hF _ _ (by intro i hi; simp [combine,hi])
      · exact hG _ _ (by intro i hi; simp [combine,hi])
    _ = _ := by rw [Fintype.sum_prod_type, Finset.sum_mul_sum]

variable {N : ℕ}

private def term (k : ℝ) (D : Pool) {A : Finset Site} (ha : A ⊆ region N)
    (σ : Config (region N)) : ℝ :=
  spinProduct (liftFinset A ha) σ * Real.exp (k * energyOn N D σ)

private theorem eq_sum (k : ℝ) (D : Pool) {A : Finset Site} (ha : A ⊆ region N) :
    restricted N k D A =
      (partitionFunction (graph N) ⟨1,0,k⟩)⁻¹ * ∑ σ, term k D ha σ := by
  rw [restricted, dif_pos ha]
  rfl

private theorem empty_product (ha : ∅ ⊆ region N) (σ : Config (region N)) :
    spinProduct (liftFinset ∅ ha) σ = 1 := by
  have he : liftFinset ∅ ha = ∅ := by ext x; simp [mem_liftFinset]
  rw [he, spinProduct_empty]

private theorem empty_term (k : ℝ) (ha : ∅ ⊆ region N) (σ : Config (region N)) :
    term k ∅ ha σ = 1 := by
  rw [term, empty_product]
  simp [energyOn]

private theorem edge_eq {σ τ : Config (region N)} (e : Sym2 (region N))
    (h : ∀ x ∈ e, σ x = τ x) : (edgeSpin σ e : ℝ) = edgeSpin τ e := by
  revert h
  refine Sym2.ind (fun x y => ?_) e
  intro hh
  simp only [edgeSpin, Sym2.lift_mk, hh x (Sym2.mem_mk_left _ _),
    hh y (Sym2.mem_mk_right _ _)]

private theorem term_agree (k : ℝ) {D : Pool} {A : Finset Site} (ha : A ⊆ region N)
    (P : Site → Prop) (hA : ∀ x ∈ A, P x) (hD : ∀ e ∈ D, ∀ x ∈ e, P x)
    (σ τ : Config (region N)) (h : ∀ i, P i.val → σ i = τ i) :
    term k D ha σ = term k D ha τ := by
  have hm : spinProduct (liftFinset A ha) σ = spinProduct (liftFinset A ha) τ := by
    apply Finset.prod_congr rfl
    intro i hi
    rw [h i (hA _ ((mem_liftFinset ha i).mp hi))]
  have he : energyOn N D σ = energyOn N D τ := by
    apply Finset.sum_congr rfl
    intro e _
    by_cases hmem : e.val.map Subtype.val ∈ D
    · rw [if_pos hmem,if_pos hmem]
      apply edge_eq
      intro x hx
      exact h x (hD _ hmem _ (Sym2.mem_map.mpr ⟨x,hx,rfl⟩))
    · rw [if_neg hmem,if_neg hmem]
  rw [term,term,hm,he]

private theorem energy_union {L R : Pool} (hlr : Disjoint L R)
    (σ : Config (region N)) :
    energyOn N (L ∪ R) σ = energyOn N L σ + energyOn N R σ := by
  unfold energyOn
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases hl : e.val.map Subtype.val ∈ L
  · have hr := Finset.disjoint_left.mp hlr hl
    simp [hl,hr]
  · simp [hl]

private theorem term_union (k : ℝ) {L R : Pool} (hlr : Disjoint L R)
    {A B : Finset Site} (ha : A ⊆ region N) (hb : B ⊆ region N)
    (hab : A ∆ B ⊆ region N) (σ : Config (region N)) :
    term k (L ∪ R) hab σ = term k L ha σ * term k R hb σ := by
  unfold term
  rw [← liftFinset_symmDiff ha hb,spin_symmDiff,energy_union hlr,mul_add,Real.exp_add]
  ring

end Cut

open Cut

/-- The empty-source weight is positive for any mask, at every real k. -/
theorem restricted_pos (N : ℕ) (k : ℝ) (D : Pool) :
    0 < restricted N k D ∅ := by
  rw [eq_sum k D (Finset.empty_subset _)]
  apply mul_pos (inv_pos.mpr (partitionFunction_pos _ _))
  apply Finset.sum_pos
  · intro σ _
    rw [term, empty_product, one_mul]
    exact Real.exp_pos _
  · exact ⟨fun _ => .up,Finset.mem_univ _⟩

/-- Exact factorization for two pools on opposite sides of C. The second
empty term on the left carries the common normalizer as well. -/
theorem restricted_cut {N : ℕ} (k : ℝ) {L R : Pool} {A B C : Finset Site}
    (ha : A ⊆ region N) (hb : B ⊆ region N) (hac : A ⊆ C) (hbc : Disjoint B C)
    (hl : ∀ e ∈ L, ∀ x ∈ e, x ∈ C) (hr : ∀ e ∈ R, ∀ x ∈ e, x ∉ C) :
    restricted N k (L ∪ R) (A ∆ B) * restricted N k ∅ ∅ =
      restricted N k L A * restricted N k R B := by
  have hab : A ∆ B ⊆ region N := fun _ hx =>
    (Finset.mem_symmDiff.mp hx).elim (fun h => ha h.1) (fun h => hb h.1)
  have hlr : Disjoint L R := by
    refine Finset.disjoint_left.mpr ?_
    intro e he hf
    exact hr e hf _ (Sym2.out_fst_mem e) (hl e he _ (Sym2.out_fst_mem e))
  have hs := sum_identity (fun i : region N => i.val ∈ C)
    (term k L ha) (term k R hb)
    (term_agree k ha (fun x => x ∈ C) (fun _ hx => hac hx) hl)
    (term_agree k hb (fun x => x ∉ C) (fun _ hx => Finset.disjoint_left.mp hbc hx) hr)
  rw [eq_sum k _ hab, eq_sum k ∅ (Finset.empty_subset _), eq_sum k L ha, eq_sum k R hb]
  simp only [term_union k hlr ha hb hab,empty_term]
  rw [mul_mul_mul_comm, hs, mul_mul_mul_comm]

end StrictIsing.Words
