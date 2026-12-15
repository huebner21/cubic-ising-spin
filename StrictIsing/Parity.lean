import StrictIsing.Huang
import StrictIsing.Words

/-!
# Equivalence of the word character and the odd-degree colouring test

The spin product of one colour is the product over its odd sites.
The four spin configurations may be chosen independently, so each
colour's source set must match the corresponding odd sites exactly.
-/

namespace StrictIsing.Words
open IsingModel HigherVoa.Ising
open scoped Classical symmDiff
noncomputable section

variable {V : Type*} [DecidableEq V]

/-- Repeated spin factors cancel, without requiring the ambient type to
be finite. Only the two supports need to be finite. -/
theorem spin_symmDiff (A B : Finset V) (σ : Config V) :
    spinProduct (A ∆ B) σ = spinProduct A σ * spinProduct B σ := by
  have split (S T : Finset V) : spinProduct S σ =
      spinProduct (S \ T) σ * spinProduct (S ∩ T) σ := by
    rw [← spinProduct_union (Finset.disjoint_sdiff_inter S T), Finset.sdiff_union_inter]
  rw [symmDiff_def, Finset.sup_eq_union, spinProduct_union disjoint_sdiff_sdiff,
    split A B, split B A, Finset.inter_comm B A]
  calc
    _ = spinProduct (A \ B) σ * spinProduct (B \ A) σ * spinProduct (A ∩ B) σ ^ 2 := by
        rw [spinProduct_sq, mul_one]
    _ = _ := by ring

/-- An edge in a simple graph has distinct endpoints. Both occur once. -/
theorem spin_single_edge (e : Sym2 V) (hne : ¬e.IsDiag) (σ : Config V) :
    spinProduct (bdry {e}) σ = (edgeSpin σ e : ℝ) := by
  revert hne
  refine Sym2.ind (fun x y => ?_) e
  intro hxy
  have h : x ≠ y := by simpa using hxy
  rw [bdry_singleton, pair_eq_symmDiff h, spin_symmDiff,
    spinProduct_singleton, spinProduct_singleton]
  rfl

/-- The product over a set of labelled copies, allowing repeated
underlying edges, depends only on the sites of odd incidence. -/
theorem spin_src {ι : Type*} [DecidableEq ι] (ends : ι → Sym2 V)
    (hne : ∀ i, ¬(ends i).IsDiag) (I : Finset ι) (σ : Config V) :
    spinProduct (src ends I) σ = ∏ j ∈ I, (edgeSpin σ (ends j) : ℝ) := by
  induction I using Finset.induction_on with
  | empty => simp
  | insert j I hj ih =>
    have hins : insert j I = {j} ∆ I := by
      rw [(Finset.disjoint_singleton_left.mpr hj).symmDiff_eq_sup]
      rfl
    rw [Finset.prod_insert hj, hins, src_symmDiff, src_singleton,
      spin_symmDiff, spin_single_edge _ (hne j), ih]

/-- Group the edge factors by colour and cancel them against the source
insertions. -/
theorem character_parity (G : SimpleGraph V) (s : Colour → Finset V) {n : ℕ}
    (e : Fin n → ↥G.edgeSet) (c : Fin n → Colour) (σ : Colour → Config V) :
    character G s e c σ =
      ∏ i, spinProduct (s i ∆ src (fun j => (e j).val) (cls c i)) (σ i) := by
  have hne (j : Fin n) : ¬(e j).val.IsDiag := G.not_isDiag_of_mem_edgeSet (e j).property
  unfold character sources
  rw [← Finset.prod_fiberwise Finset.univ c
    (fun j => (edgeSpin (σ (c j)) (e j).val : ℝ)), ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [spin_symmDiff, spin_src (fun j => (e j).val) hne]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [(Finset.mem_filter.mp hj).2]

omit [DecidableEq V] in
/-- A nonempty support can be detected by making exactly one spin
negative in exactly one of the four replicas. -/
theorem sources_identically_one_iff (A : Colour → Finset V) :
    (∀ σ : Colour → Config V, (∏ i, spinProduct (A i) (σ i)) = 1) ↔
      ∀ i, A i = ∅ := by
  constructor
  · intro h i
    by_contra hne
    obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    let σ : Colour → Config V := fun j y => if j = i ∧ y = x then .down else .up
    have hu (j : Colour) (hj : j ≠ i) : spinProduct (A j) (σ j) = 1 := by
      simp [spinProduct, σ, hj, Spin.toSign]
    have hi : spinProduct (A i) (σ i) = -1 := by
      unfold spinProduct
      rw [Finset.prod_eq_single_of_mem x hx]
      · simp [σ, Spin.toSign]
      · intro y _ hxy
        simp [σ, hxy, Spin.toSign]
    have hs := h σ
    rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ _)
      (fun j _ hj => hu j hj), hi] at hs
    norm_num at hs
  · intro h σ
    simp [h]

theorem admissible_iff_colourings (G : SimpleGraph V) (s : Colour → Finset V)
    {n : ℕ} (e : Fin n → ↥G.edgeSet) (c : Fin n → Colour) :
    admissible G s e c ↔ c ∈ colourings (fun j => (e j).val) s := by
  unfold admissible
  simp only [character_parity, mem_colourings]
  rw [sources_identically_one_iff]
  exact forall_congr' fun i => Finset.symmDiff_eq_empty.trans eq_comm

/-- Exact agreement with the fixed-total counts in Huang's colouring
inequalities. The proof does not need finiteness of V. -/
theorem count_eq (G : SimpleGraph V) (s : (ZMod 2 × ZMod 2) → Finset V)
    {n : ℕ} (e : Fin n → ↥G.edgeSet) :
    count G s e = (HigherVoa.Ising.colourings (fun j => (e j).val) s).card := by
  unfold count
  congr 1
  ext c
  rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
  exact admissible_iff_colourings G s e c

variable [Fintype V]

/-- Word expansion with Huang's fixed-total colouring counts, grouped
by the number of copies. -/
theorem expansion_colourings (G : SimpleGraph V) [Fintype G.edgeSet] (K : ℝ)
    (s : Colour → Finset V) :
    HasSum (fun n : ℕ => weight G K n *
      ∑ e : Fin n → ↥G.edgeSet, ((colourings (fun j => (e j).val) s).card : ℝ))
      (∏ i, correlation G ⟨1, 0, K⟩ (s i)) := by
  apply (expansion G K s).congr_fun
  intro n
  simp only [count_eq]

/-- The same expansion as an unordered sum over all labelled totals. -/
theorem expansion_colourings_total (G : SimpleGraph V) [Fintype G.edgeSet] {K : ℝ}
    (hK : 0 ≤ K) (s : Colour → Finset V) :
    HasSum (fun t : Total G =>
      weight G K t.1 * ((colourings (fun j => (t.2 j).val) s).card : ℝ))
      (∏ i, correlation G ⟨1, 0, K⟩ (s i)) := by
  apply (expansion_total G hK s).congr_fun
  intro t
  rw [count_eq]

end
end StrictIsing.Words
