import StrictIsing.BoxDef

/-!
# Labelled current words on the cubic exhaustion

The words use edges of the actual induced finite graph. Mapping their
endpoints into the ambient lattice transports every colour's source set
by the same injection, preserving the admissible colouring set.
-/

namespace StrictIsing.Words
open StrictIsing.Cubic IsingModel IsingModel.Ambient HigherVoa.Ising
open scoped symmDiff Classical
noncomputable section

variable {N : ℕ} {k : ℝ}

/-- Sending a lifted finite support back to the ambient lattice recovers
the original support. -/
theorem image_lift {A : Finset Site} (hA : A ⊆ region N) :
    (liftFinset A hA).image Subtype.val = A := by
  ext x
  rw [Finset.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (mem_liftFinset hA y).mp hy
  · intro hx
    exact ⟨⟨x, hA hx⟩, (mem_liftFinset hA _).mpr hx, rfl⟩

theorem box_colourings (t : BoxWord N) (s : Colour → Finset Site)
    (hs : ∀ i, s i ⊆ region N) :
    colourings (ends t) s =
      colourings (fun j => (t.2 j).val) (fun i => liftFinset (s i) (hs i)) := by
  ext c
  rw [mem_colourings, mem_colourings]
  apply forall_congr'
  intro i
  unfold ends
  rw [src_map (g := fun a : region N => a.val) Subtype.val_injective]
  conv_lhs => rhs; rw [← image_lift (hs i)]
  exact (Finset.image_injective Subtype.val_injective).eq_iff

theorem stage_lift {A : Finset Site} (k : ℝ) (hA : A ⊆ region N) :
    stage k A N = correlation (graph N) ⟨1, 0, k⟩ (liftFinset A hA) := by
  unfold stage
  rw [correlationAlongExhaustion_of_subset _ _ _ hA]
  rfl

/-- All four finite-volume correlations at once, with one common weight
on the countable set of labelled words. -/
theorem box_expansion (hk : 0 ≤ k) (s : Colour → Finset Site)
    (hs : ∀ i, s i ⊆ region N) :
    HasSum (fun t : BoxWord N => mass k t * ((colourings (ends t) s).card : ℝ))
      (∏ i, stage k (s i) N) := by
  rw [Finset.prod_congr rfl (fun i _ => stage_lift k (hs i))]
  apply (expansion_colourings_total (graph N) hk
    (fun i => liftFinset (s i) (hs i))).congr_fun
  intro t
  rw [box_colourings t s hs]
  rfl

private theorem empty_stage (k : ℝ) (N : ℕ) : stage k ∅ N = 1 := by
  rw [stage_lift k (Finset.empty_subset (region N))]
  have e : liftFinset ∅ (Finset.empty_subset (region N)) = ∅ := by
    ext x
    simp [mem_liftFinset]
  rw [e, correlation_empty]

private theorem two_in {x y : Site} (hx : x ∈ region N) (hy : y ∈ region N) :
    two x y ⊆ region N := by
  intro p hp
  rcases Finset.mem_symmDiff.mp hp with h | h
  · exact Finset.singleton_subset_iff.mpr hx h.1
  · exact Finset.singleton_subset_iff.mpr hy h.1

private theorem box_two_colours (hk : 0 ≤ k) (X Y : Finset Site)
    (hX : X ⊆ region N) (hY : Y ⊆ region N) :
    HasSum (fun t : BoxWord N => mass k t *
      ((colourings (ends t) (pairSrc ((0, 0) : F2) (0, 1) X Y (fun _ => ∅))).card : ℝ))
      (stage k X N * stage k Y N) := by
  let s := pairSrc ((0, 0) : F2) (0, 1) X Y (fun _ => ∅)
  have hs : ∀ i, s i ⊆ region N := by
    intro i
    unfold s pairSrc
    split_ifs
    · exact hX
    · exact hY
    · exact Finset.empty_subset _
  have h := box_expansion hk s hs
  rw [prod_F2] at h
  have h₂ : s (1, 0) = ∅ := rfl
  have h₃ : s (1, 1) = ∅ := rfl
  rw [h₂, h₃, empty_stage, mul_one, mul_one] at h
  exact h

theorem box_pair (hk : 0 ≤ k) {a b c d : Site}
    (ha : a ∈ region N) (hb : b ∈ region N) (hc : c ∈ region N) (hd : d ∈ region N) :
    HasSum (fun t : BoxWord N => mass k t * pairCount (ends t) a b c d)
      (rowG N k a b * rowG N k c d) :=
  box_two_colours hk _ _ (two_in ha hb) (two_in hc hd)

theorem box_line (hk : 0 ≤ k) {a b c d : Site}
    (ha : a ∈ region N) (hb : b ∈ region N) (hc : c ∈ region N) (hd : d ∈ region N) :
    HasSum (fun t : BoxWord N => mass k t * lineCount (ends t) a b c d)
      (stage k (Cubic.marks a b c d) N) := by
  have hA : Cubic.marks a b c d ⊆ region N := by
    intro x hx
    rcases Finset.mem_symmDiff.mp hx with h | h
    · exact two_in ha hb h.1
    · exact two_in hc hd h.1
  have h := box_two_colours hk ∅ _ (Finset.empty_subset _) hA
  rw [empty_stage, one_mul] at h
  unfold lineCount
  rw [symmDiff_assoc ({a} ∆ {b} : Finset Site) {c} {d}]
  exact h

theorem box_visit (hk : 0 ≤ k) {a b c d : Site}
    (ha : a ∈ region N) (hb : b ∈ region N) (hc : c ∈ region N) (hd : d ∈ region N)
    {z : Site} (hz : z ∈ region N) :
    HasSum (fun t : BoxWord N => mass k t *
      ((colourings (ends t) (src4 ({a} ∆ {z}) ({b} ∆ {z}) ({c} ∆ {z}) ({d} ∆ {z}))).card : ℝ))
      (rowG N k a z * rowG N k b z * rowG N k c z * rowG N k d z) := by
  let s := src4 (two a z) (two b z) (two c z) (two d z)
  have hs : ∀ i, s i ⊆ region N := by
    intro i
    unfold s src4
    split_ifs
    · exact two_in ha hz
    · exact two_in hb hz
    · exact two_in hc hz
    · exact two_in hd hz
  have h := box_expansion hk s hs
  rw [prod_F2] at h
  exact h

end
end StrictIsing.Words
