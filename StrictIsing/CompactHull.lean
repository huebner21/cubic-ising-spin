import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section
namespace StrictIsing.Cubic.Quad
open Finset
open scoped Classical Topology

variable {ι : Type} [Fintype ι]

private def layer (s : Set (ι → ℝ)) (m : ℕ) :=
  (fun t : (Fin m → ℝ) × (Fin m → ι → ℝ) => ∑ j, t.1 j • t.2 j) ''
    (stdSimplex ℝ (Fin m) ×ˢ {z : Fin m → ι → ℝ | ∀ j, z j ∈ s})

omit [Fintype ι] in
private theorem layer_compact {s : Set (ι → ℝ)} (hs : IsCompact s) (m : ℕ) :
    IsCompact (layer s m) := by
  apply IsCompact.image
  · exact (isCompact_stdSimplex ℝ _).prod (isCompact_pi_infinite fun _ => hs)
  · apply continuous_finset_sum
    intro i _
    exact ((continuous_apply i).comp continuous_fst).smul ((continuous_apply i).comp continuous_snd)

private theorem size {J : Type} [Fintype J] {z : J → ι → ℝ}
    (hi : AffineIndependent ℝ z) :
    Fintype.card J < Module.finrank ℝ (ι → ℝ) + 2 := by
  cases isEmpty_or_nonempty J with
  | inl h => simp
  | inr h =>
    obtain ⟨j⟩ := h
    have hc := ((affineIndependent_iff_linearIndependent_vsub ℝ z j).mp hi).fintype_card_le_finrank
    have he : Fintype.card {i : J // i ≠ j} = Fintype.card J - 1 := by
      simp
    rw [he] at hc
    omega

/-- Finite-dimensional compactness follows by reindexing each affinely
independent representation onto a bounded finite ordinal. -/
theorem compact_convex_hull {s : Set (ι → ℝ)} (hs : IsCompact s) :
    IsCompact (convexHull ℝ s) := by
  let d := Module.finrank ℝ (ι → ℝ) + 2
  have he : convexHull ℝ s = ⋃ m : Fin d, layer s m := by
    ext x
    constructor
    · intro hx
      obtain ⟨J,inst,z,w,hz,hi,hw,hm,hx'⟩ := eq_pos_convex_span_of_mem_convexHull hx
      let e := (Fintype.equivFin J).symm
      refine Set.mem_iUnion.mpr ⟨⟨Fintype.card J, size hi⟩,
        (w ∘ e, z ∘ e), ⟨⟨fun i => (hw _).le, (e.sum_comp w).trans hm⟩,
        fun i => hz ⟨_,rfl⟩⟩, ?_⟩
      exact (e.sum_comp fun i => w i • z i).trans hx'
    · intro hx
      obtain ⟨m,⟨w,z⟩,⟨⟨hw,hm⟩,hz⟩,rfl⟩ := Set.mem_iUnion.mp hx
      exact mem_convexHull_of_exists_fintype w z hw hm hz rfl
  rw [he]
  exact isCompact_iUnion fun _ => layer_compact hs _

end StrictIsing.Cubic.Quad
