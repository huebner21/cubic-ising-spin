import StrictIsing.BoxDef

/-! Masked edge sums retain the original normalizer. -/
noncomputable section
namespace StrictIsing.Words
open StrictIsing.Cubic IsingModel IsingModel.Ambient HigherVoa.Ising Finset
open scoped symmDiff Classical

abbrev Pool := Finset (Sym2 Site)
def pool (N : ℕ) : Pool := (univ : Finset ↥(graph N).edgeSet).image
  (fun e => e.val.map Subtype.val)

def energyOn (N : ℕ) (D : Pool) (σ : Config (region N)) : ℝ :=
  ∑ e : ↥(graph N).edgeSet, if e.val.map Subtype.val ∈ D then (edgeSpin σ e.val : ℝ) else 0

def restricted (N : ℕ) (k : ℝ) (D : Pool) (S : Finset Site) : ℝ :=
  if h : S ⊆ region N then
    (partitionFunction (graph N) ⟨1,0,k⟩)⁻¹ *
      ∑ σ : Config (region N), spinProduct (liftFinset S h) σ * Real.exp (k * energyOn N D σ)
  else 0

def masked {N : ℕ} (t : BoxWord N) (s : Colour → Finset Site) (D : Colour → Pool) :=
  (colourings (ends t) s).filter (fun c => ∀ j, ends t j ∈ D (c j))

end StrictIsing.Words
