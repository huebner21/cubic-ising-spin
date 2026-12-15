import StrictIsing.Parity
import StrictIsing.Geometry

noncomputable section
namespace StrictIsing.Words
open StrictIsing.Cubic IsingModel IsingModel.Ambient HigherVoa.Ising Finset
open scoped symmDiff Classical

abbrev region (N : ℕ) := (cubicExhaustion 3).volume N
abbrev graph (N : ℕ) := inducedGraph (latticeGraph 3) (region N)
abbrev BoxWord (N : ℕ) := Total (graph N)
def ends {N : ℕ} (t : BoxWord N) (i : Fin t.1) : Sym2 Site :=
  (t.2 i).val.map Subtype.val

theorem not_diag {N : ℕ} (t : BoxWord N) (i : Fin t.1) : ¬ (ends t i).IsDiag := by
  unfold ends
  rw [Sym2.isDiag_map Subtype.val_injective]
  exact (graph N).not_isDiag_of_mem_edgeSet (t.2 i).property

def mass {N : ℕ} (k : ℝ) (t : BoxWord N) := weight (graph N) k t.1
def two (x y : Site) : Finset Site := {x} ∆ {y}
def rowG (N : ℕ) (k : ℝ) (x y : Site) := stage k (two x y) N

variable {N : ℕ} {k : ℝ}

theorem mass_nonneg (hk : 0 ≤ k) (t : BoxWord N) : 0 ≤ mass k t :=
  weight_nonneg _ hk _

end StrictIsing.Words
