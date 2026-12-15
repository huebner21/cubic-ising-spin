import StrictIsing.Planes
import Mathlib.Analysis.Convex.Hull

/-! The two site mirrors and one bond mirror in the fixed-kernel theorem. -/
noncomputable section
namespace StrictIsing.Cubic
open Finset Folding
open scoped Classical

def twice (z : Site) : Site := fun i => 2 * z i
def doubled (k : ℝ) (z : Site) := pair k 0 (twice z)

def PositiveForm (g : Site → ℝ) (θ : Site → Site) (side : Site → Prop) : Prop :=
  ∀ s : Finset Site, (∀ x ∈ s, side x) → ∀ w : Site → ℝ,
    0 ≤ ∑ x ∈ s, ∑ y ∈ s, w x * w y * g (x - θ y)

def SignedPerm (g : Site → ℝ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin 3)) (x y : Site), (∀ i, |y i| = |x (σ i)|) → g y = g x

structure KernelForms (g : Site → ℝ) : Prop where
  pd : PositiveForm g id (fun _ => True)
  axis : PositiveForm g (axial 0 0) (fun x => 0 ≤ x 0)
  diagonal : PositiveForm g (diag 0 1 false 0) (fun x => x 1 ≤ x 0)
  bond : PositiveForm g (axial 0 1) (fun x => 1 ≤ x 0)

structure StrongKernel (g : Site → ℝ) : Prop extends KernelForms g where
  nonneg : ∀ x, 0 ≤ g x
  origin : g 0 = 1
  symm : SignedPerm g

end StrictIsing.Cubic
