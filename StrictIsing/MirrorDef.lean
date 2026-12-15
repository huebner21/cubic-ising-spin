import StrictIsing.Geometry

namespace StrictIsing.Cubic
open IsingModel IsingModel.Ambient

/-- Fixed vertices belong to the closed side. Every other orbit has a unique
representative there, and an edge across the two open halves joins partners. -/
structure MirrorOrder (θ : Site → Site) (H : Site → Prop) : Prop where
  inv : Function.Involutive θ
  adj : ∀ x y, (latticeGraph 3).Adj (θ x) (θ y) ↔ (latticeGraph 3).Adj x y
  cover : ∀ x, H x ∨ H (θ x)
  unique : ∀ x, H x → H (θ x) → θ x = x
  cross : ∀ x y, (latticeGraph 3).Adj x y → H x → θ x ≠ x → ¬ H y → θ x = y

end StrictIsing.Cubic
