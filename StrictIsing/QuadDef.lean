import StrictIsing.Stopping

/-! Local finite quadratures for simultaneous Newton and transverse moments. -/
noncomputable section
namespace StrictIsing.Cubic.Quad
open Filter Finset
open scoped Topology Classical

abbrev Pt := Fin 3 → ℝ
def sqD (x y : Pt) : ℝ := ∑ i, (x i - y i)^2
def rho (x : Pt) : ℝ := Real.sqrt (x 0 ^ 2 + x 1 ^ 2)
def kernel (y x : Pt) : ℝ := (Real.sqrt (sqD x y))⁻¹
def corrected (a x : Pt) : ℝ := rho x ^ 2 - (2/3 : ℝ) * sqD x a
def shift (x : Pt) (i : Fin 3) (t : ℝ) : Pt := x + Pi.single i t
def diff (f : Pt → ℝ) (x : Pt) (i : Fin 3) (t : ℝ) : ℝ :=
  (f (shift x i t) + f (shift x i (-t)) - 2 * f x) / t^2
def TraceZero (f : Pt → ℝ) (x : Pt) : Prop :=
  Tendsto (fun t => ∑ i, diff f x i t) (𝓝[≠] (0 : ℝ)) (𝓝 0)

structure Law where
  s : Finset Pt
  w : Pt → ℝ
  pos : ∀ u ∈ s, 0 ≤ w u
  mass : ∑ u ∈ s, w u = 1

def Law.avg (q : Law) (f : Pt → ℝ) := ∑ u ∈ q.s, q.w u * f u

structure Step (x : Pt) (targets : Finset Pt) extends Law where
  onSphere : ∀ u ∈ s, sqD u x = (rho x / 4)^2
  logAvg : toLaw.avg (fun u => Real.log (rho u)) = Real.log (rho x)
  sqAvg : toLaw.avg (fun u => rho u ^ 2) = rho x ^ 2 + rho x ^ 2 / 24
  matchAvg : ∀ y ∈ targets, toLaw.avg (kernel y) = kernel y x

end StrictIsing.Cubic.Quad
