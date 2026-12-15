/-
Adapted from Zhongpu Qiu, Universal rotational invariance of two-point functions
in cubic lattice models, rp-rotation-lean, commit 371626b2359e5b23be0e87f1473fa389364db8a7.
CC BY 4.0. See third_party/Qiu/LICENSE and third_party/Qiu/README.md.
Modified for Lean 4.29.0, combined imports, sections and adjusted proofs.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Periodic
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Distribution.TemperedDistribution
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Combinatorics.SetFamily.FourFunctions
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Quotient
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.GroupTheory.Index
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Equiv.Set
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.SimpleFuncDense
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.HasLaw
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Ultrafilter
import Mathlib.Topology.UniformSpace.HeineCantor

/-! Source 0 · MathlibProbe.CubicIsingTwoPoint. -/
section
/-! Finite free-boundary, zero-field nearest-neighbour Ising correlations and
their signed-permutation symmetry. The thermodynamic-limit theorem quantifies
over limits of these actual finite spin sums. -/

noncomputable section
open Filter Finset
open scoped Topology BigOperators
namespace IsingScaling
abbrev Site := Fin 3 → ℤ

def cube (L : ℕ) : Finset Site :=
  Fintype.piFinset (fun _ : Fin 3 => Finset.Icc (-(L : ℤ)) (L : ℤ))

def latticeDistance (x y : Site) : ℕ := ∑ i, (x i - y i).natAbs

private def signCoord (s : Bool) (a : ℤ) : ℤ := if s then -a else a

private theorem sign_twice (s : Bool) (a : ℤ) : signCoord s (signCoord s a) = a := by
  cases s <;> simp [signCoord]

def signedPerm (p : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) : Equiv.Perm Site where
  toFun x i := signCoord (s i) (x (p i))
  invFun y j := signCoord (s (p.symm j)) (y (p.symm j))
  left_inv x := by funext j; simp [sign_twice]
  right_inv y := by funext i; simp [sign_twice]

@[simp] theorem signedPerm_zero (p : Equiv.Perm (Fin 3)) (s) :
    signedPerm p s 0 = 0 := by
  funext i
  change signCoord (s i) 0 = 0
  cases s i <;> simp [signCoord]

theorem signedPerm_distance (p : Equiv.Perm (Fin 3)) (s) (x y : Site) :
    latticeDistance (signedPerm p s x) (signedPerm p s y) = latticeDistance x y := by
  unfold latticeDistance
  calc
    _ = ∑ i, (x (p i) - y (p i)).natAbs := by
      apply Finset.sum_congr rfl
      intro i _
      change (signCoord (s i) _ - signCoord (s i) _).natAbs = _
      cases s i
      · rfl
      · change (-x (p i) - -y (p i)).natAbs = _
        rw [show -x (p i) - -y (p i) = -(x (p i) - y (p i)) by omega, Int.natAbs_neg]
    _ = _ := Equiv.sum_comp p (fun i => (x i - y i).natAbs)

theorem signedPerm_cube (p : Equiv.Perm (Fin 3)) (s) (L) (x : Site) :
    x ∈ cube L ↔ signedPerm p s x ∈ cube L := by
  simp only [cube, Fintype.mem_piFinset, Finset.mem_Icc]
  constructor
  · intro h i
    change _ ≤ signCoord (s i) (x (p i)) ∧ signCoord (s i) (x (p i)) ≤ _
    have hi := h (p i)
    cases s i <;> simp [signCoord] <;> omega
  · intro h i
    have hi := h (p.symm i)
    change _ ≤ signCoord _ (x (p (p.symm i))) ∧ signCoord _ (x (p (p.symm i))) ≤ _ at hi
    simp only [Equiv.apply_symm_apply] at hi
    cases hs : s (p.symm i) <;> simp [hs, signCoord] at hi <;> omega

abbrev Spin (L : ℕ) := ↥(cube L) → Bool

def value (b : Bool) : ℝ := if b then 1 else -1

def occupation (L : ℕ) (σ : Spin L) (x : Site) : ℝ :=
  if h : x ∈ cube L then value (σ ⟨x, h⟩) else 0

/-- The factor one half counts each undirected nearest-neighbour bond once. -/
def interaction (L : ℕ) (σ : Spin L) : ℝ :=
  (∑ x : ↥(cube L), ∑ y : ↥(cube L),
    if latticeDistance x y = 1 then value (σ x) * value (σ y) else 0) / 2

def gibbsWeight (β : ℝ) (L : ℕ) (σ : Spin L) : ℝ :=
  Real.exp (β * interaction L σ)

def freeTwoPoint (β : ℝ) (L : ℕ) (x : Site) : ℝ :=
  (∑ σ : Spin L, gibbsWeight β L σ * occupation L σ 0 * occupation L σ x) /
  (∑ σ : Spin L, gibbsWeight β L σ)

def IsFreeTwoPoint (β : ℝ) (g : Site → ℝ) : Prop :=
  ∀ x, Tendsto (fun L => freeTwoPoint β L x) atTop (𝓝 (g x))

private def boxPerm (L) (p : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) : Equiv.Perm ↥(cube L) :=
  (signedPerm p s).subtypeEquiv (signedPerm_cube p s L)

private theorem weight_reindex (β L) (p : Equiv.Perm (Fin 3)) (s) (σ : Spin L) :
    gibbsWeight β L (σ ∘ boxPerm L p s) = gibbsWeight β L σ := by
  let e := boxPerm L p s
  have hd (x y : ↥(cube L)) : latticeDistance (e x) (e y) = latticeDistance x y :=
    signedPerm_distance p s x y
  let term (x y : ↥(cube L)) : ℝ :=
    if latticeDistance x y = 1 then value (σ x) * value (σ y) else 0
  apply congrArg (fun t : ℝ => Real.exp (β * (t / 2)))
  calc
    _ = ∑ x, ∑ y, term (e x) (e y) := by simp only [term, hd, Function.comp_apply]; rfl
    _ = ∑ x, ∑ y, term x y := by
      simp_rw [fun x => Equiv.sum_comp e (term (e x))]
      exact Equiv.sum_comp e (fun x => ∑ y, term x y)

private theorem occupation_reindex (L) (p : Equiv.Perm (Fin 3)) (s) (σ : Spin L) (x) :
    occupation L (σ ∘ boxPerm L p s) x = occupation L σ (signedPerm p s x) := by
  unfold occupation
  by_cases hx : x ∈ cube L
  · simp [hx, (signedPerm_cube p s L x).mp hx, boxPerm]
  · have hx' := mt (signedPerm_cube p s L x).mpr hx
    simp only [hx, hx', dite_false]

theorem freeTwoPoint_signedPerm (β L) (p : Equiv.Perm (Fin 3)) (s) (x) :
    freeTwoPoint β L (signedPerm p s x) = freeTwoPoint β L x := by
  classical
  let e : Equiv.Perm (Spin L) := (boxPerm L p s).symm.arrowCongr (Equiv.refl Bool)
  let f (σ : Spin L) := gibbsWeight β L σ * occupation L σ 0 * occupation L σ x
  have hσ (σ : Spin L) : f (e σ) =
      gibbsWeight β L σ * occupation L σ 0 * occupation L σ (signedPerm p s x) := by
    change gibbsWeight β L (σ ∘ boxPerm L p s) * occupation L (σ ∘ boxPerm L p s) 0 *
      occupation L (σ ∘ boxPerm L p s) x = _
    rw [weight_reindex, occupation_reindex, occupation_reindex, signedPerm_zero]
  unfold freeTwoPoint
  congr 1
  exact (Finset.sum_congr rfl (fun σ _ => (hσ σ).symm)).trans (Equiv.sum_comp e f)

theorem freeLimit_signedPerm {β g} (h : IsFreeTwoPoint β g)
    (p : Equiv.Perm (Fin 3)) (s) (x) : g (signedPerm p s x) = g x := by
  apply tendsto_nhds_unique (h (signedPerm p s x))
  simpa only [freeTwoPoint_signedPerm] using h x

end IsingScaling
end
end

/-! Source 1 · MathlibProbe.IsingSiteReflection. -/
section
/-! Site reflection of the zero-field Ising spin sum in a symmetric free box. -/
open Finset
open scoped BigOperators
noncomputable section
namespace IsingScaling

abbrev BoxSite (L : ℕ) := ↥(cube L)

/-- Site mirrors separate strict half-boxes: no nearest-neighbour edge
joins their interiors. Fixed wall vertices are retained in both copies. -/
structure BoxSiteMirror (L : ℕ) where
  tip : BoxSite L → ℤ
  refl : Equiv.Perm (BoxSite L)
  invol (x) : refl (refl x) = x
  wall (x) : tip x = 0 → refl x = x
  neg (x) : tip (refl x) = -tip x
  dist (x y) : latticeDistance (refl x) (refl y) = latticeDistance x y
  separated (x y) : tip x < 0 → 0 < tip y → latticeDistance x y ≠ 1

namespace BoxSiteMirror
variable {L : ℕ} (M : BoxSiteMirror L)
abbrev Wall := {x : BoxSite L // M.tip x = 0} → Bool
abbrev Half := {x : BoxSite L // 0 < M.tip x} → Bool

def pack (σ : Spin L) : M.Wall × M.Half × M.Half :=
  (fun x ↦ σ x, fun x ↦ σ x, fun x ↦ σ (M.refl x))

def paste (k : M.Wall × M.Half × M.Half) (x : BoxSite L) : Bool :=
  if h : M.tip x = 0 then k.1 ⟨x,h⟩ else
  if hp : 0 < M.tip x then k.2.1 ⟨x,hp⟩ else
  k.2.2 ⟨M.refl x, by rw [M.neg]; omega⟩

def equiv : Spin L ≃ M.Wall × M.Half × M.Half where
  toFun := M.pack
  invFun := M.paste
  left_inv σ := by
    funext x
    unfold paste pack
    split
    · rfl
    split
    · rfl
    simp [M.invol]
  right_inv k := by
    rcases k with ⟨b,u,v⟩
    apply Prod.ext
    · funext x
      simp [pack, paste, x.property]
    apply Prod.ext
    · funext x
      simp [pack, paste, x.property, x.property.ne']
    · funext x
      have hx := x.property
      simp [pack, paste, M.neg, M.invol, hx.ne', not_lt.mpr hx.le]

private def term (σ : Spin L) (x y : BoxSite L) : ℝ :=
  if latticeDistance x y = 1 then value (σ x) * value (σ y) else 0

private def halfTerm (σ : Spin L) (x y : BoxSite L) : ℝ :=
  if 0 ≤ M.tip x ∧ 0 ≤ M.tip y then
    if M.tip x = 0 ∧ M.tip y = 0 then term σ x y / 2 else term σ x y
  else 0

private lemma term_split (σ : Spin L) (x y : BoxSite L) :
    term σ x y = M.halfTerm σ x y +
        M.halfTerm (σ ∘ M.refl) (M.refl x) (M.refl y) := by
  unfold halfTerm term
  simp only [M.neg, M.dist, Function.comp_apply, M.invol]
  by_cases he : latticeDistance x y = 1
  · have hn := M.separated x y
    have hn' := M.separated y x
    have hs : latticeDistance y x = latticeDistance x y := by
      unfold latticeDistance
      apply sum_congr rfl
      intro i _
      rw [show (y.val i - x.val i) = -(x.val i - y.val i) by omega, Int.natAbs_neg]
    rw [hs] at hn'
    simp only [he, ite_true]
    split_ifs <;> first | (exfalso; omega) | ring
  · simp [he]

def halfEnergy (σ : Spin L) : ℝ := (∑ x, ∑ y, M.halfTerm σ x y) / 2

private theorem energy_split (σ : Spin L) :
    interaction L σ = M.halfEnergy σ + M.halfEnergy (σ ∘ M.refl) := by
  change (∑ x, ∑ y, term σ x y) / 2 = _
  simp_rw [M.term_split σ]
  simp only [sum_add_distrib]
  simp_rw [fun x => Equiv.sum_comp M.refl (M.halfTerm (σ ∘ M.refl) (M.refl x))]
  rw [Equiv.sum_comp M.refl (fun x => ∑ y, M.halfTerm (σ ∘ M.refl) x y), add_div]
  rfl

private theorem halfEnergy_congr {σ τ : Spin L}
    (h : ∀ x, 0 ≤ M.tip x → σ x = τ x) : M.halfEnergy σ = M.halfEnergy τ := by
  unfold halfEnergy
  congr 1
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  by_cases he : 0 ≤ M.tip x ∧ 0 ≤ M.tip y
  · simp [halfTerm, term, he, h x he.1, h y he.2]
  · simp [halfTerm, he]

private theorem paste_energy (b : M.Wall) (u v : M.Half) :
    interaction L (M.paste (b,u,v)) =
      M.halfEnergy (M.paste (b,u,u)) + M.halfEnergy (M.paste (b,v,v)) := by
  rw [M.energy_split]
  congr 1
  · apply M.halfEnergy_congr
    intro x hx
    by_cases hz : M.tip x = 0
    · simp [paste, hz]
    · simp [paste, hz, lt_of_le_of_ne hx (Ne.symm hz)]
  · apply M.halfEnergy_congr
    intro x hx
    by_cases hz : M.tip x = 0
    · simp [Function.comp_apply, M.wall x hz, paste, hz]
    · have hp : 0 < M.tip x := by omega
      simp [Function.comp_apply, paste, M.neg, hz, hp, M.invol, not_lt.mpr hx]

/-- The actual Gibbs quadratic form is a sum of squares indexed by
the common spins on the reflection plane. F may depend on all wall spins. -/
theorem reflection_positive (β : ℝ) (F : M.Wall → M.Half → ℝ) :
    0 ≤ ∑ σ : Spin L, gibbsWeight β L σ *
      F (M.pack σ).1 (M.pack σ).2.1 * F (M.pack σ).1 (M.pack σ).2.2 := by
  classical
  let a (b : M.Wall) (u : M.Half) := Real.exp (β * M.halfEnergy (M.paste (b,u,u))) * F b u
  let integrand (σ : Spin L) := gibbsWeight β L σ *
      F (M.pack σ).1 (M.pack σ).2.1 * F (M.pack σ).1 (M.pack σ).2.2
  change 0 ≤ ∑ σ, integrand σ
  rw [← Equiv.sum_comp M.equiv.symm integrand]
  have hex (b : M.Wall) (u v : M.Half) :
      integrand (M.equiv.symm (b,u,v)) = a b u * a b v := by
    have hk : M.pack (M.equiv.symm (b,u,v)) = (b,u,v) := M.equiv.apply_symm_apply _
    unfold integrand
    rw [hk]
    change gibbsWeight β L (M.paste (b,u,v)) * F b u * F b v = _
    simp only [gibbsWeight, M.paste_energy, mul_add, Real.exp_add, a]
    ring
  simp only [Fintype.sum_prod_type, hex]
  apply sum_nonneg
  intro b _
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul]
  exact mul_self_nonneg _

end BoxSiteMirror

/-- Finite free-boundary two-point function with both insertions in the cube. -/
def boxCorrelation (β : ℝ) (L : ℕ) (x y : BoxSite L) : ℝ :=
  (∑ σ : Spin L, gibbsWeight β L σ * value (σ x) * value (σ y)) /
    ∑ σ : Spin L, gibbsWeight β L σ

namespace BoxSiteMirror
variable {L : ℕ} (M : BoxSiteMirror L)

private def readHalf (b : M.Wall) (u : M.Half) (x : BoxSite L)
    (hx : 0 ≤ M.tip x) : ℝ :=
  if h : M.tip x = 0 then value (b ⟨x,h⟩) else value (u ⟨x, by omega⟩)

private lemma readHalf_first (σ : Spin L) (x : BoxSite L) (hx : 0 ≤ M.tip x) :
    M.readHalf (M.pack σ).1 (M.pack σ).2.1 x hx = value (σ x) := by
  unfold readHalf pack
  split <;> rfl

private lemma readHalf_second (σ : Spin L) (x : BoxSite L) (hx : 0 ≤ M.tip x) :
    M.readHalf (M.pack σ).1 (M.pack σ).2.2 x hx = value (σ (M.refl x)) := by
  unfold readHalf pack
  split
  · rename_i h
    rw [M.wall x h]
  · rfl

/-- Positivity of the reflected Gibbs two-point matrix, including tests whose
sites meet the mirror. The coefficients can have either sign. -/
theorem twoPoint_reflection_positive {ι : Type*} [Fintype ι]
    (β : ℝ) (x : ι → BoxSite L) (hx : ∀ i, 0 ≤ M.tip (x i)) (c : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, c i * c j * boxCorrelation β L (x i) (M.refl (x j)) := by
  classical
  let F (b : M.Wall) (u : M.Half) := ∑ i, c i * M.readHalf b u (x i) (hx i)
  have h := M.reflection_positive β F
  dsimp only [F] at h
  simp only [M.readHalf_first, M.readHalf_second] at h
  have hZ : 0 ≤ ∑ σ : Spin L, gibbsWeight β L σ :=
    Finset.sum_nonneg fun σ _ => (Real.exp_pos _).le
  have hswap (a : Spin L → ι → ι → ℝ) :
      (∑ i, ∑ j, ∑ σ, a σ i j) = ∑ σ, ∑ i, ∑ j, a σ i j := by
    calc
      _ = ∑ i, ∑ σ, ∑ j, a σ i j :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  unfold boxCorrelation
  simp_rw [← mul_div_assoc, Finset.mul_sum]
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
  rw [← div_eq_mul_inv]
  apply div_nonneg _ hZ
  rw [hswap]
  refine h.trans_eq ?_
  symm
  apply Finset.sum_congr rfl
  intro σ _
  rw [Finset.mul_sum _ _ (gibbsWeight β L σ), Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

end BoxSiteMirror

private def latticeMirror (L : ℕ) (p : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) :
    Equiv.Perm (BoxSite L) := (signedPerm p s).subtypeEquiv (signedPerm_cube p s L)

/-- Pull the mirror back by a signed permutation of the cube. This also
transports every test on the corresponding closed half-box. -/
def BoxSiteMirror.reindex {L : ℕ} (M : BoxSiteMirror L)
    (p : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) : BoxSiteMirror L := by
  let e := latticeMirror L p s
  have hd (x y : BoxSite L) : latticeDistance (e x) (e y) = latticeDistance x y :=
    signedPerm_distance p s x y
  refine ⟨M.tip ∘ e, e.trans (M.refl.trans e.symm), ?_, ?_, ?_, ?_, ?_⟩
  · intro x; simp [M.invol]
  · intro x hx; simpa using congrArg e.symm (M.wall (e x) hx)
  · intro x; simp [M.neg]
  · intro x y
    simp only [Equiv.trans_apply]
    rw [← hd (e.symm (M.refl (e x))) (e.symm (M.refl (e y)))]
    simp [M.dist, hd]
  · intro x y hx hy
    simpa only [hd] using M.separated (e x) (e y) hx hy

def axisSiteMirror (L : ℕ) : BoxSiteMirror L := by
  let r := latticeMirror L (Equiv.refl _) (fun i => decide (i = 0))
  have r0 (x : BoxSite L) : (r x).val 0 = -x.val 0 := rfl
  have r1 (x : BoxSite L) : (r x).val 1 = x.val 1 := rfl
  have r2 (x : BoxSite L) : (r x).val 2 = x.val 2 := rfl
  refine ⟨fun x => x.val 0, r, ?_, ?_, r0, ?_, ?_⟩
  · intro x
    apply Subtype.ext
    funext i
    fin_cases i <;> simp [r0, r1, r2]
  · intro x hx
    apply Subtype.ext
    funext i
    fin_cases i <;> simp [r0, r1, r2, hx]
  · intro x y
    exact signedPerm_distance _ _ x y
  · intro x y hx hy h
    simp only [latticeDistance, Fin.sum_univ_three] at h
    dsimp only at hx hy
    omega

def diagonalSiteMirror (L : ℕ) : BoxSiteMirror L := by
  let r := latticeMirror L (Equiv.swap 0 1) (fun _ => false)
  have r0 (x : BoxSite L) : (r x).val 0 = x.val 1 := rfl
  have r1 (x : BoxSite L) : (r x).val 1 = x.val 0 := rfl
  have r2 (x : BoxSite L) : (r x).val 2 = x.val 2 := rfl
  refine ⟨fun x => x.val 0 - x.val 1, r, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    apply Subtype.ext
    funext i
    fin_cases i <;> simp [r0, r1, r2]
  · intro x hx
    have he : x.val 0 = x.val 1 := by dsimp only at hx; omega
    apply Subtype.ext
    funext i
    fin_cases i <;> simp [r0, r1, r2, he]
  · intro x
    simp only [r0, r1]; omega
  · intro x y
    exact signedPerm_distance _ _ x y
  · intro x y hx hy h
    simp only [latticeDistance, Fin.sum_univ_three] at h
    dsimp only at hx hy
    omega






/-- Two insertions in a centered cube, with the same zero extension outside
as the one-insertion displacement function freeTwoPoint. -/
def freePair (β : ℝ) (L : ℕ) (x y : Site) : ℝ :=
  (∑ σ : Spin L, gibbsWeight β L σ * occupation L σ x * occupation L σ y) /
    ∑ σ : Spin L, gibbsWeight β L σ

@[simp] theorem freePair_origin (β L x) : freePair β L 0 x = freeTwoPoint β L x := rfl

theorem boxCorrelation_eq_freePair (β L) (x y : BoxSite L) :
    boxCorrelation β L x y = freePair β L x y := by
  simp only [freePair, boxCorrelation, occupation, x.property, y.property, dite_true]

open Filter
open scoped Topology

def IsFreePairLimit (β : ℝ) (G : Site → Site → ℝ) : Prop :=
  ∀ x y, Tendsto (fun L => freePair β L x y) atTop (𝓝 (G x y))

theorem IsFreePairLimit.origin {β G} (h : IsFreePairLimit β G) :
    IsFreeTwoPoint β (G 0) := fun x => h 0 x

theorem abs_freePair_le_one (β L x y) : |freePair β L x y| ≤ 1 := by
  have hZ : 0 < ∑ σ : Spin L, gibbsWeight β L σ :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hspin (s : Bool) : |value s| = 1 := by cases s <;> norm_num [value]
  rw [freePair, abs_div, abs_of_pos hZ, div_le_one hZ]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro σ _
  have hw : 0 < gibbsWeight β L σ := Real.exp_pos _
  by_cases hx : x ∈ cube L <;> by_cases hy : y ∈ cube L <;>
    simp [occupation, hx, hy, abs_mul, abs_of_pos hw, hspin, hw.le]

theorem IsFreePairLimit.abs_le_one {β G} (h : IsFreePairLimit β G) (x y) :
    |G x y| ≤ 1 :=
  le_of_tendsto (h x y).abs (Filter.Eventually.of_forall fun _ => abs_freePair_le_one _ _ _ _)

private theorem eventually_mem_cube (x : Site) : ∀ᶠ L : ℕ in atTop, x ∈ cube L := by
  filter_upwards [eventually_ge_atTop (∑ i, (x i).natAbs)] with L hL
  simp only [cube, Fintype.mem_piFinset, Finset.mem_Icc]
  intro i
  have hi : (x i).natAbs ≤ ∑ j, (x j).natAbs :=
    Finset.single_le_sum (f := fun j => (x j).natAbs) (fun j _ => Nat.zero_le _) (mem_univ i)
  omega

/-- Positivity passes to any joint thermodynamic limit of the original two-site
spin sums. The finite mirrors must realize the indicated lattice map on each
centered cube; both the coordinate and the face-diagonal mirrors satisfy this. -/
theorem IsFreePairLimit.reflected_positive {β G} (hG : IsFreePairLimit β G)
    (t : Site → ℤ) (r : Site → Site) (M : ∀ L, BoxSiteMirror L)
    (ht : ∀ L (x : BoxSite L), (M L).tip x = t x)
    (hr : ∀ L (x : BoxSite L), ((M L).refl x).val = r x)
    {ι : Type*} [Fintype ι] (x : ι → Site) (hx : ∀ i, 0 ≤ t (x i)) (c : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, c i * c j * G (x i) (r (x j)) := by
  classical
  have hlim : Tendsto (fun L : ℕ => ∑ i, ∑ j, c i * c j * freePair β L (x i) (r (x j)))
      atTop (𝓝 (∑ i, ∑ j, c i * c j * G (x i) (r (x j)))) :=
    tendsto_finset_sum _ fun i _ => tendsto_finset_sum _ fun j _ =>
      tendsto_const_nhds.mul (hG _ _)
  apply ge_of_tendsto hlim
  have hall : ∀ᶠ L : ℕ in atTop, ∀ i, x i ∈ cube L :=
      Filter.eventually_all.mpr fun i => eventually_mem_cube (x i)
  filter_upwards [hall] with L hL
  let y (i : ι) : BoxSite L := ⟨x i, hL i⟩
  have hy (i : ι) : 0 ≤ (M L).tip (y i) := by rw [ht]; exact hx i
  have hpos := (M L).twoPoint_reflection_positive β y hy c
  simpa only [boxCorrelation_eq_freePair, hr, y] using hpos

theorem IsFreePairLimit.axis_reflected_positive {β G} (hG : IsFreePairLimit β G)
    {ι : Type*} [Fintype ι] (x : ι → Site) (hx : ∀ i, 0 ≤ x i 0) (c : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, c i * c j *
      G (x i) (signedPerm (Equiv.refl _) (fun k => decide (k = 0)) (x j)) :=
  hG.reflected_positive (fun v => v 0) _ axisSiteMirror (fun _ _ => rfl) (fun _ _ => rfl) x hx c

theorem IsFreePairLimit.diagonal_reflected_positive {β G} (hG : IsFreePairLimit β G)
    {ι : Type*} [Fintype ι] (x : ι → Site) (hx : ∀ i, 0 ≤ x i 0 - x i 1) (c : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, c i * c j *
      G (x i) (signedPerm (Equiv.swap 0 1) (fun _ => false) (x j)) :=
  hG.reflected_positive (fun v => v 0 - v 1) _ diagonalSiteMirror
    (fun _ _ => rfl) (fun _ _ => rfl) x hx c



namespace Packet

/-- Positivity of every shifted Hankel matrix of a scalar packet. -/
def HankelPositive (a : ℕ → ℝ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (d : ι → ℕ) (c : ι → ℝ) (n : ℕ),
    0 ≤ ∑ i, ∑ j, c i * c j * a (n + d i + d j)

def diff (a : ℕ → ℝ) (n : ℕ) : ℝ := a n - a (n+1)

theorem HankelPositive.diff_twice {a : ℕ → ℝ} (h : HankelPositive a) :
    HankelPositive (diff (diff a)) := by
  intro ι _ d c n
  let d' : ι ⊕ ι → ℕ := Sum.elim d (fun i => d i + 1)
  let c' : ι ⊕ ι → ℝ := Sum.elim c (fun i => -c i)
  have hh := h _ d' c' n
  simp only [Fintype.sum_sum_type, d', c', Sum.elim_inl, Sum.elim_inr] at hh
  refine hh.trans_eq ?_
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [diff]
  rw [show n+d i+(d j+1) = n+d i+d j+1 by omega,
      show n+(d i+1)+d j = n+d i+d j+1 by omega,
      show n+(d i+1)+(d j+1) = n+d i+d j+1+1 by omega]
  ring

theorem HankelPositive.nonneg {a : ℕ → ℝ} (h : HankelPositive a) (n : ℕ) :
    0 ≤ a n := by simpa using h Unit (fun _ => 0) (fun _ => 1) n

/-- A bounded discretely convex sequence is decreasing. -/
private theorem diff_nonneg_of_convex {a : ℕ → ℝ} (h : ∀ n, 0 ≤ diff (diff a) n)
    {C : ℝ} (hb : ∀ n, a n ≤ C) (n : ℕ) : 0 ≤ diff a n := by
  by_contra! hn
  have hs (k : ℕ) : diff a (n+k) ≤ diff a n := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hk := h (n+k)
      change 0 ≤ diff a (n+k) - diff a (n+k+1) at hk
      exact (sub_nonneg.mp hk).trans ih
  have hg (k : ℕ) : a n + (k:ℝ) * (-diff a n) ≤ a (n+k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hk := hs k
      change a (n+k) - a (n+k+1) ≤ diff a n at hk
      push_cast
      rw [← Nat.add_assoc]
      linarith
  obtain ⟨k, hk⟩ := exists_nat_gt ((C - a n) / (-diff a n))
  have hlt := (div_lt_iff₀ (neg_pos.mpr hn)).mp hk
  linarith [hg k, hb (n+k)]

private theorem diff_bounded {a : ℕ → ℝ} {C : ℝ} (hb : ∀ n, |a n| ≤ C) :
    ∀ n, |diff a n| ≤ 2*C := fun n => by
  calc |diff a n| ≤ |a n| + |a (n+1)| := abs_sub _ _
    _ ≤ _ := by linarith [hb n, hb (n+1)]

/-- Complete monotonicity on the even lattice mesh follows from bounded
shifted reflection forms; this gives every order, including odd differences. -/
theorem completeMonotone_of_hankel (k : ℕ) {a : ℕ → ℝ}
    (ha : HankelPositive a) (hb : ∃ C : ℝ, ∀ n, |a n| ≤ C) (n : ℕ) :
    0 ≤ (diff^[k]) a n := by
  induction k using Nat.strong_induction_on generalizing a with
  | h k ih =>
    rcases hb with ⟨C,hC⟩
    cases k with
    | zero => exact ha.nonneg n
    | succ k =>
      cases k with
      | zero =>
        exact diff_nonneg_of_convex ha.diff_twice.nonneg
          (fun i => (le_abs_self _).trans (hC i)) n
      | succ k =>
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
        exact ih k (by omega) ha.diff_twice ⟨_, diff_bounded (diff_bounded hC)⟩

end Packet

/-- Evaluate a finite transverse test on two mirrored parallel layers. -/
def evenPacket {ι : Type} [Fintype ι] (c : ι → ℝ) (K : ℕ → ι → ι → ℝ) (n : ℕ) : ℝ :=
  ∑ i, ∑ j, c i * c j * K (2*n) i j

/-- Real reflected packets sampled on even layers. The hypothesis on K
identifies both insertions with their actual two-site limits and gives the
normal-translation identity. Positivity or a spectral measure for K is
never assumed. -/
theorem IsFreePairLimit.completeMonotone_evenPacket {β G} (hG : IsFreePairLimit β G)
    (t : Site → ℤ) (r : Site → Site) (M : ∀ L, BoxSiteMirror L)
    (ht : ∀ L (x : BoxSite L), (M L).tip x = t x)
    (hr : ∀ L (x : BoxSite L), ((M L).refl x).val = r x)
    {ι : Type} [Fintype ι] (X : ℕ → ι → Site) (hX : ∀ p i, 0 ≤ t (X p i))
    (K : ℕ → ι → ι → ℝ) (hK : ∀ p q i j, G (X p i) (r (X q j)) = K (p+q) i j)
    (c : ι → ℝ) (k n : ℕ) : 0 ≤ (Packet.diff^[k]) (evenPacket c K) n := by
  classical
  apply Packet.completeMonotone_of_hankel
  · intro J _ d γ s
    let T (j : J × ι) := X (s + 2*d j.1) j.2
    let b (j : J × ι) := γ j.1 * c j.2
    have hp := hG.reflected_positive t r M ht hr T (fun _ => hX _ _) b
    simp only [Fintype.sum_prod_type, T, b, hK] at hp
    refine hp.trans_eq ?_
    simp only [evenPacket, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    rw [show s+2*d i+(s+2*d j) = 2*(s+d i+d j) by omega]
    ring
  · refine ⟨∑ i, ∑ j, |c i| * |c j|, ?_⟩
    intro s
    unfold evenPacket
    apply (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    intro i _
    apply (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    intro j _
    have hB := hG.abs_le_one (X (2*s) i) (r (X 0 j))
    rw [hK, add_zero] at hB
    rw [abs_mul, abs_mul]
    exact mul_le_of_le_one_right (by positivity) hB



/-- A packet at normal distance 2n along a coordinate line, in a
translation-invariant thermodynamic limit of the two-insertion law. -/
theorem axis_evenPacket_completeMonotone {β : ℝ} {g : Site → ℝ}
    (hg : IsFreePairLimit β (fun x y => g (x - y)))
    {ι : Type} [Fintype ι] (c : ι → ℝ)
    (x y : ι → ℤ) (k n : ℕ) :
    0 ≤ (Packet.diff^[k]) (evenPacket c (fun m i j =>
      g ![(m : ℤ), x i - x j, y i - y j])) n := by
  let X (p : ℕ) (i : ι) : Site := ![(p:ℤ), x i, y i]
  apply hg.completeMonotone_evenPacket (fun w => w 0)
    (signedPerm (Equiv.refl _) (fun l => decide (l = 0))) axisSiteMirror
    (fun _ _ => rfl) (fun _ _ => rfl) X
  · intro p i
    change 0 ≤ (p:ℤ)
    omega
  · intro p q i j
    apply congrArg g
    funext l
    fin_cases l
    · change (p:ℤ) - -(q:ℤ) = ((p+q:ℕ):ℤ)
      omega
    · rfl
    · rfl

/-- The face-diagonal packet lies on the integer layers obtained by
translating the wall along (1,-1,0), so no transverse coset approximation
is needed at the even sampled times in this statement. -/
theorem diagonal_evenPacket_completeMonotone {β : ℝ} {g : Site → ℝ}
    (hg : IsFreePairLimit β (fun x y => g (x - y)))
    {ι : Type} [Fintype ι] (c : ι → ℝ) (x y : ι → ℤ) (k n : ℕ) :
    0 ≤ (Packet.diff^[k]) (evenPacket c (fun m i j =>
      g ![x i - x j + (m:ℤ), x i - x j - (m:ℤ), y i - y j])) n := by
  let X (p : ℕ) (i : ι) : Site := ![x i + (p:ℤ), x i - (p:ℤ), y i]
  apply hg.completeMonotone_evenPacket (fun w => w 0 - w 1)
    (signedPerm (Equiv.swap 0 1) (fun _ => false)) diagonalSiteMirror
    (fun _ _ => rfl) (fun _ _ => rfl) X
  · intro p i
    change 0 ≤ (x i + (p:ℤ)) - (x i - (p:ℤ))
    omega
  · intro p q i j
    apply congrArg g
    funext l
    fin_cases l
    · change (x i + (p:ℤ)) - (x j - (q:ℤ)) = x i - x j + ((p+q:ℕ):ℤ)
      omega
    · change (x i - (p:ℤ)) - (x j + (q:ℤ)) = x i - x j - ((p+q:ℕ):ℤ)
      omega
    · rfl



end IsingScaling
end
end

/-! Source 2 · MathlibProbe.PacketHausdorff. -/
section
/-! The Hausdorff moment construction for even-time reflection-positive packets.
Bernstein weights realize positive measures on the uniform grid. Removing one
size-biased success identifies every limiting power moment with the prescribed
sequence. -/
noncomputable section
open Finset Filter Set MeasureTheory
open scoped Topology ENNReal
namespace IsingScaling.Packet

private def shift (a : ℕ → ℝ) (j : ℕ) := a (j+1)

private lemma diff_shift (a : ℕ → ℝ) (k j : ℕ) :
    (diff^[k]) (shift a) j = (diff^[k]) a (j+1) := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply', diff, ih]

private def weight (a : ℕ → ℝ) (n j : ℕ) : ℝ :=
  (n.choose j : ℝ) * (diff^[n-j]) a j

private lemma weight_split (a : ℕ → ℝ) (n j : ℕ) (hj : j ≤ n) :
    weight a (n+1) (j+1) =
      weight (diff a) n (j+1) + weight (shift a) n j := by
  by_cases he : j = n
  · subst j
    simp [weight, shift]
  · have h : (n-(j+1)).succ = n-j := by omega
    simp only [weight, Nat.add_sub_add_right, diff_shift, ← Function.iterate_succ_apply,
      h, Nat.choose_succ_succ, Nat.cast_add]
    ring

private lemma sum_weight (a : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ range (n+1), weight a n j = a 0 := by
  induction n generalizing a with
  | zero => simp [weight]
  | succ n ih =>
    rw [sum_range_succ']
    have hs : ∑ j ∈ range (n+1), weight a (n+1) (j+1) =
        (∑ j ∈ range (n+1), weight (diff a) n (j+1)) + shift a 0 := by
      rw [← ih (shift a), ← sum_add_distrib]
      exact sum_congr rfl fun j hj => weight_split a n j (by simpa using hj)
    rw [hs, show weight a (n+1) 0 = weight (diff a) n 0 by
      simp [weight, Function.iterate_succ_apply]]
    have hz : weight (diff a) n (n+1) = 0 := by
      simp [weight]
    have htotal := sum_range_succ' (fun j => weight (diff a) n j) (n+1)
    rw [sum_range_succ, hz, add_zero, ih] at htotal
    unfold diff shift at *
    linarith

private lemma weight_bias (a : ℕ → ℝ) (n j : ℕ) :
    weight a (n+1) (j+1) * (j+1:ℕ) = (n+1:ℕ) * weight (shift a) n j := by
  simp only [weight, Nat.add_sub_add_right, diff_shift]
  have h : ((n+1:ℕ):ℝ) * (n.choose j : ℝ) =
      ((n+1).choose (j+1):ℝ) * ((j+1:ℕ):ℝ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n j
  linear_combination -((diff^[n-j]) a (j+1)) * h

private def gridMoment (a : ℕ → ℝ) (n k : ℕ) : ℝ :=
  ∑ j ∈ range (n+1), weight a n j * ((j:ℝ)/n)^k

private lemma gridMoment_succ (a : ℕ → ℝ) (n k : ℕ) :
    gridMoment a (n+1) (k+1) =
      ∑ j ∈ range (n+1), weight (shift a) n j * (((j+1:ℕ):ℝ)/(n+1:ℕ))^k := by
  unfold gridMoment
  rw [sum_range_succ']
  simp only [Nat.cast_zero, zero_div, zero_pow (Nat.succ_ne_zero k), mul_zero, add_zero]
  apply sum_congr rfl
  intro j _
  rw [pow_succ, ← mul_assoc, mul_right_comm, ← mul_div_assoc, weight_bias]
  have hn : ((n+1:ℕ):ℝ) ≠ 0 := by positivity
  rw [mul_div_cancel_left₀ _ hn, mul_comm]

private lemma grid_step_bounds {j n k : ℕ} (hn : 0 < n) (hj : j ≤ n) :
    ((j:ℝ)/n)^k ≤ (((j+1:ℕ):ℝ)/(n+1:ℕ))^k ∧
    (((j+1:ℕ):ℝ)/(n+1:ℕ))^k ≤ ((j:ℝ)/n)^k + (1 / ((n:ℝ)+1)) * k := by
  let x : ℝ := (j:ℝ)/n
  let y : ℝ := ((j+1:ℕ):ℝ)/(n+1:ℕ)
  have hr : 0 < (n:ℝ) := by exact_mod_cast hn
  have hrj : (j:ℝ) ≤ n := by exact_mod_cast hj
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hy : y ≤ 1 := by dsimp [y]; push_cast; rw [div_le_one (by positivity)]; linarith
  have hxy : x ≤ y := by
    dsimp [x,y]; push_cast; rw [div_le_div_iff₀ hr (by positivity)]; nlinarith
  have hd : y - x ≤ 1 / ((n:ℝ)+1) := by
    dsimp [x,y]; push_cast
    apply (le_div_iff₀ (by positivity : (0:ℝ) < n+1)).2
    field_simp
    nlinarith
  have hp := abs_pow_sub_pow_le y x k
  rw [abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hx hxy _)),
    abs_of_nonneg (sub_nonneg.mpr hxy), abs_of_nonneg (hx.trans hxy), abs_of_nonneg hx,
    max_eq_left hxy] at hp
  have hpow : y^(k-1) ≤ 1 := pow_le_one₀ (hx.trans hxy) hy
  refine ⟨pow_le_pow_left₀ hx hxy _, ?_⟩
  change y^k ≤ x^k + _
  nlinarith [mul_le_mul_of_nonneg_left hpow
    (mul_nonneg (sub_nonneg.mpr hxy) (Nat.cast_nonneg k)),
    mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg k)]

private lemma gridMoment_tendsto (a : ℕ → ℝ) (ha : ∀ k j, 0 ≤ (diff^[k]) a j)
    (k : ℕ) : Tendsto (fun n => gridMoment a n k) atTop (𝓝 (a k)) := by
  induction k generalizing a with
  | zero =>
    simpa only [gridMoment, pow_zero, mul_one, sum_weight] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => a 0) atTop (𝓝 (a 0)))
  | succ k ih =>
    have hs : ∀ d j, 0 ≤ (diff^[d]) (shift a) j := fun d j => by
      rw [diff_shift]; exact ha _ _
    have hw (n j) : 0 ≤ weight (shift a) n j :=
      mul_nonneg (Nat.cast_nonneg _) (hs _ _)
    have ht := ih (shift a) hs
    have hzero : Tendsto (fun n : ℕ => (1/((n:ℝ)+1))*k*shift a 0) atTop (𝓝 0) := by
      simpa only [zero_mul] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (k:ℝ) |>.mul_const (shift a 0)
    apply (tendsto_add_atTop_iff_nat 1).mp
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' ht
      (show Tendsto (fun n => gridMoment (shift a) n k + (1/((n:ℝ)+1))*k*shift a 0)
        atTop (𝓝 (shift a k)) from by simpa using ht.add hzero)
    · filter_upwards [eventually_ge_atTop 1] with n hn
      rw [gridMoment_succ]
      exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
        (grid_step_bounds (k:=k) hn (by simpa using hj)).1 (hw _ _)
    · filter_upwards [eventually_ge_atTop 1] with n hn
      rw [gridMoment_succ]
      calc
        _ ≤ ∑ j ∈ range (n+1), weight (shift a) n j *
           (((j:ℝ)/n)^k + (1/((n:ℝ)+1)) * k) := by
             exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
               (grid_step_bounds hn (by simpa using hj)).2 (hw _ _)
        _ = _ := by
          simp_rw [mul_add, sum_add_distrib, ← sum_mul, sum_weight, gridMoment]
          ring

abbrev UnitInterval := Set.Icc (0:ℝ) 1

private def gridPoint (n j : ℕ) : UnitInterval :=
  ⟨min ((j:ℝ)/n) 1, le_min (by positivity) zero_le_one, min_le_right ..⟩

private def empirical (a : ℕ → ℝ) (n : ℕ) : FiniteMeasure UnitInterval :=
  ⟨∑ j ∈ range (n+1), (weight a n j).toNNReal • Measure.dirac (gridPoint n j),
   by infer_instance⟩

private def powerTest (k : ℕ) : C(UnitInterval, ℝ) :=
  ⟨fun x => (x:ℝ)^k, by fun_prop⟩

def powerMoment (μ : FiniteMeasure UnitInterval) (k : ℕ) : ℝ :=
  ∫ x, powerTest k x ∂(μ : Measure UnitInterval)

private lemma empirical_moment (a : ℕ → ℝ) (ha : ∀ k j, 0 ≤ (diff^[k]) a j)
    (n k : ℕ) : powerMoment (empirical a n) k = gridMoment a n k := by
  unfold powerMoment
  change (∫ x, powerTest k x ∂∑ j ∈ range (n+1), (weight a n j).toNNReal •
    Measure.dirac (gridPoint n j)) = _
  rw [integral_finset_sum_measure]
  · apply sum_congr rfl
    intro j hj
    have hw : 0 ≤ weight a n j := mul_nonneg (Nat.cast_nonneg _) (ha _ _)
    have hgrid : (j:ℝ)/n ≤ 1 := by
      by_cases hn : n=0
      · simp [hn]
      · rw [div_le_one (by exact_mod_cast Nat.pos_of_ne_zero hn)]
        exact_mod_cast (show j ≤ n by simpa using hj)
    simp [powerTest, gridPoint, hw, min_eq_left hgrid, NNReal.smul_def]
  · intro j _
    exact (powerTest k).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

theorem hausdorff_moments (a : ℕ → ℝ) (ha : ∀ k j, 0 ≤ (diff^[k]) a j) :
    ∃ μ : FiniteMeasure UnitInterval, ∀ k, (∫ t, (t:ℝ)^k ∂(μ : Measure UnitInterval)) = a k := by
  have hc : Continuous powerMoment := continuous_pi fun k =>
    FiniteMeasure.continuous_integral_continuousMap (powerTest k)
  have hm (μ : FiniteMeasure UnitInterval) : powerMoment μ 0 = (μ.mass:ℝ) := by
    unfold powerMoment
    simp only [powerTest, ContinuousMap.coe_mk, pow_zero, integral_const, smul_eq_mul, mul_one]
    rfl
  have hf (n : ℕ) : (empirical a n).mass ≤ (a 0).toNNReal := by
    change ((empirical a n).mass:ℝ) ≤ ((a 0).toNNReal:ℝ)
    rw [← hm, empirical_moment _ ha, Real.coe_toNNReal _ (show 0 ≤ a 0 from ha 0 0)]
    simp [gridMoment, sum_weight]
  have hclosed := ((isCompact_setOf_finiteMeasure_le_of_compactSpace
    UnitInterval (a 0).toNNReal).image hc).isClosed
  have hlim : Tendsto (fun n => powerMoment (empirical a n)) atTop (𝓝 a) :=
    tendsto_pi_nhds.mpr fun k => by
      simpa only [empirical_moment _ ha] using gridMoment_tendsto a ha k
  obtain ⟨μ, _, hμ⟩ := hclosed.mem_of_tendsto hlim
    (Eventually.of_forall fun n => ⟨empirical a n, hf n, rfl⟩)
  exact ⟨μ, congrFun hμ⟩



/-- Actual stationary free-cube two-site limits have positive finite time
spectra on the even axial mesh. -/
theorem axis_evenPacket_spectrum {β : ℝ} {g : Site → ℝ}
    (hg : IsFreePairLimit β (fun x y => g (x-y))) {ι : Type} [Fintype ι]
    (c : ι → ℝ) (x y : ι → ℤ) :
    ∃ μ : FiniteMeasure UnitInterval, ∀ n, (∫ t, (t:ℝ)^n ∂(μ : Measure UnitInterval)) =
      evenPacket c (fun m i j => g ![(m:ℤ), x i-x j, y i-y j]) n :=
  hausdorff_moments _ (axis_evenPacket_completeMonotone hg c x y)

/-- The same positive spectral representation holds along a face diagonal,
with spatial displacement (2n,-2n,0). -/
theorem diagonal_evenPacket_spectrum {β : ℝ} {g : Site → ℝ}
    (hg : IsFreePairLimit β (fun x y => g (x-y))) {ι : Type} [Fintype ι]
    (c : ι → ℝ) (x y : ι → ℤ) :
    ∃ μ : FiniteMeasure UnitInterval, ∀ n, (∫ t, (t:ℝ)^n ∂(μ : Measure UnitInterval)) =
      evenPacket c (fun m i j => g ![x i-x j+(m:ℤ), x i-x j-(m:ℤ), y i-y j]) n :=
  hausdorff_moments _ (diagonal_evenPacket_completeMonotone hg c x y)



end IsingScaling.Packet
end
end

/-! Source 3 · MathlibProbe.PositiveTimeLaplace. -/
section
/-! Positive-time limits of transfer spectra. The compact coordinate is
the one-unit eigenvalue u=exp(-E). Only the tilted masses need be bounded. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology NNReal ENNReal

namespace IsingRotation.Laplace

abbrev Eigenvalue := Icc (0:ℝ≥0) 1
abbrev Time := Ioi (0:ℝ)

private def power (t : ℝ) (x : Eigenvalue) : ℝ≥0∞ := ((x.val ^ t : ℝ≥0) : ℝ≥0∞)

private theorem power_measurable (t : ℝ) (ht : 0 ≤ t) : Measurable (power t) :=
  ENNReal.continuous_coe.measurable.comp
    ((NNReal.continuous_rpow_const ht).comp continuous_subtype_val).measurable

private theorem power_add (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    power (s+t) = power s * power t := by
  ext x
  simp [power, NNReal.rpow_add_of_nonneg _ hs ht]

private theorem tilted_lintegral_limit (μ : ℕ → Measure Eigenvalue) (H : Time → ℝ≥0)
    (hfin : ∀ n (t : Time), (∫⁻ x, power t x ∂(μ n)) ≠ ⊤)
    (hlim : ∀ t : Time, Tendsto (fun n => ∫⁻ x, power t x ∂(μ n)) atTop (𝓝 (H t : ℝ≥0∞))) :
    ∃ η : Time → FiniteMeasure Eigenvalue, (∀ t, (η t).mass = H t) ∧
      ∀ s t : Time, s.val < t.val →
        (η t : Measure Eigenvalue) = (η s : Measure Eigenvalue).withDensity (power (t.val-s.val)) := by
  let m (n : ℕ) (t : Time) : FiniteMeasure Eigenvalue :=
    ⟨(μ n).withDensity (power t), isFiniteMeasure_withDensity (hfin n t)⟩
  have hm (n : ℕ) (t : Time) :
      ((m n t).mass : ℝ≥0∞) = ∫⁻ x, power t x ∂(μ n) := by
    rw [FiniteMeasure.ennreal_mass]; simp [m, withDensity_apply]
  have hmt (t : Time) : Tendsto (fun n => (m n t).mass) atTop (𝓝 (H t)) := by
    apply ENNReal.tendsto_coe.mp
    simpa only [hm] using hlim t
  choose C hC using fun t => (hmt t).bddAbove_range
  have hK := isCompact_univ_pi (fun t : Time =>
    isCompact_setOf_finiteMeasure_le_of_compactSpace Eigenvalue (C t))
  obtain ⟨η, _, hη⟩ := hK.exists_mapClusterPt_of_frequently
    (f := m) (l := atTop) (Filter.Eventually.frequently (Eventually.of_forall
      (fun n t _ => hC t (mem_range_self n))))
  obtain ⟨U, hU, hηlim⟩ := mapClusterPt_iff_ultrafilter.mp hη
  have hl (t : Time) : Tendsto (fun n => m n t) (U : Filter ℕ) (𝓝 (η t)) :=
    (tendsto_pi_nhds.mp hηlim) t
  refine ⟨η, ?_, ?_⟩
  · intro t
    exact tendsto_nhds_unique (FiniteMeasure.continuous_mass.continuousAt.tendsto.comp (hl t))
      ((hmt t).mono_left hU)
  · intro s t hst
    have hr := (sub_pos.mpr hst).le
    have hrec (n : ℕ) :
        (m n t : Measure Eigenvalue) = (m n s : Measure Eigenvalue).withDensity (power (t.val-s.val)) := by
      change (μ n).withDensity _ = ((μ n).withDensity _).withDensity _
      rw [← withDensity_mul _ (power_measurable _ s.2.le) (power_measurable _ hr),
        ← power_add _ _ s.2.le hr, show s.val + (t.val-s.val) = t.val by ring]
    apply ext_of_forall_lintegral_eq_of_IsFiniteMeasure
    intro f
    let g : C(Eigenvalue, ℝ≥0) :=
      ⟨fun x => x.val^(t.val-s.val) * f x,
        ((NNReal.continuous_rpow_const hr).comp continuous_subtype_val).mul f.continuous⟩
    have hi (ξ : Measure Eigenvalue) :
        ∫⁻ x, (f x : ℝ≥0∞) ∂ξ.withDensity (power (t.val-s.val)) = ∫⁻ x, g x ∂ξ := by
      rw [lintegral_withDensity_eq_lintegral_mul ξ (power_measurable _ hr)
        (g := fun x => (f x : ℝ≥0∞))
        (ENNReal.continuous_coe.comp f.continuous).measurable]
      simp [g, power]
    rw [hi]
    apply tendsto_nhds_unique ((FiniteMeasure.continuous_lintegral_continuousMap f
      ).continuousAt.tendsto.comp (hl t))
    convert ((FiniteMeasure.continuous_lintegral_continuousMap g).continuousAt.tendsto.comp (hl s))
      using 1
    ext n
    exact (congrArg (fun ξ : Measure Eigenvalue => ∫⁻ x, (f x : ℝ≥0∞) ∂ξ) (hrec n)).trans
      (hi (m n s))

private def energy (x : Eigenvalue) : ℝ≥0 := (-Real.log (x.val:ℝ)).toNNReal

private def undo (x : Eigenvalue) : ℝ≥0∞ := ((x.val⁻¹ : ℝ≥0) : ℝ≥0∞)

/-- Limits of positive-time packet moments have one positive energy
measure for every time, even if the untilted masses diverge. -/
theorem exists_laplace_measure_of_transfer_limit
    (μ : ℕ → Measure Eigenvalue) (H : Time → ℝ≥0)
    (hfin : ∀ n (t : Time), (∫⁻ x, ((x.val ^ t.val : ℝ≥0) : ℝ≥0∞) ∂(μ n)) ≠ ⊤)
    (hlim : ∀ t : Time, Tendsto (fun n => ∫⁻ x, ((x.val ^ t.val : ℝ≥0) : ℝ≥0∞) ∂(μ n))
      atTop (𝓝 (H t : ℝ≥0∞))) :
    ∃ ρ : Measure ℝ≥0, ∀ t : Time,
      ∫⁻ E, ENNReal.ofReal (Real.exp (-t.val * (E:ℝ))) ∂ρ = (H t : ℝ≥0∞) := by
  obtain ⟨η, hm, he⟩ := tilted_lintegral_limit μ H hfin hlim
  let one : Time := ⟨1, (zero_lt_one : (0:ℝ) < 1)⟩
  let τ := (η one : Measure Eigenvalue).withDensity undo
  have hemeas : Measurable energy := by unfold energy; fun_prop
  have hundo : Measurable undo := by unfold undo; fun_prop
  refine ⟨τ.map energy, ?_⟩
  intro t
  let s : Time := ⟨min 1 t.val / 2, (show (0:ℝ) < min 1 t.val / 2 from
    half_pos (lt_min zero_lt_one t.2))⟩
  have hs1 : s.val < one.val := by
    dsimp [s,one]; linarith [min_le_left (1:ℝ) t.val]
  have hst : s.val < t.val := by
    dsimp [s]; linarith [min_le_right (1:ℝ) t.val, (show 0 < t.val from t.2)]
  have hfun : Measurable (fun E : ℝ≥0 => ENNReal.ofReal (Real.exp (-t.val * (E:ℝ)))) := by fun_prop
  rw [lintegral_map hfun hemeas]
  unfold τ
  rw [lintegral_withDensity_eq_lintegral_mul _ hundo
    (g := fun x => ENNReal.ofReal (Real.exp (-t.val * (energy x : ℝ)))) (hfun.comp hemeas)]
  rw [he s one hs1, lintegral_withDensity_eq_lintegral_mul (η s : Measure Eigenvalue)
    (power_measurable _ (sub_pos.mpr hs1).le)
    (g := undo * fun x => ENNReal.ofReal (Real.exp (-t.val * (energy x : ℝ))))
    (hundo.mul (hfun.comp hemeas))]
  rw [← hm t, FiniteMeasure.ennreal_mass, he s t hst, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  apply lintegral_congr
  intro x
  change power (1-s.val) x * (undo x * ENNReal.ofReal (Real.exp (-t.val * (energy x : ℝ)))) =
    power (t.val-s.val) x
  by_cases hx : x.val = 0
  · simp [power, undo, hx, NNReal.zero_rpow (sub_pos.mpr hst).ne']
  have hxpos : 0 < (x.val:ℝ) := by exact_mod_cast pos_iff_ne_zero.mpr hx
  have hlog : Real.log (x.val:ℝ) ≤ 0 :=
    Real.log_nonpos hxpos.le (by exact_mod_cast x.2.2)
  have hpow : Real.exp (-t.val * (energy x:ℝ)) = ((x.val ^ t.val : ℝ≥0):ℝ) := by
    rw [energy, Real.coe_toNNReal _ (neg_nonneg.mpr hlog), NNReal.coe_rpow, Real.rpow_def_of_pos hxpos]
    congr 1
    ring
  rw [hpow, ENNReal.ofReal_coe_nnreal]
  unfold undo power
  norm_cast
  rw [← NNReal.rpow_neg_one, ← NNReal.rpow_add hx, ← NNReal.rpow_add hx]
  congr 1
  ring

/-- Real-integral formulation for finite lattice packet spectra. Each finite
measure may have a different, arbitrarily large, zero-time mass. -/
theorem exists_laplace_measure_of_moment_limits
    (μ : ℕ → FiniteMeasure Eigenvalue) (H : Time → ℝ)
    (hl : ∀ t : Time, Tendsto
      (fun n => ∫ x : Eigenvalue, ((x.val ^ t.val : ℝ≥0):ℝ) ∂(μ n : Measure Eigenvalue))
      atTop (𝓝 (H t))) :
    ∃ ρ : Measure ℝ≥0, ∀ t : Time,
      Integrable (fun E : ℝ≥0 => Real.exp (-t.val * E)) ρ ∧
      (∫ E : ℝ≥0, Real.exp (-t.val * E) ∂ρ) = H t := by
  have hc (t : Time) : Continuous (fun x : Eigenvalue => ((x.val ^ t.val : ℝ≥0):ℝ)) :=
    NNReal.continuous_coe.comp ((NNReal.continuous_rpow_const (show 0 ≤ t.val from t.2.le)).comp
      continuous_subtype_val)
  have he (n : ℕ) (t : Time) :
      ENNReal.ofReal (∫ x : Eigenvalue, ((x.val ^ t.val : ℝ≥0):ℝ) ∂(μ n : Measure Eigenvalue)) =
      ∫⁻ x : Eigenvalue, ((x.val ^ t.val : ℝ≥0):ℝ≥0∞) ∂(μ n : Measure Eigenvalue) := by
    rw [ofReal_integral_eq_lintegral_ofReal
      ((hc t).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (ae_of_all _ fun x => (x.val ^ t.val : ℝ≥0).2)]
    simp only [ENNReal.ofReal_coe_nnreal]
  have hnon (t : Time) : 0 ≤ H t := ge_of_tendsto' (hl t) (fun _ =>
    integral_nonneg fun (x : Eigenvalue) => (x.val ^ t.val : ℝ≥0).2)
  let V (t : Time) : ℝ≥0 := ⟨H t, hnon t⟩
  obtain ⟨ρ,hρ⟩ := exists_laplace_measure_of_transfer_limit (fun n => (μ n : Measure Eigenvalue)) V
    (fun n t => by rw [← he n t]; exact ENNReal.ofReal_ne_top)
    (fun t => by
      simp_rw [← he]
      rw [ENNReal.coe_nnreal_eq (V t)]
      exact (ENNReal.continuous_ofReal.tendsto (H t)).comp (hl t))
  refine ⟨ρ, fun t => ?_⟩
  have hn : ∀ᵐ E : ℝ≥0 ∂ρ, 0 ≤ Real.exp (-t.val * E) := ae_of_all _ fun _ => (Real.exp_pos _).le
  have hint : Integrable (fun E : ℝ≥0 => Real.exp (-t.val * E)) ρ :=
    ⟨(by fun_prop : Continuous _).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hn).mpr ((hρ t).trans_lt ENNReal.coe_lt_top)⟩
  refine ⟨hint, ?_⟩
  have heq := (ofReal_integral_eq_lintegral_ofReal hint hn).trans (hρ t)
  calc
    _ = (ENNReal.ofReal (∫ E : ℝ≥0, Real.exp (-t.val*E) ∂ρ)).toReal :=
      (ENNReal.toReal_ofReal (integral_nonneg_of_ae hn)).symm
    _ = (V t : ℝ≥0∞).toReal := congrArg ENNReal.toReal heq
    _ = H t := by rw [ENNReal.coe_toReal]; rfl

/-- Rounded integer times of a transfer matrix give the same positive-time
limit as the exponential interpolation. Continuity is needed only on t>0. -/
theorem exists_laplace_measure_of_rounded_moment_limits
    (μ : ℕ → FiniteMeasure Eigenvalue) (R : ℕ → ℕ) (hR : Tendsto R atTop atTop)
    (H : ℝ → ℝ) (hc : ContinuousOn H (Ioi 0))
    (hl : ∀ t : ℝ, 0 < t → Tendsto
      (fun n => ∫ x : Eigenvalue, ((x.val ^ ((⌊t*R n⌋₊ : ℝ) / R n) : ℝ≥0):ℝ)
        ∂(μ n : Measure Eigenvalue)) atTop (𝓝 (H t))) :
    ∃ ρ : Measure ℝ≥0, ∀ t : Time,
      Integrable (fun E : ℝ≥0 => Real.exp (-t.val * E)) ρ ∧
      (∫ E : ℝ≥0, Real.exp (-t.val * E) ∂ρ) = H t := by
  let grid (n : ℕ) (s : ℝ) := (⌊s * R n⌋₊ : ℝ) / R n
  let F (n : ℕ) (s : ℝ) := ∫ x : Eigenvalue, ((x.val^s:ℝ≥0):ℝ) ∂(μ n : Measure Eigenvalue)
  have hmono (n : ℕ) (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) : F n t ≤ F n s := by
    have hi (r : ℝ) (hr : 0 ≤ r) : Integrable (fun x : Eigenvalue => ((x.val^r:ℝ≥0):ℝ))
        (μ n : Measure Eigenvalue) :=
      (NNReal.continuous_coe.comp ((NNReal.continuous_rpow_const hr).comp continuous_subtype_val)
        ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    apply integral_mono (hi t (hs.trans hst)) (hi s hs)
    intro x
    apply NNReal.coe_le_coe.mpr
    apply ENNReal.coe_le_coe.mp
    rw [ENNReal.coe_rpow_of_nonneg _ hs, ENNReal.coe_rpow_of_nonneg _ (hs.trans hst)]
    exact ENNReal.rpow_le_rpow_of_exponent_ge (by exact_mod_cast x.2.2) hst
  have hg (s : ℝ) (hs : 0 ≤ s) : Tendsto (fun n => grid n s) atTop (𝓝 s) :=
    (tendsto_nat_floor_mul_div_atTop hs).comp (tendsto_natCast_atTop_atTop.comp hR)
  have hb (n : ℕ) (s : ℝ) (hs : 0 ≤ s) : grid n s ≤ s := by
    by_cases hr : R n = 0
    · simpa [grid,hr] using hs
    exact (div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hr : (0:ℝ)<R n)).mpr
      (Nat.floor_le (mul_nonneg hs (Nat.cast_nonneg _)))
  apply exists_laplace_measure_of_moment_limits μ (fun t => H t)
  intro t
  apply tendsto_order.mpr
  constructor
  · intro l hlt
    have hnear : ∀ᶠ s in 𝓝 t.val, l < H s :=
      (hc.continuousAt (isOpen_Ioi.mem_nhds t.2)).tendsto.eventually_const_lt hlt
    have hright : ∀ᶠ s in 𝓝[>] t.val, t.val < s ∧ l < H s :=
      (show ∀ᶠ s in 𝓝[>] t.val, t.val < s from self_mem_nhdsWithin).and
        (hnear.filter_mono nhdsWithin_le_nhds)
    obtain ⟨s,hts,hls⟩ := hright.exists
    filter_upwards [(hl s ((show 0<t.val from t.2).trans hts)).eventually_const_lt hls,
      (hg s ((show 0<t.val from t.2).trans hts).le).eventually_const_lt hts] with n h1 h2
    exact h1.trans_le (hmono n t (grid n s) t.2.le h2.le)
  · intro b hlt
    filter_upwards [(hl t t.2).eventually_lt_const hlt] with n hn
    exact (hmono n (grid n t) t (by dsimp [grid]; positivity) (hb n t t.2.le)).trans_lt hn

/-- The positive-time cone is closed under pointwise limits even for
non-finite energy measures. This permits a second limit, from finite
transverse point packets to smooth packets. -/
theorem exists_laplace_measure_of_laplace_limits (σ : ℕ → Measure ℝ≥0)
    (H : Time → ℝ)
    (hint : ∀ (n : ℕ) (t : Time), Integrable (fun E : ℝ≥0 => Real.exp (-t.val * E)) (σ n))
    (hl : ∀ t : Time, Tendsto (fun n => ∫ E : ℝ≥0, Real.exp (-t.val * E) ∂σ n)
      atTop (𝓝 (H t))) :
    ∃ ρ : Measure ℝ≥0, ∀ t : Time,
      Integrable (fun E : ℝ≥0 => Real.exp (-t.val * E)) ρ ∧
      (∫ E : ℝ≥0, Real.exp (-t.val * E) ∂ρ) = H t := by
  let u (E : ℝ≥0) : Eigenvalue :=
    ⟨⟨Real.exp (-(E:ℝ)),(Real.exp_pos _).le⟩, bot_le, by
      change Real.exp (-(E:ℝ)) ≤ 1
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr E.2)⟩
  have hu : Measurable u := by
    apply Measurable.subtype_mk
    apply Measurable.subtype_mk
    fun_prop
  have he (n : ℕ) (t : Time) :
      (∫⁻ x : Eigenvalue, ((x.val^t.val:ℝ≥0):ℝ≥0∞) ∂(σ n).map u) =
      ENNReal.ofReal (∫ E : ℝ≥0, Real.exp (-t.val*E) ∂σ n) := by
    rw [lintegral_map (show Measurable (fun x : Eigenvalue => ((x.val^t.val:ℝ≥0):ℝ≥0∞))
      from power_measurable _ t.2.le) hu, ofReal_integral_eq_lintegral_ofReal (hint n t)
      (ae_of_all _ fun _ => (Real.exp_pos _).le)]
    apply lintegral_congr
    intro E
    rw [ENNReal.coe_nnreal_eq, NNReal.coe_rpow]
    change ENNReal.ofReal (Real.exp (-(E:ℝ)) ^ t.val) = _
    rw [← Real.exp_mul, neg_mul, neg_mul, mul_comm]
  have hnon (t : Time) : 0 ≤ H t := ge_of_tendsto' (hl t) (fun _ =>
    integral_nonneg fun _ => (Real.exp_pos _).le)
  let V (t : Time) : ℝ≥0 := ⟨H t, hnon t⟩
  obtain ⟨ρ,hρ⟩ := exists_laplace_measure_of_transfer_limit (fun n => (σ n).map u) V
    (fun n t => by rw [he]; exact ENNReal.ofReal_ne_top)
    (fun t => by
      simp_rw [he, ENNReal.coe_nnreal_eq (V t)]
      exact (ENNReal.continuous_ofReal.tendsto (H t)).comp (hl t))
  refine ⟨ρ, fun t => ?_⟩
  have hn : ∀ᵐ E : ℝ≥0 ∂ρ, 0 ≤ Real.exp (-t.val * E) := ae_of_all _ fun _ => (Real.exp_pos _).le
  have hi : Integrable (fun E : ℝ≥0 => Real.exp (-t.val * E)) ρ :=
    ⟨(by fun_prop : Continuous _).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hn).mpr ((hρ t).trans_lt ENNReal.coe_lt_top)⟩
  refine ⟨hi, ?_⟩
  calc
    _ = (ENNReal.ofReal (∫ E : ℝ≥0, Real.exp (-t.val*E) ∂ρ)).toReal :=
      (ENNReal.toReal_ofReal (integral_nonneg_of_ae hn)).symm
    _ = (V t : ℝ≥0∞).toReal := congrArg ENNReal.toReal
      ((ofReal_integral_eq_lintegral_ofReal hi hn).trans (hρ t))
    _ = H t := by rw [ENNReal.coe_toReal]; rfl

end IsingRotation.Laplace
end
end

/-! Source 4 · MathlibProbe.StieltjesAngular. -/
section
/-! Compactified Stieltjes profiles for the packet limit in AS-8.
The coordinate u=1/(1+s) puts the additive constant at u=0. -/

noncomputable section
open Filter Set MeasureTheory Topology
open scoped NNReal

namespace IsingRotation.Stieltjes

abbrev Parameter := Icc (0:ℝ) 1
abbrev Frequency := Ioi (0:ℝ)

private theorem denom_pos (z : Frequency) (u : Parameter) :
    0 < 1 - (u:ℝ) + u * (z:ℝ) := by
  rcases eq_or_lt_of_le u.2.1 with hu | hu
  · simp [← hu]
  · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr u.2.2) (mul_pos hu z.2)

def kernel (z : Frequency) : C(Parameter, ℝ) where
  toFun u := (1 - (u:ℝ) + u * (z:ℝ))⁻¹
  continuous_toFun := by
    apply Continuous.inv₀
    · fun_prop
    · exact fun u => (denom_pos z u).ne'

def profile (μ : FiniteMeasure Parameter) (z : Frequency) : ℝ :=
  ∫ u, kernel z u ∂(μ : Measure Parameter)

/-- The compactification absorbs the weight (1+s)⁻¹ into the finite measure. -/
theorem kernel_at_finite (z : Frequency) (s : ℝ) (hs : 0 ≤ s) :
    ∃ u : Parameter, (u:ℝ) = (1+s)⁻¹ ∧ kernel z u = (1+s)/(z+s) := by
  have h : 0 < 1+s := by linarith
  have hz : 0 < (z:ℝ)+s := add_pos_of_pos_of_nonneg z.2 hs
  refine ⟨⟨(1+s)⁻¹, inv_nonneg.mpr h.le, inv_le_one_of_one_le₀ (by linarith)⟩, rfl, ?_⟩
  change (1 - (1+s)⁻¹ + (1+s)⁻¹ * (z:ℝ))⁻¹ = _
  calc _ = (((z:ℝ)+s)/(1+s))⁻¹ := by
            congr 1
            field_simp [h.ne']
            ring
       _ = _ := inv_div ..

@[simp] theorem kernel_at_infinity (z : Frequency) :
    kernel z ⟨0, by norm_num⟩ = 1 := by simp [kernel]

@[simp] theorem profile_one (μ : FiniteMeasure Parameter) :
    profile μ ⟨1, by norm_num⟩ = (μ.mass : ℝ) := by
  have hone (u : Parameter) : kernel ⟨1, by norm_num⟩ u = 1 := by
    simp [kernel]
  unfold profile
  simp only [hone, integral_const, smul_eq_mul, mul_one]
  rfl

theorem continuous_profile : Continuous profile := by
  apply continuous_pi
  exact fun z => FiniteMeasure.continuous_integral_continuousMap (kernel z)

/-- Packet shapes may have arbitrary frequencies and measures. A common bound
at z=1 puts the profiles in one compact subset of the full pointwise space. -/
theorem exists_profile_of_tendsto (μ : ℕ → FiniteMeasure Parameter)
    (C : ℝ≥0) (hC : ∀ n, profile (μ n) ⟨1, by norm_num⟩ ≤ (C:ℝ))
    (f : Frequency → ℝ)
    (hf : ∀ z, Tendsto (fun n => profile (μ n) z) atTop (𝓝 (f z))) :
    ∃ ν : FiniteMeasure Parameter, ν.mass ≤ C ∧ profile ν = f := by
  have closed := ((isCompact_setOf_finiteMeasure_le_of_compactSpace
    Parameter C).image continuous_profile).isClosed
  apply closed.mem_of_tendsto (tendsto_pi_nhds.mpr hf)
  filter_upwards with n
  exact ⟨μ n, by simpa using hC n, rfl⟩

/-- Complex denominator on the compact energy coordinate. -/
def denominator (z : ℂ) (u : Parameter) : ℂ := 1 - (u:ℝ) + (u:ℝ) * z

private theorem denominator_ne {z : ℂ} (hz : z ∈ Complex.slitPlane) (u : Parameter) :
    denominator z u ≠ 0 := by
  intro h
  rcases eq_or_lt_of_le u.2.1 with hu | hu
  · simp [denominator, ← hu] at h
  · rcases Complex.mem_slitPlane_iff.mp hz with hre | him
    · have heq := congrArg Complex.re h
      simp [denominator] at heq
      have hpos := mul_pos hu hre
      linarith [u.2.2]
    · have heq := congrArg Complex.im h
      simp [denominator, hu.ne', him] at heq

def extension (μ : FiniteMeasure Parameter) (z : ℂ) : ℂ :=
  ∫ u, (denominator z u)⁻¹ ∂(μ : Measure Parameter)

theorem extension_posReal (μ : FiniteMeasure Parameter) (z : Frequency) :
    extension μ (z:ℝ) = (profile μ z : ℂ) := by
  unfold extension profile
  rw [← integral_complex_ofReal]
  congr 1
  funext u
  simp [denominator, kernel]

/-- The extension is holomorphic on the whole slit plane, including at
positive real frequencies. A compact product with the entire parameter
interval supplies a uniform local derivative bound for differentiation
under the integral. -/
theorem differentiableOn_extension (μ : FiniteMeasure Parameter) :
    DifferentiableOn ℂ (extension μ) Complex.slitPlane := by
  intro z hz
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (Complex.isOpen_slitPlane.mem_nhds hz)
  let S := Metric.closedBall z r
  let derivK (w : ℂ) (u : Parameter) : ℂ := -((u:ℝ):ℂ) / (denominator w u)^2
  have hcont {w : ℂ} (hw : w ∈ Complex.slitPlane) :
      Continuous (fun u : Parameter => (denominator w u)⁻¹) := by
    apply Continuous.inv₀ (by unfold denominator; fun_prop)
    exact denominator_ne hw
  have hdcont : ContinuousOn (fun p : ℂ × Parameter => derivK p.1 p.2)
      (S ×ˢ univ) := by
    apply ContinuousOn.div
    · fun_prop
    · unfold denominator
      fun_prop
    · intro p hp
      exact pow_ne_zero _ (denominator_ne (hsub hp.1) p.2)
  obtain ⟨M, hM⟩ := ((isCompact_closedBall z r).prod
    (isCompact_univ : IsCompact (univ : Set Parameter))).exists_bound_of_continuousOn hdcont
  have hder {w : ℂ} (hw : w ∈ Complex.slitPlane) (u : Parameter) :
      HasDerivAt (fun t => (denominator t u)⁻¹) (derivK w u) w := by
    have hd : HasDerivAt (fun t => denominator t u) ((u:ℝ):ℂ) w := by
      unfold denominator
      exact (hasDerivAt_const_mul ((u:ℝ):ℂ)).const_add _
    exact hd.inv (denominator_ne hw u)
  have hmeas : Continuous (derivK z) := by
    apply Continuous.div
    · fun_prop
    · unfold denominator
      fun_prop
    · exact fun u => pow_ne_zero _ (denominator_ne hz u)
  apply DifferentiableAt.differentiableWithinAt
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := (μ:Measure Parameter))
    (F := fun w u => (denominator w u)⁻¹) (F' := derivK)
    (bound := fun _ => M) (Metric.closedBall_mem_nhds z hr)
    (by filter_upwards [Complex.isOpen_slitPlane.mem_nhds hz] with w hw
        exact (hcont hw).aestronglyMeasurable)
    ((hcont hz).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    hmeas.aestronglyMeasurable
    (ae_of_all _ (fun u w hw => hM (w,u) ⟨hw, mem_univ _⟩))
    (integrable_const M)
    (ae_of_all _ (fun u w hw => hder (hsub hw) u))).2.differentiableAt

/-- Off the real axis the normalized Stieltjes kernel has a uniform
resolvent bound, even when its compact parameter approaches either endpoint. -/
theorem norm_kernel_le (z : ℂ) (hz : z.im ≠ 0) (u : Parameter) :
    ‖(denominator z u)⁻¹‖ ≤ 1 + ‖1-z‖/|z.im| := by
  have hd := denominator_ne (Complex.mem_slitPlane_iff.mpr (Or.inr hz)) u
  have hn : 0 < ‖denominator z u‖ := norm_pos_iff.mpr hd
  have hi : 0 < |z.im| := abs_pos.mpr hz
  have him : (u:ℝ) * |z.im| ≤ ‖denominator z u‖ := by
    simpa [denominator, abs_mul, abs_of_nonneg u.2.1] using
      (Complex.abs_im_le_norm (denominator z u))
  have hsum : 1 ≤ ‖denominator z u‖ + (u:ℝ) * ‖1-z‖ := by
    calc (1:ℝ) = ‖denominator z u + ((u:ℝ):ℂ)*(1-z)‖ := by
                  simp only [denominator]; ring_nf; simp
         _ ≤ _ := by
           simpa [norm_mul, abs_of_nonneg u.2.1, Real.norm_eq_abs] using
             norm_add_le (denominator z u) (((u:ℝ):ℂ)*(1-z))
  rw [norm_inv, inv_eq_one_div, div_le_iff₀ hn]
  have hule := (le_div_iff₀ hi).mpr him
  calc (1:ℝ) ≤ _ := hsum
       _ ≤ ‖denominator z u‖ + (‖denominator z u‖/|z.im|) * ‖1-z‖ :=
         by gcongr
       _ = _ := by ring

theorem norm_extension_le (μ : FiniteMeasure Parameter) (z : ℂ) (hz : z.im ≠ 0) :
    ‖extension μ z‖ ≤ (μ.mass:ℝ) * (1 + ‖1-z‖/|z.im|) := by
  rw [mul_comm]
  exact norm_integral_le_of_norm_le_const (ae_of_all _ (norm_kernel_le z hz))

/-- Positive-time packet spectrum after the normal Fourier transform,
including a fixed spatial contact contribution. The only mass assumption
is finiteness of the weighted spectrum at unit squared frequency. -/
def energyWeight (E : ℝ≥0) : ℝ≥0 := 2 * E / (1+E^2)

def energyCoord (E : ℝ≥0) : Parameter :=
  ⟨(1 + (E:ℝ)^2)⁻¹, by positivity, inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg (E:ℝ)])⟩

theorem profile_from_packet (ρ : Measure ℝ≥0) (contact : ℝ≥0)
    (hρ : (∫⁻ E, (energyWeight E : ENNReal) ∂ρ) < ⊤) :
    ∃ ν : FiniteMeasure Parameter, ∀ z : Frequency,
      profile ν z = (contact:ℝ) + ∫ E : ℝ≥0, 2*(E:ℝ)/((z:ℝ)+(E:ℝ)^2) ∂ρ := by
  let τ : Measure ℝ≥0 := ρ.withDensity (fun E => (energyWeight E : ENNReal))
  have : IsFiniteMeasure τ := ⟨by simpa [τ, withDensity_apply _ MeasurableSet.univ] using hρ⟩
  have hcoord : Continuous energyCoord := by
    apply Continuous.subtype_mk
    apply Continuous.inv₀ (by fun_prop)
    intro x
    positivity
  let atom : Measure Parameter := (contact : ENNReal) •
    Measure.dirac (⟨0, by norm_num⟩ : Parameter)
  have : IsFiniteMeasure atom := by dsimp [atom]; infer_instance
  refine ⟨⟨atom + τ.map energyCoord, inferInstance⟩, ?_⟩
  intro z
  have hint (ν : Measure Parameter) [IsFiniteMeasure ν] : Integrable (kernel z) ν :=
    (kernel z).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change ∫ u, kernel z u ∂(atom + τ.map energyCoord) = _
  rw [integral_add_measure (hint _) (hint _), integral_map hcoord.aemeasurable
    (kernel z).continuous.aestronglyMeasurable]
  have hatom : (∫ u, kernel z u ∂atom) = (contact:ℝ) := by
    simp [atom, kernel, NNReal.smul_def]
  rw [hatom]
  congr 1
  have hw : Measurable energyWeight := by unfold energyWeight; fun_prop
  unfold τ
  rw [integral_withDensity_eq_integral_smul hw]
  apply integral_congr_ae
  filter_upwards with E
  obtain ⟨u, he, hkernel⟩ := kernel_at_finite z ((E:ℝ)^2) (sq_nonneg _)
  have heu : energyCoord E = u := Subtype.ext he.symm
  rw [heu, hkernel]
  change (energyWeight E : ℝ) * _ = _
  simp only [energyWeight, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_add,
    NNReal.coe_one, NNReal.coe_pow, NNReal.coe_ofNat]
  have h : (1:ℝ)+(E:ℝ)^2 ≠ 0 := by positivity
  field_simp [h]

/-- The AS-8 packet-localization implication. Pointwise convergence at unit
squared frequency itself bounds all masses needed for compactness. The
limit has one representing positive measure for all positive frequencies. -/
theorem packet_limit_has_stieltjes_extension (ρ : ℕ → Measure ℝ≥0)
    (contact : ℕ → ℝ≥0)
    (hρ : ∀ n, (∫⁻ E, (energyWeight E : ENNReal) ∂(ρ n)) < ⊤)
    (f : Frequency → ℝ)
    (hf : ∀ z : Frequency, Tendsto
      (fun n => (contact n : ℝ) +
        ∫ E : ℝ≥0, 2*(E:ℝ)/((z:ℝ)+(E:ℝ)^2) ∂(ρ n)) atTop (𝓝 (f z))) :
    ∃ ν : FiniteMeasure Parameter, profile ν = f ∧
      DifferentiableOn ℂ (extension ν) Complex.slitPlane ∧
      (∀ z : Frequency, extension ν (z:ℝ) = (f z:ℂ)) ∧
      ∀ z : ℂ, z.im ≠ 0 →
        ‖extension ν z‖ ≤ f ⟨1, by norm_num⟩ * (1+‖1-z‖/|z.im|) := by
  choose μ hμ using fun n => profile_from_packet (ρ n) (contact n) (hρ n)
  have ht (z : Frequency) : Tendsto (fun n => profile (μ n) z) atTop (𝓝 (f z)) := by
    simpa only [hμ] using hf z
  obtain ⟨C, hC⟩ := (ht ⟨1, by norm_num⟩).bddAbove_range
  obtain ⟨ν, _, hν⟩ := exists_profile_of_tendsto μ C.toNNReal
    (fun n => (hC (Set.mem_range_self n)).trans (Real.le_coe_toNNReal _)) f ht
  refine ⟨ν, hν, differentiableOn_extension ν, ?_, ?_⟩
  · intro z
    rw [extension_posReal, hν]
  · intro z hz
    rw [← hν, profile_one]
    exact norm_extension_le ν z hz

/-- Holomorphy under the AS-6 integral from local domination of the values.
Derivative measurability follows from slopes on the punctured neighbourhood,
and their local integrable bound follows from Cauchy's first estimate. -/
theorem differentiableOn_integral_of_local_domination
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {S : Set ℂ} (hS : IsOpen S) (F : ℂ → α → ℂ)
    (hm : ∀ z ∈ S, AEStronglyMeasurable (F z) μ)
    (hd : ∀ᵐ u ∂μ, DifferentiableOn ℂ (fun z => F z u) S)
    (hb : ∀ z ∈ S, ∃ r > 0, ∃ G : α → ℝ, Integrable G μ ∧
      ∀ᵐ u ∂μ, ∀ w ∈ Metric.closedBall z r, ‖F w u‖ ≤ G u) :
    DifferentiableOn ℂ (fun z => ∫ u, F z u ∂μ) S := by
  classical
  intro z hz
  obtain ⟨r₀, hr₀, hS₀⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hS.mem_nhds hz)
  obtain ⟨r, hr, G, hG, hbound⟩ := hb z hz
  let δ := min r₀ r / 2
  have hδ : 0 < δ := half_pos (lt_min hr₀ hr)
  have hball {w : ℂ} (hw : w ∈ Metric.closedBall z δ) :
      Metric.closedBall w δ ⊆ Metric.closedBall z (min r₀ r) := by
    apply Metric.closedBall_subset_closedBall'
    have hh : dist w z ≤ δ := hw
    dsimp [δ] at *
    linarith
  have hsub₀ := Metric.closedBall_subset_closedBall (x := z) (min_le_left r₀ r)
  have hsub := Metric.closedBall_subset_closedBall (x := z) (min_le_right r₀ r)
  let dF (w : ℂ) (u : α) := deriv (fun t => F t u) w
  have hdm : AEStronglyMeasurable (dF z) μ := by
    let slopes (t : ℂ) (u : α) := if t ∈ S then slope (fun x => F x u) z t else 0
    apply aestronglyMeasurable_of_tendsto_ae (𝓝[≠] z) (f := slopes)
    · intro t
      by_cases ht : t ∈ S
      · simpa [slopes, ht, slope_def_field, div_eq_mul_inv] using
          (((hm t ht).sub (hm z hz)).mul_const ((t-z)⁻¹))
      · simpa [slopes, ht] using (aestronglyMeasurable_const (b := (0:ℂ)) (μ := μ))
    · filter_upwards [hd] with u hu
      apply ((hu.differentiableAt (hS.mem_nhds hz)).hasDerivAt.tendsto_slope).congr'
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hS.mem_nhds hz)] with t ht
      simp [slopes, ht]
  have hint : Integrable (F z) μ := hG.mono' (hm z hz) (by
    filter_upwards [hbound] with u hu
    exact hu z (Metric.mem_closedBall_self hr.le))
  apply DifferentiableAt.differentiableWithinAt
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := dF)
      (bound := fun u => G u / δ) (Metric.closedBall_mem_nhds z hδ)
      (by filter_upwards [hS.mem_nhds hz] with w hw; exact hm w hw)
      hint hdm _ (hG.div_const δ) _).2.differentiableAt
  · filter_upwards [hd,hbound] with u hu hGu
    intro w hw
    have hin := hball hw
    apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδ
      (hu.diffContOnCl_ball ((hin.trans hsub₀).trans hS₀))
    intro t ht
    exact hGu t (hsub (hin (Metric.sphere_subset_closedBall ht)))
  · filter_upwards [hd] with u hu
    intro w hw
    have hwS := hS₀ (hsub₀ (hball hw (Metric.mem_closedBall_self hδ.le)))
    exact (hu.differentiableAt (hS.mem_nhds hwS)).hasDerivAt

/-- Uniform bound for all positive mixture measures of a given mass on
each compact subset of the slit plane. -/
theorem extension_bdd_compact {K : Set ℂ} (hK : IsCompact K)
    (hs : K ⊆ Complex.slitPlane) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ μ : FiniteMeasure Parameter, ∀ z ∈ K,
      ‖extension μ z‖ ≤ C * (μ.mass:ℝ) := by
  have hcont : ContinuousOn (fun p : ℂ × Parameter => (denominator p.1 p.2)⁻¹)
      (K ×ˢ univ) := by
    apply ContinuousOn.inv₀
    · unfold denominator
      fun_prop
    · exact fun p hp => denominator_ne (hs hp.1) p.2
  obtain ⟨C, hC⟩ := (hK.prod (isCompact_univ : IsCompact (univ : Set Parameter))
      ).exists_bound_of_continuousOn hcont
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro μ z hz
  exact norm_integral_le_of_norm_le_const (ae_of_all _ fun u =>
    (hC (z,u) ⟨hz, mem_univ _⟩).trans (le_max_left C 0))

private theorem extension_congr {μ ν : FiniteMeasure Parameter} (h : profile μ = profile ν) :
    EqOn (extension μ) (extension ν) Complex.slitPlane := by
  apply ((differentiableOn_extension μ).analyticOnNhd Complex.isOpen_slitPlane
    ).eqOn_of_preconnected_of_frequently_eq
      ((differentiableOn_extension ν).analyticOnNhd Complex.isOpen_slitPlane)
      (Complex.starConvex_one_slitPlane.isPathConnected Complex.one_mem_slitPlane).isConnected.isPreconnected
      Complex.one_mem_slitPlane
  have ht : Tendsto Complex.ofReal (𝓝[≠] (1:ℝ)) (𝓝[≠] (1:ℂ)) := by
    simpa only [Complex.ofReal_one] using
      (Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin
       (fun x hx => by simpa using hx) :
         Tendsto Complex.ofReal (𝓝[≠] (1:ℝ)) (𝓝[≠] ((1:ℝ):ℂ)))
  apply ht.frequently
  apply Filter.Eventually.frequently
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (zero_lt_one : (0:ℝ)<1))]
     with x hx
  change extension μ ((⟨x,hx⟩ : Frequency):ℝ) = extension ν ((⟨x,hx⟩ : Frequency):ℝ)
  rw [extension_posReal, extension_posReal, h]

private theorem continuous_extension_measure {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    Continuous (fun μ : FiniteMeasure Parameter => extension μ z) := by
  let K : C(Parameter, ℂ) := ⟨fun u => (denominator z u)⁻¹,
    Continuous.inv₀ (by unfold denominator; fun_prop) (denominator_ne hz)⟩
  let a : C(Parameter, ℝ) := ⟨_, Complex.continuous_re.comp K.continuous⟩
  let b : C(Parameter, ℝ) := ⟨_, Complex.continuous_im.comp K.continuous⟩
  have ha := Complex.continuous_ofReal.comp (FiniteMeasure.continuous_integral_continuousMap a)
  have hb := Complex.continuous_ofReal.comp (FiniteMeasure.continuous_integral_continuousMap b)
  apply (ha.add (hb.mul_const Complex.I)).congr
  intro μ
  have hint : Integrable (K : Parameter → ℂ) (μ:Measure Parameter) :=
    K.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (((∫ u, (K u).re ∂(μ:Measure Parameter)) : ℝ):ℂ) +
       (((∫ u, (K u).im ∂(μ:Measure Parameter)) : ℝ):ℂ) * Complex.I = _
  rw [show (∫ u, (K u).re ∂(μ:Measure Parameter)) = (∫ u, K u ∂(μ:Measure Parameter)).re from
        integral_re hint,
      show (∫ u, (K u).im ∂(μ:Measure Parameter)) = (∫ u, K u ∂(μ:Measure Parameter)).im from
        integral_im hint, Complex.re_add_im]
  rfl

/-- Arbitrary choices of representing measures for a continuous family of
real profiles yield the same continuous complex values on the slit. No
measurable choice of measures is required. -/
theorem continuous_extension_family {X : Type*} [TopologicalSpace X]
    (ν : X → FiniteMeasure Parameter) (M : ℝ≥0) (hM : ∀ w, (ν w).mass ≤ M)
    (hreal : ∀ x, Continuous fun w => profile (ν w) x)
    {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    Continuous fun w => extension (ν w) z := by
  apply continuous_iff_isClosed.mpr
  intro A hA
  let K := {μ : FiniteMeasure Parameter | μ.mass ≤ M} ∩
           (fun μ => extension μ z) ⁻¹' A
  have hK : IsCompact K :=
    (isCompact_setOf_finiteMeasure_le_of_compactSpace Parameter M).inter_right
      (hA.preimage (continuous_extension_measure hz))
  have hc : Continuous (fun w => profile (ν w)) := continuous_pi hreal
  have heq : (fun w => extension (ν w) z) ⁻¹' A =
      (fun w => profile (ν w)) ⁻¹' (profile '' K) := by
    ext w
    constructor
    · intro hw
      exact ⟨ν w, ⟨hM w,hw⟩,rfl⟩
    · rintro ⟨μ, hμ, he⟩
      change extension (ν w) z ∈ A
      rw [← extension_congr he hz]
      exact hμ.2
  rw [heq]
  exact (hK.image continuous_profile).isClosed.preimage hc

private lemma shifted_exp_norm (b w : ℝ) (hb : 0 < b) (l : ℂ) :
    ‖Complex.exp (-(b:ℂ)*((w:ℂ)-l)^2)‖ ≤
      Real.exp (b*‖l‖^2) * Real.exp (-(b/2)*w^2) := by
  rw [Complex.norm_exp, ← Real.exp_add, Real.exp_le_exp, Complex.sq_norm,
    Complex.normSq_apply]
  simp only [pow_two, Complex.mul_re, Complex.mul_im, Complex.sub_re,
    Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_sub, neg_zero, zero_mul, sub_zero]
  nlinarith [mul_nonneg hb.le (sq_nonneg (w-2*l.re))]

/-- AS-6 in a local complex chart, before the strip coordinate is
specified. Its hypotheses concern the real packet index and the two
complex scalar coordinates. No domination or integrability of a
derivative of the Gaussian or the Stieltjes transform is assumed. -/
theorem gaussian_stieltjes_chart_holomorphic (b : ℝ) (hb : 0 < b)
    {S : Set ℂ} (hs : IsOpen S) (l k : ℂ → ℂ)
    (hl : DifferentiableOn ℂ l S) (hk : DifferentiableOn ℂ k S)
    (hks : MapsTo k S Complex.slitPlane) (ν : ℝ → FiniteMeasure Parameter)
    (M : ℝ) (hM : ∀ w, ((ν w).mass:ℝ) ≤ M)
    (hmeas : ∀ z ∈ S, AEStronglyMeasurable
      (fun w => extension (ν w) (k z)) volume) :
    DifferentiableOn ℂ
      (fun z => ∫ w : ℝ, Complex.exp (-(b:ℂ)*((w:ℂ)-l z)^2) *
                           extension (ν w) (k z)) S := by
  let F (z : ℂ) (w : ℝ) := Complex.exp (-(b:ℂ)*((w:ℂ)-l z)^2) * extension (ν w) (k z)
  apply differentiableOn_integral_of_local_domination volume hs F
  · intro z hz
    apply AEStronglyMeasurable.mul _ (hmeas z hz)
    apply Continuous.aestronglyMeasurable
    fun_prop
  · apply ae_of_all
    intro w
    apply DifferentiableOn.mul _ ((differentiableOn_extension _).comp hk hks)
    fun_prop
  · intro z hz
    obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hs.mem_nhds hz)
    have hK := isCompact_closedBall z r
    obtain ⟨C, hC, hbound⟩ := extension_bdd_compact
      (hK.image_of_continuousOn (hk.continuousOn.mono hball))
      (show k '' Metric.closedBall z r ⊆ Complex.slitPlane from
        fun x ⟨y,hy,he⟩ => he ▸ hks (hball hy))
    obtain ⟨L, hL⟩ := hK.exists_bound_of_continuousOn (hl.continuousOn.mono hball)
    refine ⟨r, hr, fun w => (Real.exp (b*L^2)*(C*M))*Real.exp (-(b/2)*w^2),
      (integrable_exp_neg_mul_sq (half_pos hb)).const_mul _, ?_⟩
    apply ae_of_all
    intro w y hy
    have ha := hL y hy
    have hbnd := (hbound (ν w) _ (mem_image_of_mem _ hy)).trans
      (mul_le_mul_of_nonneg_left (hM w) hC)
    have hexp : Real.exp (b*‖l y‖^2) ≤ Real.exp (b*L^2) := by
      gcongr
    dsimp only [F]
    rw [norm_mul]
    calc _ ≤ (Real.exp (b*L^2)*Real.exp (-(b/2)*w^2))*(C*M) :=
            mul_le_mul ((shifted_exp_norm b w hb (l y)).trans
              (mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le))
              hbnd (norm_nonneg _) (by positivity)
         _ = _ := by ring

end IsingRotation.Stieltjes
end
end

/-! Source 5 · MathlibProbe.AngularEntire. -/
section
/-! The angular mode exclusion in §12.3 (AS-6), in complex-exponential coordinates. -/
open Complex Filter Function
open scoped Topology Real

namespace IsingRotation

/-- The exponential growth allowance on the upper half-plane is smaller than the
first frequency of a function of period π/2. Multiplication by the cusp parameter
gives decay at infinity. Holomorphicity upgrades it to decay by a full power of
the parameter, leaving the original function bounded. -/
private theorem angular_upper_bound (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (hp : Periodic f ((Real.pi / 2 : ℝ) : ℂ)) (C : ℝ) (hC : 0 ≤ C)
    (hg : ∀ z, ‖f z‖ ≤ C * Real.exp (2 * |z.im|)) :
    ∃ B : ℝ, ∀ z : ℂ, 0 ≤ z.im → ‖f z‖ ≤ B := by
  let h : ℝ := Real.pi / 2
  have hh : 0 < h := by dsimp [h]; positivity
  let q := Periodic.qParam h
  have hq : Periodic q (h : ℂ) := by
    intro z
    dsimp [q, Periodic.qParam]
    rw [mul_add, add_div, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hh.ne')]
    exact Complex.exp_periodic _
  have hnorm (z : ℂ) : ‖q z‖ = Real.exp (-4 * z.im) := by
    rw [show ‖q z‖ = _ from Periodic.norm_qParam h z]
    congr 1
    dsimp [h]
    field_simp [Real.pi_ne_zero]
    ring
  let L := comap Complex.im atTop
  have him : Tendsto Complex.im L atTop := tendsto_comap
  have hzero : ZeroAtFilter L (q * f) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (.of_forall fun z => norm_nonneg _) (g := fun z : ℂ => C * Real.exp (-2 * z.im))
    · filter_upwards [him.eventually (eventually_ge_atTop 0)] with z hz
      change ‖q z * f z‖ ≤ _
      rw [norm_mul, hnorm]
      calc
        _ ≤ Real.exp (-4 * z.im) * (C * Real.exp (2 * |z.im|)) :=
          mul_le_mul_of_nonneg_left (hg z) (Real.exp_pos _).le
        _ = _ := by rw [abs_of_nonneg hz, mul_left_comm, ← Real.exp_add]; ring_nf
    · have hs := (Real.tendsto_exp_atBot.comp (him.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0))).const_mul C
      simpa [Function.comp_def] using hs
  have hdecay := Periodic.exp_decay_of_zero_at_inf hh (hq.mul hp)
      (.of_forall fun z => ((Periodic.differentiable_qParam (h := h)).mul hf) z) hzero
  obtain ⟨b,hb⟩ := hdecay.bound
  obtain ⟨t, ht⟩ := eventually_atTop.mp (eventually_comap.mp hb)
  refine ⟨max b (C * Real.exp (2 * t)), fun z hz => ?_⟩
  by_cases ht' : t ≤ z.im
  · have hz' := ht _ ht' z rfl
    change ‖q z * f z‖ ≤ b * ‖Real.exp (-2 * Real.pi * z.im / h)‖ at hz'
    rw [← Periodic.norm_qParam, Real.norm_of_nonneg (norm_nonneg _)] at hz'
    change ‖q z * f z‖ ≤ b * ‖q z‖ at hz'
    rw [norm_mul, mul_comm b] at hz'
    exact (le_of_mul_le_mul_left hz' (norm_pos_iff.mpr (Periodic.qParam_ne_zero (h := h) z))).trans (le_max_left _ _)
  · refine (hg z).trans ((mul_le_mul_of_nonneg_left ?_ hC).trans (le_max_right _ _))
    rw [abs_of_nonneg hz, Real.exp_le_exp]
    linarith

/-- A quarter-turn-periodic entire angular function growing at most as
`C exp(2 |Im z|)` is constant. Both sides of the real axis are included. -/
theorem angularEntire_constant (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (hp : Periodic f ((Real.pi / 2 : ℝ) : ℂ)) (C : ℝ) (hC : 0 ≤ C)
    (hg : ∀ z, ‖f z‖ ≤ C * Real.exp (2 * |z.im|)) (z w : ℂ) : f z = f w := by
  obtain ⟨b,hb⟩ := angular_upper_bound f hf hp C hC hg
  have hpneg : Periodic (fun x : ℂ => f (-x)) ((Real.pi / 2 : ℝ) : ℂ) := by
    intro x
    simpa [neg_add, sub_eq_add_neg, add_comm] using hp.sub_eq (-x)
  obtain ⟨d,hd⟩ := angular_upper_bound (fun x => f (-x))
    (hf.comp differentiable_id.neg) hpneg C hC (fun x => by simpa using hg (-x))
  apply hf.apply_eq_apply_of_bounded _ z w
  refine isBounded_iff_forall_norm_le.mpr ⟨max b d, ?_⟩
  rintro _ ⟨x,rfl⟩
  rcases le_total 0 x.im with hx | hx
  · exact (hb x hx).trans (le_max_left _ _)
  · have hx' : 0 ≤ (-x).im := by simpa
    simpa using (hd (-x) hx').trans (le_max_right b d)

end IsingRotation
end

/-! Source 6 · MathlibProbe.AngularStrip. -/
section
/-! Gluing the axis and diagonal continuations of AS-6. The two chart
families are interlaced: consecutive left endpoints are π/4 apart, and
each chart has width π/2. -/

open Set Complex Function Filter
open scoped Topology Real

namespace IsingRotation

/-- Vertical strip of an axis (even index) or a diagonal (odd index). -/
def angularStrip (n : ℤ) : Set ℂ :=
  {z | (n : ℝ) * (π / 4) < z.re ∧ z.re < ((n : ℝ) + 2) * (π / 4)}

private lemma strip_open (n : ℤ) : IsOpen (angularStrip n) :=
  (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)

private lemma strip_convex (n : ℤ) : Convex ℝ (angularStrip n) :=
  (convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _)

lemma angularStrip_cover (z : ℂ) : ∃ n : ℤ, z ∈ angularStrip n := by
  let w := Real.pi / 4
  have hw : 0 < w := by dsimp [w]; positivity
  let a := z.re / w
  refine ⟨⌊a + 1/2⌋ - 1, ?_⟩
  change _ * w < z.re ∧ z.re < (_ + 2) * w
  push_cast
  rw [← lt_div_iff₀ hw, ← div_lt_iff₀ hw]
  change _ < a ∧ a < _
  constructor <;> linarith [Int.floor_le (a+1/2), Int.lt_floor_add_one (a+1/2)]

private lemma frequently_agree_real {f g : ℂ → ℂ} {x : ℝ}
    (h : ∀ᶠ t : ℝ in 𝓝 x, f (t : ℂ) = g t) :
    ∃ᶠ z in 𝓝[≠] (x : ℂ), f z = g z := by
  have hc : Tendsto Complex.ofReal (𝓝[≠] x) (𝓝[≠] (x : ℂ)) :=
    continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin fun _ _ => by simp_all
  exact hc.frequently ((h.filter_mono nhdsWithin_le_nhds).frequently)

private lemma strip_compatible (H : ℤ → ℂ → ℂ) (h : ℝ → ℂ)
    (hd : ∀ i, DifferentiableOn ℂ (H i) (angularStrip i))
    (hr : ∀ i (x : ℝ), (x : ℂ) ∈ angularStrip i → H i x = h x)
    {i j : ℤ} {z : ℂ} (hi : z ∈ angularStrip i) (hj : z ∈ angularStrip j) :
    H i z = H j z := by
  let S := angularStrip i ∩ angularStrip j
  have hS : IsOpen S := (strip_open i).inter (strip_open j)
  have hpc : IsPreconnected S := ((strip_convex i).inter (strip_convex j)).isPreconnected
  have hx : (z.re : ℂ) ∈ S := ⟨hi, hj⟩
  have hf : AnalyticOnNhd ℂ (H i) S := ((hd i).mono inter_subset_left).analyticOnNhd hS
  have hg : AnalyticOnNhd ℂ (H j) S := ((hd j).mono inter_subset_right).analyticOnNhd hS
  apply hf.eqOn_of_preconnected_of_frequently_eq hg hpc hx _ (show z ∈ S from ⟨hi,hj⟩)
  apply frequently_agree_real
  have hnear := continuous_ofReal.continuousAt (hS.mem_nhds hx)
  filter_upwards [hnear] with x hxs
  exact (hr i x hxs.1).trans (hr j x hxs.2).symm

/-- Full gluing in AS-6, with the global period deduced from the real trace. -/
theorem glue_angularStrips (H : ℤ → ℂ → ℂ) (h : ℝ → ℂ)
    (hd : ∀ i, DifferentiableOn ℂ (H i) (angularStrip i))
    (hr : ∀ i (x : ℝ), (x : ℂ) ∈ angularStrip i → H i x = h x)
    (hp : Periodic h (π / 2)) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ Periodic F ((π / 2 : ℝ) : ℂ) ∧
      (∀ i, EqOn F (H i) (angularStrip i)) ∧ (∀ x : ℝ, F x = h x) := by
  classical
  choose index hindex using angularStrip_cover
  let F (z : ℂ) := H (index z) z
  have heq (i) : EqOn F (H i) (angularStrip i) := fun z hz =>
    strip_compatible H h hd hr (hindex z) hz
  have dF : Differentiable ℂ F := by
    intro z
    let i := index z
    have hn := (strip_open i).mem_nhds (hindex z)
    exact ((hd i).differentiableAt hn).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem hn (heq i))
  have rF (x : ℝ) : F x = h x := hr _ x (hindex _)
  refine ⟨F, dF, ?_, heq, rF⟩
  have ds : Differentiable ℂ (fun z : ℂ => F (z + ((π / 2 : ℝ) : ℂ))) :=
    dF.comp (differentiable_id.add_const _)
  have e : (fun z : ℂ => F (z + ((π / 2 : ℝ) : ℂ))) = F := by
    apply (ds.differentiableOn.analyticOnNhd isOpen_univ).eq_of_frequently_eq
      (dF.differentiableOn.analyticOnNhd isOpen_univ)
      (z₀ := ((0 : ℝ) : ℂ))
    apply frequently_agree_real
    apply Eventually.of_forall
    intro x
    simp only [← ofReal_add, rF, hp x]
  exact fun x => congrFun e x

/-- A bound from a suitably chosen normal at each point suffices. -/
theorem angularStrip_constant (H : ℤ → ℂ → ℂ) (h : ℝ → ℂ)
    (hd : ∀ i, DifferentiableOn ℂ (H i) (angularStrip i))
    (hr : ∀ i (x : ℝ), (x : ℂ) ∈ angularStrip i → H i x = h x)
    (hp : Periodic h (π / 2)) (C : ℝ) (hC : 0 ≤ C)
    (hg : ∀ z : ℂ, ∃ i, z ∈ angularStrip i ∧ ‖H i z‖ ≤ C * Real.exp (2 * |z.im|))
    (x y : ℝ) : h x = h y := by
  obtain ⟨F,dF,pF,eF,rF⟩ := glue_angularStrips H h hd hr hp
  have bF (z : ℂ) : ‖F z‖ ≤ C * Real.exp (2 * |z.im|) := by
    obtain ⟨i,hi,hb⟩ := hg z
    simpa only [eF i hi] using hb
  rw [← rF x, ← rF y]
  exact angularEntire_constant F dF pF C hC bF _ _

end IsingRotation
end

/-! Source 7 · MathlibProbe.AngularKernel. -/
section
/-! Uniform angular estimate for the normalized Stieltjes kernel in AS-6. -/

open Complex
open scoped Real

namespace IsingRotation

private lemma polar_lower {v X c : ℝ} (hv : |v| ≤ 1) (hX : |X| ≤ 3/4)
    (hc : 1 ≤ c) : (1/8 : ℝ)^2 ≤ (v*c + X)^2 + (1-X^2)*(1-v^2) := by
  have hv2 : v^2 ≤ 1 := by nlinarith [sq_abs v, mul_self_le_mul_self (abs_nonneg v) hv]
  have hX2 : X^2 ≤ (3/4 : ℝ)^2 := by nlinarith [sq_abs X, mul_self_le_mul_self (abs_nonneg X) hX]
  by_cases small : |v| ≤ 7/8
  · have hs : v^2 ≤ (7/8 : ℝ)^2 := by nlinarith [sq_abs v, mul_self_le_mul_self (abs_nonneg v) small]
    nlinarith [mul_le_mul (show (7:ℝ)/16 ≤ 1-X^2 by linarith) (show (15:ℝ)/64 ≤ 1-v^2 by linarith) (by norm_num) (by linarith : 0 ≤ 1-X^2), sq_nonneg (v*c+X)]
  · have hbig : (1/8 : ℝ) ≤ |v*c + X| := by
      have hc' : |v| ≤ |v*c| := by rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ c)]; nlinarith [mul_nonneg (abs_nonneg v) (sub_nonneg.mpr hc)]
      have htri := abs_add_le (v*c+X) (-X)
      rw [add_neg_cancel_right, abs_neg] at htri
      linarith
    nlinarith [sq_abs (v*c+X), mul_self_le_mul_self (by norm_num : 0 ≤ (1:ℝ)/8) hbig,
      mul_nonneg (by linarith : 0 ≤ 1-X^2) (by linarith : 0 ≤ 1-v^2)]

private lemma cos_parts (z : ℂ) :
    (Complex.cos z).re = Real.cos z.re * Real.cosh z.im ∧
    (Complex.cos z).im = -(Real.sin z.re * Real.sinh z.im) := by
  rw [Complex.cos_eq]
  simp [Complex.mul_re, Complex.mul_im, Complex.cos_ofReal_re, Complex.sin_ofReal_re, ← Complex.ofReal_sinh]

/-- A good normal controls the denominator of the compactified kernel
even at large imaginary angular times. -/
theorem angularDenominator_lower (z : ℂ) (v : ℝ) (hv : |v| ≤ 1)
    (hx : |Real.cos z.re| ≤ 3/4) : (1/8 : ℝ) ≤ ‖1 + (v:ℂ)*Complex.cos z‖ := by
  let X := Real.cos z.re
  let S := Real.sin z.re
  let c := Real.cosh z.im
  let s := Real.sinh z.im
  have hs : S^2 = 1-X^2 := Real.sin_sq _
  have hc : s^2 = c^2-1 := by linarith [Real.cosh_sq_sub_sinh_sq z.im]
  have hid : ‖1+(v:ℂ)*Complex.cos z‖^2 = (v*c+X)^2+(1-X^2)*(1-v^2) := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [Complex.mul_re, Complex.mul_im, (cos_parts z).1, (cos_parts z).2]
    change (1+v*(X*c))*(1+v*(X*c))+_ = _
    ring_nf
    dsimp [X,S,c,s] at hs hc ⊢
    rw [hs,hc]
    ring
  have hb := polar_lower hv hx (Real.one_le_cosh z.im)
  nlinarith [norm_nonneg (1+(v:ℂ)*Complex.cos z)]

private theorem cos_norm_upper (z : ℂ) : ‖Complex.cos z‖ ≤ Real.exp |z.im| := by
  have h1 : ‖Complex.cos z‖^2 = (Real.cosh z.im)^2 - (Real.sin z.re)^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply,(cos_parts z).1,(cos_parts z).2]
    have hs := Real.sin_sq_add_cos_sq z.re
    have hc := Real.cosh_sq_sub_sinh_sq z.im
    linear_combination (Real.cosh z.im)^2*hs - (Real.sin z.re)^2*hc
  have h2 : ‖Complex.cos z‖ ≤ Real.cosh z.im := by nlinarith [Real.cosh_pos z.im, sq_nonneg (Real.sin z.re)]
  refine h2.trans ?_
  rw [Real.cosh_eq]
  linarith [Real.exp_le_exp.mpr (le_abs_self z.im), Real.exp_le_exp.mpr (neg_le_abs z.im)]

/-- Integral kernels at cotangent squared admit this nonsingular chart formula
in any direction with sine nonzero. -/
theorem angularKernel_identity (z : ℂ) (u : ℝ) (hs : Complex.sin z ≠ 0)
    (hd : 1 + (2*(u:ℂ)-1)*Complex.cos (2*z) ≠ 0) :
    (1-(u:ℂ)+(u:ℂ)*(Complex.cos z / Complex.sin z)^2)⁻¹ =
    (1-Complex.cos (2*z))/(1 + (2*(u:ℂ)-1)*Complex.cos (2*z)) := by
  have h1 := Complex.cos_two_mul_eq_one_sub z
  have h2 := Complex.cos_two_mul z
  have hb : 2 * (Complex.sin z)^2 * (1-(u:ℂ)+(u:ℂ)*(Complex.cos z / Complex.sin z)^2) =
      1 + (2*(u:ℂ)-1)*Complex.cos (2*z) := by
    calc
      _ = (1-(u:ℂ))*(2*Complex.sin z^2) + (u:ℂ)*(2*Complex.cos z^2) := by field_simp [hs]
      _ = _ := by linear_combination (1-(u:ℂ))*h1 - (u:ℂ)*h2
  have harg : 1-(u:ℂ)+(u:ℂ)*(Complex.cos z / Complex.sin z)^2 ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hb
    exact hd hb.symm
  rw [inv_eq_one_div, div_eq_div_iff harg hd, one_mul, ← hb, h1]
  ring

/-- Uniform exponential bound for the normalized Stieltjes
kernel in the nonsingular angular chart. -/
theorem angularKernel_bound (z : ℂ) (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hx : |Real.cos (2*z.re)| ≤ 3/4) :
    ‖(1-Complex.cos (2*z))/(1 + (2*(u:ℂ)-1)*Complex.cos (2*z))‖ ≤
    16 * Real.exp (2*|z.im|) := by
  have hv : |2*u-1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hd := angularDenominator_lower (2*z) (2*u-1) hv (by simpa using hx)
  push_cast at hd
  rw [norm_div, div_le_iff₀ (by linarith : 0 < ‖1+(2*(u:ℂ)-1)*Complex.cos (2*z)‖)]
  have hh : ‖Complex.cos (2*z)‖ ≤ Real.exp (2*|z.im|) := by simpa [abs_mul] using cos_norm_upper (2*z)
  have hpos := Real.exp_pos (2*|z.im|)
  have hone : 1 ≤ Real.exp (2*|z.im|) := Real.one_le_exp (by positivity)
  have hnum := norm_sub_le (1:ℂ) (Complex.cos (2*z))
  rw [norm_one] at hnum
  nlinarith [mul_le_mul_of_nonneg_left hd hpos.le]

/-- The nearest strip centre supplies a good normal, also when the real
part lies on one of the other strip boundaries. -/
theorem angularStrip_good_normal (z : ℂ) : ∃ i : ℤ, z ∈ angularStrip i ∧
    |Real.cos (2*(z.re - (i:ℝ)*(π/4)))| ≤ 3/4 := by
  let w := Real.pi / 4
  have hw : 0 < w := by dsimp [w]; positivity
  let a := z.re / w
  let n : ℤ := ⌊a + 1/2⌋ - 1
  have lo : (n:ℝ) + 1/2 ≤ a := by
    dsimp [n]; push_cast; linarith [Int.floor_le (a+1/2)]
  have hi : a ≤ (n:ℝ) + 3/2 := by
    dsimp [n]; push_cast; linarith [Int.lt_floor_add_one (a+1/2)]
  have hlo := (le_div_iff₀ hw).mp lo
  have hhi := (div_le_iff₀ hw).mp hi
  refine ⟨n, ?_, ?_⟩
  · change (n:ℝ)*w < z.re ∧ z.re < ((n:ℝ)+2)*w
    constructor <;> linarith
  · let θ := 2*(z.re - (n:ℝ)*w)
    have tl : π/4 ≤ θ := by dsimp [θ]; dsimp [w] at *; linarith
    have tu : θ ≤ π - π/4 := by dsimp [θ]; dsimp [w] at *; linarith
    have cp : Real.cos (π/4) ≤ 3/4 := by
      rw [Real.cos_pi_div_four]
      nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
    have c1 := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos] : 0 ≤ π/4)
        (by linarith [Real.pi_pos] : θ ≤ π) tl
    have c2 := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos] : 0 ≤ θ)
        (by linarith [Real.pi_pos] : π-π/4 ≤ π) tu
    rw [Real.cos_pi_sub] at c2
    change |Real.cos θ| ≤ 3/4
    exact abs_le.mpr ⟨by linarith, by linarith⟩

end IsingRotation
end

/-! Source 8 · MathlibProbe.AngularGaussian. -/
section
/-! The positive Stieltjes measure and the shifted log-radius Gaussian in AS-6. -/

noncomputable section
open MeasureTheory Set Complex
open scoped Real

namespace IsingRotation

theorem angular_sin_re_pos (t : ℂ) (hl : 0 < t.re) (hr : t.re < π/2) :
    0 < (Complex.sin t).re := by
  have hp := Real.sin_pos_of_pos_of_lt_pi hl (by linarith [Real.pi_pos] : t.re < π)
  rw [Complex.sin_eq]
  simpa [Complex.mul_re, Complex.mul_im, ← Complex.ofReal_sinh, Complex.sin_ofReal_re] using
    mul_pos hp (Real.cosh_pos t.im)

theorem angular_cotSq_slit (t : ℂ) (hl : 0 < t.re) (hr : t.re < π/2) :
    (Complex.cos t / Complex.sin t)^2 ∈ Complex.slitPlane := by
  have hs := angular_sin_re_pos t hl hr
  have sn : Complex.sin t ≠ 0 := fun h => by simp [h] at hs
  have cospos := Real.cos_pos_of_mem_Ioo (show t.re ∈ Ioo (-(π/2)) (π/2) from
    ⟨by linarith [Real.pi_pos], hr⟩)
  have sinpos := Real.sin_pos_of_pos_of_lt_pi hl (by linarith [Real.pi_pos] : t.re < π)
  have hc : 0 < (Complex.cos t / Complex.sin t).re := by
    rw [Complex.div_re, ← add_div]
    apply div_pos _ (Complex.normSq_pos.mpr sn)
    have hid : (Complex.cos t).re * (Complex.sin t).re +
        (Complex.cos t).im * (Complex.sin t).im = Real.cos t.re * Real.sin t.re := by
      simp only [Complex.cos_eq t, Complex.sin_eq t, Complex.add_re, Complex.sub_re,
        Complex.add_im, Complex.sub_im, Complex.mul_re, Complex.mul_im,
        ← Complex.ofReal_sinh, ← Complex.ofReal_cosh, Complex.ofReal_re, Complex.ofReal_im,
        Complex.sin_ofReal_re, Complex.cos_ofReal_re, Complex.sin_ofReal_im,
        Complex.cos_ofReal_im, Complex.I_re, Complex.I_im]
      linear_combination (Real.cos t.re * Real.sin t.re) * Real.cosh_sq_sub_sinh_sq t.im
    exact hid.symm ▸ mul_pos cospos sinpos
  apply Complex.mem_slitPlane_iff.mpr
  let w := Complex.cos t / Complex.sin t
  change 0 < (w^2).re ∨ (w^2).im ≠ 0
  change 0 < w.re at hc
  by_cases hi : w.im = 0
  · left
    simpa [sq, Complex.mul_re, hi] using mul_pos hc hc
  · right
    rw [sq, Complex.mul_im]
    rw [mul_comm w.im w.re]
    intro h
    exact (mul_ne_zero hc.ne' hi) (by linarith)

abbrev AngularParameter := Icc (0:ℝ) 1

/-- The finite-measure Stieltjes profile evaluated at cotangent squared. -/
def angularStieltjes (μ : FiniteMeasure AngularParameter) (t : ℂ) : ℂ :=
  ∫ u, (1 - ((u:ℝ):ℂ) + ((u:ℝ):ℂ) * (Complex.cos t / Complex.sin t)^2)⁻¹
    ∂(μ : Measure AngularParameter)

theorem norm_angularStieltjes (μ : FiniteMeasure AngularParameter) (t : ℂ)
    (hl : 0 < t.re) (hr : t.re < π/2) (hg : |Real.cos (2*t.re)| ≤ 3/4) :
    ‖angularStieltjes μ t‖ ≤ (μ.mass:ℝ) * (16 * Real.exp (2*|t.im|)) := by
  have hs := angular_sin_re_pos t hl hr
  have sn : Complex.sin t ≠ 0 := fun e => by simp [e] at hs
  rw [mul_comm]
  apply norm_integral_le_of_norm_le_const
  apply ae_of_all
  intro u
  have hv : |2*(u:ℝ)-1| ≤ 1 := abs_le.mpr ⟨by linarith [u.2.1],by linarith [u.2.2]⟩
  have hb := angularDenominator_lower (2*t) (2*(u:ℝ)-1) hv (by simpa using hg)
  push_cast at hb
  rw [angularKernel_identity _ _ sn (norm_pos_iff.mp (by linarith))]
  exact angularKernel_bound _ _ u.2.1 u.2.2 hg

def gaussianShift (b w : ℝ) (l : ℂ) : ℂ := Complex.exp (-(b:ℂ)*((w:ℂ)-l)^2)

theorem norm_gaussianShift (b w : ℝ) (l : ℂ) :
    ‖gaussianShift b w l‖ = Real.exp (b*l.im^2)*Real.exp (-b*(w-l.re)^2) := by
  rw [gaussianShift, Complex.norm_exp, ← Real.exp_add]
  congr 1
  simp [sq, Complex.mul_re, Complex.mul_im]
  ring

/-- The unnormalized Gaussian chart. A positive scalar normalization may be
restored uniformly after the angular constancy assertion. -/
def angularChart (b a : ℝ) (μ : ℝ → FiniteMeasure AngularParameter) (t : ℂ) : ℂ :=
  ∫ w:ℝ, gaussianShift b w ((a:ℂ)+Complex.log (Complex.sin t)) * angularStieltjes (μ w) t

/-- The real part of the logarithmic shift translates a Gaussian of fixed
mass. The imaginary part is uniformly bounded by half a turn of the
right half-plane. The resulting constant works in every good chart. -/
theorem norm_angularChart (b a M : ℝ) (hb : 0 < b)
    (μ : ℝ → FiniteMeasure AngularParameter) (hm : ∀ w, ((μ w).mass:ℝ) ≤ M)
    (t : ℂ) (hl : 0 < t.re) (hr : t.re < π/2) (hg : |Real.cos (2*t.re)| ≤ 3/4) :
    ‖angularChart b a μ t‖ ≤
        (16*M*Real.exp (b*(π/2)^2)*Real.sqrt (π/b))*Real.exp (2*|t.im|) := by
  let l := (a:ℂ) + Complex.log (Complex.sin t)
  have hi : |l.im| ≤ π/2 := by
    simpa [l, Complex.log_im] using
      (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (angular_sin_re_pos t hl hr))).le
  have hsq : l.im^2 ≤ (π/2)^2 := by
    nlinarith [sq_abs l.im, mul_self_le_mul_self (abs_nonneg l.im) hi]
  have hexp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsq hb.le)
  let A := Real.exp (b*(π/2)^2) * (M * (16 * Real.exp (2*|t.im|)))
  have hM : 0 ≤ M := (NNReal.coe_nonneg _).trans (hm 0)
  have hbound : ∀ w : ℝ, ‖gaussianShift b w l * angularStieltjes (μ w) t‖ ≤
      A * Real.exp (-b*(w-l.re)^2) := by
    intro w
    rw [norm_mul, norm_gaussianShift]
    calc
      _ ≤ (Real.exp (b*(π/2)^2)*Real.exp (-b*(w-l.re)^2)) *
          (M*(16*Real.exp (2*|t.im|))) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le)
        · exact (norm_angularStieltjes _ _ hl hr hg).trans
            (mul_le_mul_of_nonneg_right (hm w) (by positivity))
        · positivity
        · positivity
      _ = _ := by dsimp [A]; ring
  calc
    _ ≤ ∫ w : ℝ, A * Real.exp (-b*(w-l.re)^2) :=
      norm_integral_le_of_norm_le (((integrable_exp_neg_mul_sq hb).comp_sub_right l.re).const_mul A)
         (ae_of_all _ hbound)
    _ = _ := by
      rw [integral_const_mul, integral_sub_right_eq_self
        (f := fun x : ℝ => Real.exp (-b*x^2)), integral_gaussian]
      dsimp [A]; ring

/-- Good normals cover the plane with the same growth constant when the
spectral masses are bounded uniformly in the normal and log radius. -/
theorem exists_angularChart_bound (b a M : ℝ) (hb : 0 < b)
    (μ : ℤ → ℝ → FiniteMeasure AngularParameter)
    (hm : ∀ i w, ((μ i w).mass:ℝ) ≤ M) (z : ℂ) :
    ∃ i : ℤ, z ∈ angularStrip i ∧
      ‖angularChart b a (μ i) (z - (((i:ℝ)*(π/4):ℝ):ℂ))‖ ≤
        (16*M*Real.exp (b*(π/2)^2)*Real.sqrt (π/b))*Real.exp (2*|z.im|) := by
  obtain ⟨i, hi, hg⟩ := angularStrip_good_normal z
  refine ⟨i,hi,?_⟩
  rcases hi with ⟨h₁,h₂⟩
  have hb' := norm_angularChart b a M hb (μ i) (hm i) (z - (((i:ℝ)*(π/4):ℝ):ℂ))
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero] at hb'
  exact hb' (by linarith) (by linarith) hg

end IsingRotation
end
end

/-! Source 9 · MathlibProbe.StieltjesStrip. -/
section
/-! The positive Stieltjes profile and the log-radius Gaussian on the actual
axis and diagonal strips of AS-6. Continuity of the real profiles suffices,
including when the representing measures are chosen separately at each radius. -/

open Set MeasureTheory Complex
open scoped NNReal Real

noncomputable section
namespace IsingRotation

/-- Scaling the positive squared frequency transports the representing
measure by a positive reweighting and a fractional linear coordinate change. -/
theorem Stieltjes.exists_profile_rescaled (μ : FiniteMeasure Stieltjes.Parameter)
    (c : ℝ) (hc : 0 < c) :
    ∃ ν : FiniteMeasure Stieltjes.Parameter, ∀ z : Stieltjes.Frequency,
      Stieltjes.profile ν z = Stieltjes.profile μ ⟨c * (z:ℝ), mul_pos hc z.2⟩ := by
  let d (u : Stieltjes.Parameter) := 1 - (u:ℝ) + c * u
  have hd (u : Stieltjes.Parameter) : 0 < d u := by
    by_cases hz : (u:ℝ) = 0
    · simp [d, hz]
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr u.2.2)
        (mul_pos hc (lt_of_le_of_ne u.2.1 (Ne.symm hz)))
  let T (u : Stieltjes.Parameter) : Stieltjes.Parameter :=
    ⟨c * u / d u, div_nonneg (mul_nonneg hc.le u.2.1) (hd u).le,
      (div_le_one (hd u)).mpr (by dsimp [d]; linarith [u.2.2])⟩
  have hdc : Continuous d := by unfold d; fun_prop
  have hT : Continuous T := by
    apply Continuous.subtype_mk
    exact (continuous_const.mul continuous_subtype_val).div hdc fun u => (hd u).ne'
  let f (u : Stieltjes.Parameter) := (d u)⁻¹
  have hf : Continuous f := hdc.inv₀ fun u => (hd u).ne'
  have hfi : Integrable f (μ:Measure Stieltjes.Parameter) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let τ := (μ:Measure Stieltjes.Parameter).withDensity fun u => ENNReal.ofReal (f u)
  have : IsFiniteMeasure τ := isFiniteMeasure_withDensity_ofReal hfi.2
  refine ⟨⟨τ.map T, inferInstance⟩, ?_⟩
  intro z
  change (∫ u, Stieltjes.kernel z u ∂(τ.map T)) = _
  rw [integral_map hT.aemeasurable (Stieltjes.kernel z).continuous.aestronglyMeasurable]
  unfold τ
  rw [integral_withDensity_eq_integral_toReal_smul (μ := (μ : Measure Stieltjes.Parameter))
    (f := fun u => ENNReal.ofReal (f u)) (ENNReal.measurable_ofReal.comp hf.measurable)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) (fun u => Stieltjes.kernel z (T u))]
  apply integral_congr_ae
  filter_upwards with u
  rw [ENNReal.toReal_ofReal (show 0 ≤ f u from inv_nonneg.mpr (hd u).le), smul_eq_mul]
  change (d u)⁻¹ * (1-c*(u:ℝ)/d u + (c*u/d u)*(z:ℝ))⁻¹ =
      (1 - (u:ℝ) + u * (c * (z:ℝ)))⁻¹
  rw [← mul_inv]
  congr 1
  field_simp [(hd u).ne']
  dsimp [d]
  ring

theorem differentiableOn_angularChart (i : ℤ) (b a : ℝ) (hb : 0 < b)
    (ν : ℝ → FiniteMeasure AngularParameter) (M : ℝ≥0)
    (hm : ∀ w, (ν w).mass ≤ M)
    (hreal : ∀ x : Stieltjes.Frequency, Continuous fun w => Stieltjes.profile (ν w) x) :
    DifferentiableOn ℂ (fun Z => angularChart b a ν (Z - (i : ℂ) * (π / 4)))
      (angularStrip i) := by
  let u (Z : ℂ) := Z - (i : ℂ) * (π / 4)
  have hu : Differentiable ℂ u := differentiable_id.sub_const _
  have hopen : IsOpen (angularStrip i) :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hrange (Z : ℂ) (hz : Z ∈ angularStrip i) : 0 < (u Z).re ∧ (u Z).re < π/2 := by
    change (i : ℝ) * (π / 4) < Z.re ∧ Z.re < ((i : ℝ) + 2) * (π / 4) at hz
    have hre : (u Z).re = Z.re - (i : ℝ) * (π / 4) := by simp [u, Complex.mul_re]
    rw [hre]
    constructor <;> linarith [hz.1, hz.2]
  have hs (Z : ℂ) (hz : Z ∈ angularStrip i) : Complex.sin (u Z) ∈ slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (angular_sin_re_pos _ (hrange Z hz).1 (hrange Z hz).2))
  have hk (Z : ℂ) (hz : Z ∈ angularStrip i) :
      (Complex.cos (u Z) / Complex.sin (u Z))^2 ∈ slitPlane :=
    angular_cotSq_slit _ (hrange Z hz).1 (hrange Z hz).2
  have hsin := Complex.differentiable_sin.comp hu
  have hcos := Complex.differentiable_cos.comp hu
  refine Stieltjes.gaussian_stieltjes_chart_holomorphic b hb hopen
    (fun Z => (a:ℂ) + Complex.log (Complex.sin (u Z)))
    (fun Z => (Complex.cos (u Z) / Complex.sin (u Z))^2) ?_ ?_ hk ν (M:ℝ)
    (fun w => by exact_mod_cast hm w) ?_
  · intro Z hZ
    exact ((differentiableAt_const (a:ℂ)).add ((Complex.differentiableAt_log (hs Z hZ)).comp Z
      (hsin Z))).differentiableWithinAt
  · apply DifferentiableOn.pow
    apply DifferentiableOn.div hcos.differentiableOn hsin.differentiableOn
    exact fun Z hz => Complex.slitPlane_ne_zero (hs Z hz)
  · intro Z hz
    exact (Stieltjes.continuous_extension_family ν M hm hreal (hk Z hz)).aestronglyMeasurable

end IsingRotation
end
end

/-! Source 10 · MathlibProbe.NormalPacketFourier. -/
section
/-! Normal-time Fourier transform of positive-energy packets in AS-8.
The angular frequency convention is exp(-i ωt), with no 2π in the exponent. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal Real
namespace IsingRotation.PacketFourier

def mode (d ω t : ℝ) : ℂ :=
  Complex.exp (-(d:ℂ)*(|t|:ℝ) - (ω:ℂ)*Complex.I*t)

private def leftRate (d ω : ℝ) : ℂ := d - (ω:ℂ)*Complex.I
private def rightRate (d ω : ℝ) : ℂ := -d - (ω:ℂ)*Complex.I

private theorem mode_left (d ω : ℝ) : EqOn (mode d ω)
    (fun t : ℝ => Complex.exp (leftRate d ω*t)) (Iic 0) := by
  intro t ht
  simp only [mode, abs_of_nonpos (show t ≤ 0 from ht), Complex.ofReal_neg, leftRate]
  congr 1
  ring

private theorem mode_right (d ω : ℝ) : EqOn (mode d ω)
    (fun t : ℝ => Complex.exp (rightRate d ω*t)) (Ioi 0) := by
  intro t ht
  simp only [mode, abs_of_pos (show 0 < t from ht), rightRate]
  congr 1
  ring

theorem integrable_mode {d : ℝ} (hd : 0 < d) (ω : ℝ) : Integrable (mode d ω) := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0:ℝ)), integrableOn_union]
  exact ⟨(integrableOn_exp_mul_complex_Iic (a := leftRate d ω)
    (by simpa [leftRate, Complex.mul_re] using hd) 0).congr_fun (mode_left d ω).symm measurableSet_Iic,
    (integrableOn_exp_mul_complex_Ioi (a := rightRate d ω)
    (by simpa [rightRate, Complex.mul_re] using hd) 0).congr_fun (mode_right d ω).symm measurableSet_Ioi⟩

theorem integral_mode {d : ℝ} (hd : 0 < d) (ω : ℝ) :
    (∫ t : ℝ, mode d ω t) = ((2*d/(ω^2+d^2) : ℝ):ℂ) := by
  have hl : 0 < (leftRate d ω).re := by simpa [leftRate, Complex.mul_re] using hd
  have hr : (rightRate d ω).re < 0 := by simpa [rightRate, Complex.mul_re] using hd
  have h₁ : leftRate d ω ≠ 0 := fun h => by simp [h] at hl
  have h₂ : rightRate d ω ≠ 0 := fun h => by simp [h] at hr
  have h₃ : (ω:ℂ)^2+(d:ℂ)^2 ≠ 0 := by exact_mod_cast (show ω^2+d^2 ≠ 0 by positivity)
  rw [← integral_add_compl measurableSet_Iic (integrable_mode hd ω), compl_Iic,
    setIntegral_congr_fun measurableSet_Iic (mode_left d ω),
    setIntegral_congr_fun measurableSet_Ioi (mode_right d ω),
    integral_exp_mul_complex_Iic hl, integral_exp_mul_complex_Ioi hr]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_ofNat]
  field_simp [h₁, h₂, h₃]
  unfold leftRate rightRate
  ring_nf
  simp [Complex.I_sq]

theorem norm_mode (d ω t : ℝ) : ‖mode d ω t‖ = Real.exp (-d*|t|) := by
  simp [mode,Complex.norm_exp,Complex.mul_re,Complex.mul_im]

theorem integral_norm_mode {d : ℝ} (hd : 0 < d) (ω : ℝ) :
    (∫ t : ℝ, ‖mode d ω t‖) = 2/d := by
  have h := congrArg (RCLike.re : ℂ → ℝ) (integral_mode hd 0)
  erw [← integral_re (integrable_mode hd 0)] at h
  simp only [RCLike.re_to_complex, mode, Complex.ofReal_zero, zero_mul, sub_zero,
    ← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp, Complex.ofReal_re,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at h
  simp only [norm_mode]
  rw [h]
  field_simp

/-- A finite (1+E)⁻¹ moment suffices even for infinite total spectral mass. -/
def weight (E : ℝ≥0) : ℝ := (1+(E:ℝ))⁻¹

theorem sigmaFinite_of_weight {ρ : Measure ℝ≥0} (hρ : Integrable weight ρ) : SigmaFinite ρ := by
  let A (n : ℕ) := {E : ℝ≥0 | (1+(n:ℝ))⁻¹ ≤ weight E}
  refine ⟨⟨⟨A, fun _ => trivial, fun n => hρ.measure_ge_lt_top (show 0 < (1+(n:ℝ))⁻¹ by positivity), ?_⟩⟩⟩
  apply eq_univ_of_forall
  intro E
  obtain ⟨n,hn⟩ := exists_nat_ge (E:ℝ)
  refine mem_iUnion.mpr ⟨n, ?_⟩
  change (1+(n:ℝ))⁻¹ ≤ (1+(E:ℝ))⁻¹
  exact inv_anti₀ (by positivity) (by linarith)

/-- The even extension of the positive-time Laplace packet. At zero the
Bochner integral may take its default value when the total mass is infinite.
All subsequent time integrals are with respect to Lebesgue measure. -/
def packet (ρ : Measure ℝ≥0) (t : ℝ) : ℂ :=
  ∫ E : ℝ≥0, ((Real.exp (-(E:ℝ)*|t|) : ℝ):ℂ) ∂ρ

theorem integrable_packet_at {ρ : Measure ℝ≥0} (hρ : Integrable weight ρ)
    {t : ℝ} (ht : t ≠ 0) :
    Integrable (fun E : ℝ≥0 => ((Real.exp (-(E:ℝ)*|t|) : ℝ):ℂ)) ρ := by
  have ht' : 0 < |t| := abs_pos.mpr ht
  apply (hρ.const_mul (1+1/|t|)).mono' (Continuous.aestronglyMeasurable (by fun_prop))
  apply ae_of_all
  intro E
  have he := E.coe_nonneg
  have h₁ : 1 ≤ Real.exp ((E:ℝ)*|t|) := Real.one_le_exp (by positivity)
  have h₂ : (E:ℝ) ≤ Real.exp ((E:ℝ)*|t|) / |t| := by
    rw [le_div_iff₀ ht']
    linarith [Real.add_one_le_exp ((E:ℝ)*|t|)]
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), neg_mul,
    Real.exp_neg, weight, ← div_eq_mul_inv, inv_eq_one_div,
    div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  rw [one_mul, add_mul, one_mul, one_div, ← div_eq_inv_mul]
  exact add_le_add h₁ h₂

private theorem mode_add_energy (E : ℝ≥0) (ε ω t : ℝ) :
    mode ε ω t * (Real.exp (-(E:ℝ)*|t|) : ℂ) = mode ((E:ℝ)+ε) ω t := by
  unfold mode
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem norm_integral_bound (E : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    2/((E:ℝ)+ε) ≤ (2 / min 1 ε) * weight E := by
  have hmin : 0 < min 1 ε := lt_min (by norm_num) hε
  have he := E.coe_nonneg
  have hm := min_le_left (1:ℝ) ε
  have ha := min_le_right (1:ℝ) ε
  rw [weight, ← div_eq_mul_inv, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hm he]

private theorem integrable_abel_product {ρ : Measure ℝ≥0} (hρ : Integrable weight ρ)
    {ε : ℝ} (hε : 0 < ε) (ω : ℝ) :
    Integrable (Function.uncurry (fun (E:ℝ≥0) (t:ℝ) => mode ((E:ℝ)+ε) ω t)) (ρ.prod volume) := by
  have hcont : Continuous (Function.uncurry (fun (E:ℝ≥0) (t:ℝ) => mode ((E:ℝ)+ε) ω t)) := by
    dsimp [Function.uncurry, mode]
    fun_prop
  apply (integrable_prod_iff hcont.aestronglyMeasurable).mpr
  refine ⟨ae_of_all _ (fun E => integrable_mode (add_pos_of_nonneg_of_pos E.coe_nonneg hε) ω), ?_⟩
  change Integrable (fun E : ℝ≥0 => ∫ t : ℝ, ‖mode ((E:ℝ)+ε) ω t‖) ρ
  simp_rw [integral_norm_mode (add_pos_of_nonneg_of_pos (NNReal.coe_nonneg _) hε)]
  refine (hρ.const_mul (2/min 1 ε)).mono' ?_ (ae_of_all _ fun E => ?_)
  · apply Continuous.aestronglyMeasurable
    exact continuous_const.div (NNReal.continuous_coe.add continuous_const)
      (fun E => (add_pos_of_nonneg_of_pos E.coe_nonneg hε).ne')
  · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 2/((E:ℝ)+ε))]
    exact norm_integral_bound E hε

private theorem packet_mul_mode (ρ : Measure ℝ≥0) (ε ω t : ℝ) :
    mode ε ω t * packet ρ t = ∫ E : ℝ≥0, mode ((E:ℝ)+ε) ω t ∂ρ := by
  change mode ε ω t * (∫ E : ℝ≥0, (Real.exp (-(E:ℝ)*|t|):ℂ) ∂ρ) = _
  erw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ (fun E => mode_add_energy E ε ω t))

theorem integrable_abel_packet {ρ : Measure ℝ≥0} (hρ : Integrable weight ρ)
    {ε : ℝ} (hε : 0 < ε) (ω : ℝ) : Integrable (fun t : ℝ => mode ε ω t * packet ρ t) := by
  let _ := sigmaFinite_of_weight hρ
  simp_rw [packet_mul_mode]
  exact (integrable_abel_product hρ hε ω).integral_prod_right

/-- Exact damped normal-frequency identity by absolute Fubini. The input
only has a weighted energy moment. In particular the undamped time
correlation need not be absolutely integrable. -/
theorem integral_abel_packet {ρ : Measure ℝ≥0} (hρ : Integrable weight ρ)
    {ε : ℝ} (hε : 0 < ε) (ω : ℝ) :
    (∫ t : ℝ, mode ε ω t * packet ρ t) =
    ∫ E : ℝ≥0, ((2*((E:ℝ)+ε)/(ω^2+((E:ℝ)+ε)^2) : ℝ):ℂ) ∂ρ := by
  let _ := sigmaFinite_of_weight hρ
  let F (E : ℝ≥0) (t : ℝ) := mode ((E:ℝ)+ε) ω t
  have hF := integrable_abel_product hρ hε ω
  calc
    _ = ∫ t : ℝ, ∫ E : ℝ≥0, F E t ∂ρ := by
      apply integral_congr_ae
      apply ae_of_all
      intro t
      exact packet_mul_mode ρ ε ω t
    _ = ∫ E : ℝ≥0, ∫ t : ℝ, F E t ∂volume ∂ρ := (integral_integral_swap hF).symm
    _ = _ := integral_congr_ae (ae_of_all _ (fun E =>
       integral_mode (add_pos_of_nonneg_of_pos E.coe_nonneg hε) ω))

theorem resolvent_bound {ω ε : ℝ} (hω : ω ≠ 0) (hε : 0 ≤ ε) (E : ℝ≥0) :
    2*((E:ℝ)+ε)/(ω^2+((E:ℝ)+ε)^2) ≤ (2+1/|ω|)*weight E := by
  let d := (E:ℝ)+ε
  have hE : (E:ℝ) ≤ d := by dsimp [d]; linarith
  have h := E.coe_nonneg
  have hd : 0 ≤ d := h.trans hE
  have hw : 0 < |ω| := abs_pos.mpr hω
  have hden : 0 < ω^2+d^2 := add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hω) (sq_nonneg d)
  change 2*d/(ω^2+d^2) ≤ (2+1/|ω|)*(1+(E:ℝ))⁻¹
  rw [← div_eq_mul_inv, div_le_div_iff₀ hden (by positivity)]
  have hb : 2*d ≤ (1/|ω|)*(ω^2+d^2) := by
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hw]
    nlinarith [sq_nonneg (d-|ω|), sq_abs ω]
  nlinarith [mul_le_mul_of_nonneg_left hE hd]

/-- Remove Abel damping at each nonzero frequency. A possible atom of the
energy measure at zero contributes zero here. -/
theorem tendsto_abel_packet {ρ : Measure ℝ≥0} (hρ : Integrable weight ρ)
    {ω : ℝ} (hω : ω ≠ 0) :
    Tendsto (fun ε : ℝ => ∫ t : ℝ, mode ε ω t * packet ρ t) (𝓝[>] 0)
      (𝓝 (∫ E : ℝ≥0, ((2*(E:ℝ)/(ω^2+(E:ℝ)^2):ℝ):ℂ) ∂ρ)) := by
  suffices h : Tendsto (fun ε : ℝ =>
      ∫ E : ℝ≥0, ((2*((E:ℝ)+ε)/(ω^2+((E:ℝ)+ε)^2):ℝ):ℂ) ∂ρ)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ E : ℝ≥0, ((2*(E:ℝ)/(ω^2+(E:ℝ)^2):ℝ):ℂ) ∂ρ)) by
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ))] with ε hε
    exact (integral_abel_packet hρ hε ω).symm
  apply tendsto_integral_filter_of_dominated_convergence (fun E : ℝ≥0 => (2+1/|ω|)*weight E)
  · apply Eventually.of_forall
    intro ε
    apply Continuous.aestronglyMeasurable
    apply Complex.continuous_ofReal.comp
    apply Continuous.div (by fun_prop) (by fun_prop)
    intro E
    positivity
  · filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ))] with ε hε
    apply ae_of_all
    intro E
    have hp : 0 ≤ (E:ℝ)+ε := add_nonneg E.coe_nonneg (show 0 < ε from hε).le
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact resolvent_bound hω (show 0 < ε from hε).le E
  · exact hρ.const_mul _
  · apply ae_of_all
    intro E
    have hc : Continuous (fun ε : ℝ => ((2*((E:ℝ)+ε)/(ω^2+((E:ℝ)+ε)^2):ℝ):ℂ)) := by
      apply Complex.continuous_ofReal.comp
      apply Continuous.div (by fun_prop) (by fun_prop)
      intro ε
      positivity
    simpa using ((hc.tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ))))

/-- The AS-8 compactified measure needs just the original inverse-energy
moment. A possible infinite total mass at high energy is allowed. -/
theorem energyWeight_moment {ρ : Measure ℝ≥0} (hρ : Integrable weight ρ) :
    (∫⁻ E, (Stieltjes.energyWeight E : ℝ≥0∞) ∂ρ) < ⊤ := by
  apply hasFiniteIntegral_iff_ofNNReal.mp
  apply (hρ.2.const_mul (3:ℝ)).mono
  apply ae_of_all
  intro E
  have h := resolvent_bound (ω := 1) (ε := 0) (by norm_num) le_rfl E
  change ‖(Stieltjes.energyWeight E:ℝ)‖ ≤ ‖(3:ℝ)*weight E‖
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _),
    abs_of_nonneg (by dsimp [weight]; positivity : 0 ≤ (3:ℝ)*weight E)]
  simpa [Stieltjes.energyWeight, show (2:ℝ)+1 = 3 by norm_num] using h

/-- The Abel transforms for all nonzero normal frequencies have one
compactified Stieltjes measure. This version uses cycles per unit length
and includes the constant Fourier contribution of a spatial contact. -/
theorem exists_profile_abel_cycles {ρ : Measure ℝ≥0} (hρ : Integrable weight ρ)
    (contact : ℝ≥0) : ∃ ν : FiniteMeasure Stieltjes.Parameter,
    ∀ ξ : ℝ, ∀ hξ : ξ ≠ 0, Tendsto (fun ε : ℝ =>
      ((contact:ℝ):ℂ) + ∫ t : ℝ, mode ε (2*π*ξ) t * packet ρ t)
      (𝓝[>] (0:ℝ)) (𝓝 ((Stieltjes.profile ν ⟨ξ^2,sq_pos_of_ne_zero hξ⟩ : ℝ):ℂ)) := by
  obtain ⟨μ, hm⟩ := Stieltjes.profile_from_packet ρ contact (energyWeight_moment hρ)
  obtain ⟨ν, hν⟩ := Stieltjes.exists_profile_rescaled μ ((2*π)^2) (by positivity)
  refine ⟨ν,fun ξ hξ => ?_⟩
  have hω : 2*π*ξ ≠ 0 := mul_ne_zero (by positivity) hξ
  have ht := (tendsto_abel_packet hρ hω).const_add ((contact:ℝ):ℂ)
  rw [hν, hm]
  simp only [Complex.ofReal_add, integral_complex_ofReal] at ht ⊢
  convert ht using 2
  simp [mul_pow]

/-- The nonnegative time integral is well-defined before any assumption
about total or weighted mass of the energy measure. -/
def positiveLaplace (ρ : Measure ℝ≥0) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ E : ℝ≥0, ENNReal.ofReal (Real.exp (-(E:ℝ)*t)) ∂ρ

private theorem sigmaFinite_of_positive_laplace {ρ : Measure ℝ≥0} {t : ℝ}
    (h : positiveLaplace ρ t ≠ ⊤) : SigmaFinite ρ := by
  let f (E : ℝ≥0) := Real.exp (-(E:ℝ)*t)
  have hf := (lintegral_ofReal_ne_top_iff_integrable (f := f) (μ := ρ)
      (by dsimp [f]; fun_prop) (ae_of_all _ (fun E => (Real.exp_pos _).le))).mp h
  let A (n : ℕ) := {E : ℝ≥0 | (1+(n:ℝ))⁻¹ ≤ f E}
  refine ⟨⟨⟨A, fun _ => trivial, fun n => hf.measure_ge_lt_top (show 0 < (1+(n:ℝ))⁻¹ by positivity), ?_⟩⟩⟩
  apply eq_univ_of_forall
  intro E
  obtain ⟨n, hn⟩ := exists_nat_ge (f E)⁻¹
  refine mem_iUnion.mpr ⟨n, ?_⟩
  change (1+(n:ℝ))⁻¹ ≤ f E
  rw [← one_div, div_le_iff₀ (by positivity)]
  calc
    1 = f E * (f E)⁻¹ := (mul_inv_cancel₀ (Real.exp_pos _).ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le

private theorem weight_le_laplace_integral (E : ℝ≥0) :
    ENNReal.ofReal (weight E) ≤ ∫⁻ t : ℝ in Ioc 0 1,
      ENNReal.ofReal (Real.exp 1) * ENNReal.ofReal (Real.exp (-(E:ℝ)*t)) := by
  have he := E.coe_nonneg
  have hW : weight E ≤ 1 := inv_le_one_of_one_le₀ (by change 1 ≤ 1+(E:ℝ); linarith)
  calc
    _ = ∫⁻ _ : ℝ in Ioc 0 (weight E), (1:ℝ≥0∞) := by simp [Real.volume_Ioc]
    _ ≤ ∫⁻ t : ℝ in Ioc 0 (weight E),
      ENNReal.ofReal (Real.exp 1) * ENNReal.ofReal (Real.exp (-(E:ℝ)*t)) := by
      apply setLIntegral_mono' measurableSet_Ioc
      intro t ht
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      apply Real.one_le_exp
      have ht' : t ≤ 1/(1+(E:ℝ)) := by simpa only [one_div, weight] using ht.2
      have hta := (le_div_iff₀ (by positivity)).mp ht'
      nlinarith [ht.1]
    _ ≤ _ := lintegral_mono_set (Ioc_subset_Ioc le_rfl hW)

/-- Local integrability at time zero supplies the weighted spectral
moment in AS-8. One finite positive Laplace integral already makes
the energy measure sigma-finite, so Tonelli needs no extra hypothesis. -/
theorem integrable_weight_of_local_laplace {ρ : Measure ℝ≥0}
    (h : (∫⁻ t : ℝ in Ioc 0 1, positiveLaplace ρ t) < ⊤) : Integrable weight ρ := by
  have hex : ∃ t : ℝ, positiveLaplace ρ t ≠ ⊤ := by
    by_contra! htop
    simp_rw [htop] at h
    simp [Real.volume_Ioc] at h
  obtain ⟨t, ht⟩ := hex
  let _ := sigmaFinite_of_positive_laplace ht
  let c := ENNReal.ofReal (Real.exp 1)
  let F (E : ℝ≥0) (t : ℝ) := c * ENNReal.ofReal (Real.exp (-(E:ℝ)*t))
  have hcm : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hwm : Measurable weight := by
    change Measurable (fun E : ℝ≥0 => (1+(E:ℝ))⁻¹)
    fun_prop
  apply (lintegral_ofReal_ne_top_iff_integrable (f := weight) (μ := ρ) hwm.aestronglyMeasurable
    (ae_of_all _ (fun E => show 0 ≤ (1+(E:ℝ))⁻¹ by positivity))).mp
  apply ne_of_lt
  calc
    _ ≤ ∫⁻ E : ℝ≥0, ∫⁻ t : ℝ in Ioc 0 1, F E t ∂volume ∂ρ := lintegral_mono weight_le_laplace_integral
    _ = ∫⁻ t : ℝ in Ioc 0 1, ∫⁻ E : ℝ≥0, F E t ∂ρ := by
      apply lintegral_lintegral_swap
      exact Measurable.aemeasurable (by dsimp [Function.uncurry, F,c]; fun_prop)
    _ = c * ∫⁻ t : ℝ in Ioc 0 1, positiveLaplace ρ t := by
      simp_rw [F, lintegral_const_mul' c _ hcm, positiveLaplace]
    _ < ⊤ := ENNReal.mul_lt_top hcm.lt_top h

/-- Real-integral version for use with positive-time transfer limits.
The value assigned to the correlation at time zero plays no role. -/
theorem integrable_weight_of_time_correlation {ρ : Measure ℝ≥0} (K : ℝ → ℝ)
    (hK : IntegrableOn K (Ioc 0 1))
    (he : ∀ t : ℝ, 0 < t →
      Integrable (fun E : ℝ≥0 => Real.exp (-t*(E:ℝ))) ρ ∧
      (∫ E : ℝ≥0, Real.exp (-t*(E:ℝ)) ∂ρ) = K t) :
    Integrable weight ρ := by
  apply integrable_weight_of_local_laplace
  have hcon : ∀ t ∈ Ioc (0:ℝ) 1, positiveLaplace ρ t = ENNReal.ofReal (K t) := by
    intro t ht
    obtain ⟨hfi, heq⟩ := he t ht.1
    rw [← heq, ofReal_integral_eq_lintegral_ofReal hfi
          (ae_of_all _ (fun E => (Real.exp_pos _).le))]
    unfold positiveLaplace
    apply lintegral_congr
    intro E
    rw [neg_mul, mul_comm (E:ℝ) t, ← neg_mul]
  refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioc (fun t ht => (hcon t ht).le)) ?_
  exact lt_of_le_of_lt (lintegral_mono (fun t => ENNReal.ofReal_le_ofReal (le_abs_self (K t))))
    ((hasFiniteIntegral_iff_norm _).mp hK.2)

end IsingRotation.PacketFourier
end
end

/-! Source 11 · MathlibProbe.IsingPacketScaling. -/
section
/-! From the reflected Gibbs two-point form to a continuum time packet.
Time is in units of R two-layer steps, with the physical direction kept
in gridPacket. Packet coefficients and support may vary with the scale.
Only positive-time convergence is required. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology NNReal Real
namespace IsingScaling.Packet
open IsingRotation IsingRotation.Laplace

def gridPacket {ι : Type} [Fintype ι] (diagonal : Bool) (g : Site → ℝ) (c : ι → ℝ)
    (x y : ι → ℤ) (n : ℕ) : ℝ :=
  if diagonal then
    evenPacket c (fun m i j => g ![x i-x j+(m:ℤ), x i-x j-(m:ℤ), y i-y j]) n
  else evenPacket c (fun m i j => g ![(m:ℤ), x i-x j, y i-y j]) n

/-- A packet translated inward by a fixed number of two-layer steps.
The positive measure represents all moments of this one delayed packet. -/
def HasDelayedGridPacketMoments (g : Site → ℝ) (delay : ℕ) : Prop :=
  ∀ (d : Bool) {ι : Type} [Fintype ι] (c : ι → ℝ) (x y : ι → ℤ),
    ∃ ν : FiniteMeasure UnitInterval, ∀ k,
      (∫ v, (v:ℝ)^k ∂(ν : Measure UnitInterval)) = gridPacket d g c x y (k+delay)

/-- Undelayed two-layer moment identities, including time zero. -/
abbrev HasGridPacketMoments (g : Site → ℝ) : Prop := HasDelayedGridPacketMoments g 0

theorem gridPacketMoments_of_freePair {β : ℝ} {g : Site → ℝ}
    (hg : IsFreePairLimit β (fun x y => g (x-y))) : HasGridPacketMoments g := by
  intro d ι _ c x y
  cases d
  · exact axis_evenPacket_spectrum hg c x y
  · exact diagonal_evenPacket_spectrum hg c x y

private def meshEigenvalue (R : ℕ) (v : UnitInterval) : Eigenvalue :=
  ⟨(⟨v.val, v.2.1⟩ : ℝ≥0)^R, bot_le, pow_le_one₀ bot_le
    (show (⟨v.val, v.2.1⟩ : ℝ≥0) ≤ 1 from v.2.2)⟩

private theorem continuous_meshEigenvalue (R : ℕ) : Continuous (meshEigenvalue R) := by
  apply Continuous.subtype_mk
  apply Continuous.pow
  exact continuous_subtype_val.subtype_mk _

theorem scaled_packet_laplace_of_moments {g : Site → ℝ} {delay : ℕ}
    (hmom : HasDelayedGridPacketMoments g delay) (diagonal : Bool)
    (ι : ℕ → Type) [∀ n, Fintype (ι n)] (c : ∀ n, ι n → ℝ)
    (x y : ∀ n, ι n → ℤ) (R : ℕ → ℕ) (hR : Tendsto R atTop atTop)
    (H : ℝ → ℝ) (hc : ContinuousOn H (Ioi 0))
    (hl : ∀ t : ℝ, 0 < t → Tendsto
      (fun n => gridPacket diagonal g (c n) (x n) (y n) (⌊t*R n⌋₊+delay)) atTop (𝓝 (H t))) :
    ∃ ρ : Measure ℝ≥0, ∀ t : ℝ, 0 < t →
      Integrable (fun E : ℝ≥0 => Real.exp (-t*(E:ℝ))) ρ ∧
      (∫ E : ℝ≥0, Real.exp (-t*(E:ℝ)) ∂ρ) = H t := by
  have hν (n : ℕ) : ∃ ν : FiniteMeasure UnitInterval, ∀ k,
      (∫ v, (v:ℝ)^k ∂(ν:Measure UnitInterval)) = gridPacket diagonal g (c n) (x n) (y n) (k+delay) :=
    hmom diagonal (c n) (x n) (y n)
  choose ν hm using hν
  let μ (n : ℕ) := (ν n).map (meshEigenvalue (R n))
  obtain ⟨ρ, hρ⟩ := exists_laplace_measure_of_rounded_moment_limits μ R hR H hc (by
    intro t ht
    apply (hl t ht).congr'
    filter_upwards [hR.eventually (eventually_ge_atTop 1)] with n hn
    rw [← hm]
    let k := ⌊t*(R n : ℝ)⌋₊
    let s := (k:ℝ)/(R n:ℝ)
    have hcont : Continuous (fun v : Eigenvalue => ((v.val^s : ℝ≥0):ℝ)) :=
      NNReal.continuous_coe.comp ((NNReal.continuous_rpow_const
        (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))).comp continuous_subtype_val)
    change _ = ∫ v : Eigenvalue, ((v.val^s : ℝ≥0):ℝ)
                  ∂((ν n : Measure UnitInterval).map (meshEigenvalue (R n)))
    rw [integral_map (continuous_meshEigenvalue _).aemeasurable hcont.aestronglyMeasurable]
    apply integral_congr_ae
    apply ae_of_all
    intro v
    have hpos : (0 : ℝ) < R n := by exact_mod_cast (show 0 < R n by omega)
    have hs : (R n : ℝ) * s = k := by dsimp [s]; field_simp
    let b : ℝ≥0 := ⟨v.val,v.2.1⟩
    change (v:ℝ)^k = ((((b^(R n) : ℝ≥0)^s : ℝ≥0) : ℝ))
    rw [← NNReal.rpow_natCast_mul, hs, NNReal.rpow_natCast, NNReal.coe_pow]
    rfl)
  exact ⟨ρ, fun t ht => hρ ⟨t,ht⟩⟩

theorem scaled_packet_laplace {β : ℝ} {g : Site → ℝ}
    (hg : IsFreePairLimit β (fun x y => g (x-y))) (diagonal : Bool)
    (ι : ℕ → Type) [∀ n, Fintype (ι n)] (c : ∀ n, ι n → ℝ)
    (x y : ∀ n, ι n → ℤ) (R : ℕ → ℕ) (hR : Tendsto R atTop atTop)
    (H : ℝ → ℝ) (hc : ContinuousOn H (Ioi 0))
    (hl : ∀ t : ℝ, 0 < t → Tendsto
      (fun n => gridPacket diagonal g (c n) (x n) (y n) ⌊t*R n⌋₊) atTop (𝓝 (H t))) :
    ∃ ρ : Measure ℝ≥0, ∀ t : ℝ, 0 < t →
      Integrable (fun E : ℝ≥0 => Real.exp (-t*(E:ℝ))) ρ ∧
      (∫ E : ℝ≥0, Real.exp (-t*(E:ℝ)) ∂ρ) = H t :=
  scaled_packet_laplace_of_moments (gridPacketMoments_of_freePair hg) diagonal ι c x y R hR H hc hl

/-- A continuous positive-time limit of actual stationary lattice packets,
locally integrable through time zero, has a Stieltjes Fourier profile for
every nonzero normal frequency. No limiting spectral measure is an input. -/
theorem scaled_packet_frequency_profile {β : ℝ} {g : Site → ℝ}
    (hg : IsFreePairLimit β (fun x y => g (x-y))) (diagonal : Bool)
    (ι : ℕ → Type) [∀ n, Fintype (ι n)] (c : ∀ n, ι n → ℝ)
    (x y : ∀ n, ι n → ℤ) (R : ℕ → ℕ) (hR : Tendsto R atTop atTop)
    (H : ℝ → ℝ) (hc : ContinuousOn H (Ioi 0)) (hi : IntegrableOn H (Ioc 0 1))
    (hl : ∀ t : ℝ, 0 < t → Tendsto
      (fun n => gridPacket diagonal g (c n) (x n) (y n) ⌊t*R n⌋₊) atTop (𝓝 (H t)))
    (contact : ℝ≥0) : ∃ ν : FiniteMeasure Stieltjes.Parameter,
      ∀ ξ : ℝ, ∀ hξ : ξ ≠ 0, Tendsto (fun ε : ℝ =>
        ((contact:ℝ):ℂ) + ∫ t : ℝ, PacketFourier.mode ε (2*π*ξ) t * (H |t| : ℂ))
        (𝓝[>] (0:ℝ)) (𝓝 ((Stieltjes.profile ν ⟨ξ^2, sq_pos_of_ne_zero hξ⟩ : ℝ):ℂ)) := by
  obtain ⟨ρ, hρ⟩ := scaled_packet_laplace hg diagonal ι c x y R hR H hc hl
  obtain ⟨ν,hν⟩ := PacketFourier.exists_profile_abel_cycles
    (PacketFourier.integrable_weight_of_time_correlation H hi hρ) contact
  have hae : ∀ᵐ t : ℝ, PacketFourier.packet ρ t = (H |t| : ℂ) := by
    filter_upwards [volume.ae_ne (0:ℝ)] with t ht
    unfold PacketFourier.packet
    rw [integral_complex_ofReal, ← (hρ |t| (abs_pos.mpr ht)).2]
    congr 1
    apply integral_congr_ae
    exact ae_of_all _ (fun E => by simp only [neg_mul, mul_comm (E:ℝ) |t|])
  refine ⟨ν, fun ξ hξ => (hν ξ hξ).congr' (Eventually.of_forall fun ε => ?_)⟩
  congr 1
  apply integral_congr_ae
  filter_upwards [hae] with t ht
  rw [ht]

end IsingScaling.Packet
end
end

/-! Source 12 · MathlibProbe.ReflectedLatticePacket. -/
section
/-! A lattice site-reflection form gives every time moment of the actual
transverse packet on its even-layer mesh. The kernel is a function of the
difference of physical lattice sites. -/
noncomputable section
open Finset Filter MeasureTheory
open scoped Topology
namespace IsingScaling.Packet

/-- The signed two-point site-reflection form for a stationary real kernel. -/
def SiteReflectedPositive (g : Site → ℝ) (t : Site → ℤ) (r : Site → Site) : Prop :=
  ∀ {ι : Type} [Fintype ι] (x : ι → Site), (∀ i, 0 ≤ t (x i)) → ∀ c : ι → ℝ,
    0 ≤ ∑ i, ∑ j, c i * c j * g (x i - r (x j))

/-- Finite-volume reflection positivity passes to a stationary two-site
limit. An eventually nonnegative form suffices for each fixed set of sites. -/
theorem siteReflectedPositive_of_tendsto {g : Site → ℝ}
    {G : ℕ → Site → Site → ℝ} {t : Site → ℤ} {r : Site → Site}
    (hlim : ∀ x y, Tendsto (fun L => G L x y) atTop (𝓝 (g (x-y))))
    (hform : ∀ {ι : Type} [Fintype ι] (x : ι → Site), (∀ i, 0 ≤ t (x i)) →
      ∀ c : ι → ℝ, ∀ᶠ L : ℕ in atTop,
        0 ≤ ∑ i, ∑ j, c i * c j * G L (x i) (r (x j))) :
    SiteReflectedPositive g t r := by
  intro ι _ x hx c
  apply ge_of_tendsto _ (hform x hx c)
  exact tendsto_finset_sum _ fun i _ => tendsto_finset_sum _ fun j _ =>
    tendsto_const_nhds.mul (hlim _ _)

/-- The two source positions in every time Hankel matrix come from one
reflected half-lattice list. Boundedness controls the odd differences. -/
theorem completeMonotone_of_site_reflection {g : Site → ℝ}
    (hbound : ∀ z, |g z| ≤ 1)
    (t : Site → ℤ) (r : Site → Site) (hpos : SiteReflectedPositive g t r)
    {ι : Type} [Fintype ι] (X : ℕ → ι → Site) (hX : ∀ p i, 0 ≤ t (X p i))
    (K : ℕ → ι → ι → ℝ) (hK : ∀ p q i j, g (X p i - r (X q j)) = K (p+q) i j)
    (c : ι → ℝ) (k n : ℕ) : 0 ≤ (diff^[k]) (IsingScaling.evenPacket c K) n := by
  classical
  apply Packet.completeMonotone_of_hankel
  · intro J _ d γ s
    let T (j : J × ι) := X (s + 2*d j.1) j.2
    let b (j : J × ι) := γ j.1 * c j.2
    have hp := hpos T (fun _ => hX _ _) b
    simp only [Fintype.sum_prod_type, T, b, hK] at hp
    refine hp.trans_eq ?_
    simp only [IsingScaling.evenPacket, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    rw [show s+2*d i+(s+2*d j) = 2*(s+d i+d j) by omega]
    ring
  · refine ⟨∑ i, ∑ j, |c i| * |c j|, ?_⟩
    intro s
    unfold IsingScaling.evenPacket
    apply (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    intro i _
    apply (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    intro j _
    have hB := hbound (X (2*s) i - r (X 0 j))
    rw [hK, add_zero] at hB
    rw [abs_mul, abs_mul]
    exact mul_le_of_le_one_right (by positivity) hB

/-- Moments along (2n,0,0) with transverse offsets (0,x_i,y_i). -/
theorem axis_gridPacket_spectrum_of_site_reflection {g : Site → ℝ}
    (hbound : ∀ z, |g z| ≤ 1)
    (hpos : SiteReflectedPositive g (fun v => v 0)
      (signedPerm (Equiv.refl _) (fun l => decide (l = 0))))
    {ι : Type} [Fintype ι] (c : ι → ℝ) (x y : ι → ℤ) :
    ∃ μ : FiniteMeasure UnitInterval, ∀ n,
      (∫ t, (t:ℝ)^n ∂(μ : Measure UnitInterval)) = gridPacket false g c x y n := by
  apply hausdorff_moments
  intro k n
  change 0 ≤ (diff^[k]) (IsingScaling.evenPacket c (fun m i j =>
    g ![(m:ℤ), x i-x j, y i-y j])) n
  let X (p : ℕ) (i : ι) : Site := ![(p:ℤ), x i, y i]
  apply completeMonotone_of_site_reflection (g := g) hbound (fun w => w 0)
    (signedPerm (Equiv.refl _) (fun l => decide (l = 0))) hpos X
  · intro p i
    change 0 ≤ (p:ℤ)
    omega
  · intro p q i j
    apply congrArg g
    funext l
    fin_cases l
    · change (p:ℤ) - -(q:ℤ) = ((p+q:ℕ):ℤ)
      omega
    · rfl
    · rfl

/-- Moments along (2n,-2n,0) with transverse offsets (x_i,x_i,y_i). -/
theorem diagonal_gridPacket_spectrum_of_site_reflection {g : Site → ℝ}
    (hbound : ∀ z, |g z| ≤ 1)
    (hpos : SiteReflectedPositive g (fun v => v 0-v 1)
      (signedPerm (Equiv.swap 0 1) (fun _ => false)))
    {ι : Type} [Fintype ι] (c : ι → ℝ) (x y : ι → ℤ) :
    ∃ μ : FiniteMeasure UnitInterval, ∀ n,
      (∫ t, (t:ℝ)^n ∂(μ : Measure UnitInterval)) = gridPacket true g c x y n := by
  apply hausdorff_moments
  intro k n
  change 0 ≤ (diff^[k]) (IsingScaling.evenPacket c (fun m i j =>
    g ![x i-x j+(m:ℤ), x i-x j-(m:ℤ), y i-y j])) n
  let X (p : ℕ) (i : ι) : Site := ![x i + (p:ℤ), x i - (p:ℤ), y i]
  apply completeMonotone_of_site_reflection (g := g) hbound (fun w => w 0 - w 1)
    (signedPerm (Equiv.swap 0 1) (fun _ => false)) hpos X
  · intro p i
    change 0 ≤ (x i + (p:ℤ)) - (x i - (p:ℤ))
    omega
  · intro p q i j
    apply congrArg g
    funext l
    fin_cases l
    · change (x i + (p:ℤ)) - (x j - (q:ℤ)) = x i - x j + ((p+q:ℕ):ℤ)
      omega
    · change (x i - (p:ℤ)) - (x j + (q:ℤ)) = x i - x j - ((p+q:ℕ):ℤ)
      omega
    · rfl

/-- The two representative normals of the cubic action. The output is one
positive finite measure for every entire normal-time sequence. -/
theorem gridPacket_spectrum_of_site_reflection {g : Site → ℝ}
    (hbound : ∀ z, |g z| ≤ 1)
    (haxis : SiteReflectedPositive g (fun v => v 0)
      (signedPerm (Equiv.refl _) (fun l => decide (l = 0))))
    (hdiag : SiteReflectedPositive g (fun v => v 0-v 1)
      (signedPerm (Equiv.swap 0 1) (fun _ => false)))
    (diagonal : Bool) {ι : Type} [Fintype ι] (c : ι → ℝ) (x y : ι → ℤ) :
    ∃ μ : FiniteMeasure UnitInterval, ∀ n,
      (∫ t, (t:ℝ)^n ∂(μ : Measure UnitInterval)) = gridPacket diagonal g c x y n := by
  cases diagonal
  · exact axis_gridPacket_spectrum_of_site_reflection hbound haxis c x y
  · exact diagonal_gridPacket_spectrum_of_site_reflection hbound hdiag c x y




end IsingScaling.Packet
end
end

/-! Source 13 · MathlibProbe.IsingTwoPointTangent. -/
section
/-! Cube-normalized lattice two-point measures and their vague tangents.
The finite-to-infinite hypothesis is a limit of explicit Gibbs sums.
Only the microscopic signed permutations are used in this module. -/

noncomputable section
open MeasureTheory Filter
open scoped Topology ENNReal CompactlySupported
namespace IsingScaling

abbrev Space := EuclideanSpace ℝ (Fin 3)

def susceptibility (g : Site → ℝ) (R : ℕ) : ℝ := ∑ x ∈ cube R, g x

def scaledSite (R : ℕ) (x : Site) : Space :=
  WithLp.toLp 2 (fun i => (x i : ℝ) / (R : ℝ))

/-- For nonnegative correlations and positive cube mass the coefficient is g/χ. -/
def twoPointMeasure (g : Site → ℝ) (R : ℕ) : Measure Space :=
  Measure.sum fun x => ENNReal.ofReal (g x / susceptibility g R) •
    Measure.dirac (scaledSite R x)

/-- Original-model tangent data. Convergence is tested against every real,
compactly supported continuous function and the scales tend to infinity. -/
structure IsTwoPointTangent (β : ℝ) (μ : Measure Space) : Prop where
  realizes : ∃ (g : Site → ℝ) (R : ℕ → ℕ),
    IsFreeTwoPoint β g ∧ (∀ x, 0 ≤ g x) ∧ (∀ j, 0 < susceptibility g (R j)) ∧
    Tendsto R atTop atTop ∧
    ∀ f : C_c(Space, ℝ), Tendsto (fun j => ∫ x, f x ∂twoPointMeasure g (R j))
      atTop (𝓝 (∫ x, f x ∂μ))

theorem twoPointMeasure_map {β g} (hg : IsFreeTwoPoint β g) (R : ℕ)
    (p : Equiv.Perm (Fin 3)) (s) (T : Space ≃ₜ Space)
    (hT : ∀ x, T (scaledSite R x) = scaledSite R (signedPerm p s x)) :
    (twoPointMeasure g R).map T = twoPointMeasure g R := by
  classical
  unfold twoPointMeasure
  rw [Measure.map_sum T.continuous.measurable.aemeasurable]
  ext B hB
  simp only [Measure.sum_apply _ hB, Measure.map_smul,
    Measure.map_dirac' T.continuous.measurable, hT]
  let b (x : Site) := (ENNReal.ofReal (g x / susceptibility g R) •
    Measure.dirac (scaledSite R x)) B
  calc
    _ = ∑' x, b (signedPerm p s x) := by
      apply tsum_congr
      intro x
      simp only [b, freeLimit_signedPerm hg]
    _ = _ := Equiv.tsum_eq (signedPerm p s) b

theorem IsTwoPointTangent.map_eq {β : ℝ} {μ : Measure Space} [μ.Regular] (hμ : IsTwoPointTangent β μ)
    (p : Equiv.Perm (Fin 3)) (s) (T : Space ≃ₜ Space)
    (hT : ∀ R x, T (scaledSite R x) = scaledSite R (signedPerm p s x)) :
    μ.map T = μ := by
  obtain ⟨g, R, hg, _, _, _, hlim⟩ := hμ.realizes
  have : (μ.map T).Regular := Measure.Regular.map T
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  let fT := f.comp T.toCocompactMap
  have hcomp (ν : Measure Space) : ∫ x, f x ∂ν.map T = ∫ x, fT x ∂ν := by
    exact integral_map T.continuous.measurable.aemeasurable f.continuous.aestronglyMeasurable
  rw [hcomp]
  apply tendsto_nhds_unique (hlim fT)
  have heq (j : ℕ) : ∫ x, fT x ∂twoPointMeasure g (R j) = ∫ x, f x ∂twoPointMeasure g (R j) := by
    rw [← hcomp, twoPointMeasure_map hg _ p s T (hT _)]
  simpa only [heq] using hlim f

/-- The signed coordinate permutation acting on Euclidean three-space. -/
def cubicMotion (p : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) : Space ≃ₗᵢ[ℝ] Space where
  toFun x := WithLp.toLp 2 fun i => if s i then -x (p i) else x (p i)
  invFun y := WithLp.toLp 2 fun j => if s (p.symm j) then -y (p.symm j) else y (p.symm j)
  left_inv x := by
    ext i
    change (if s (p.symm i) then -(if s (p.symm i) then -_ else _) else
      (if s (p.symm i) then -_ else _)) = _
    cases s (p.symm i) <;> simp
  right_inv y := by
    ext i
    change (if s i then -(if s (p.symm (p i)) then -_ else _) else
      (if s (p.symm (p i)) then -_ else _)) = _
    simp only [Equiv.symm_apply_apply]
    cases s i <;> simp
  map_add' x y := by
    ext i
    change (if s i then -(x (p i) + y (p i)) else _) = (if s i then _ else _) + (if s i then _ else _)
    cases s i <;> simp [add_comm]
  map_smul' t x := by
    ext i
    change (if s i then -(t * x (p i)) else _) = t * (if s i then _ else _)
    cases s i <;> simp
  norm_map' x := by
    let y : Space := WithLp.toLp 2 fun i => if s i then -x (p i) else x (p i)
    change ‖y‖ = ‖x‖
    have hh : ‖y‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      calc
        _ = ∑ i, (x (p i))^2 := by
          apply Finset.sum_congr rfl
          intro i _
          change (if s i then -x (p i) else x (p i)) ^ 2 = _
          cases s i <;> simp
        _ = _ := Equiv.sum_comp p (fun i => (x i)^2)
    nlinarith [norm_nonneg y, norm_nonneg x]

@[simp] theorem cubicMotion_scaledSite (p : Equiv.Perm (Fin 3)) (s) (R x) :
    cubicMotion p s (scaledSite R x) = scaledSite R (signedPerm p s x) := by
  ext i
  change (if s i then -((x (p i) : ℝ) / R) else _) =
    (((if s i then -x (p i) else x (p i) : ℤ) : ℝ) / R)
  cases s i <;> simp [scaledSite, neg_div]

theorem IsTwoPointTangent.cubic_invariant {β : ℝ} {μ : Measure Space} [μ.Regular]
    (hμ : IsTwoPointTangent β μ) (p : Equiv.Perm (Fin 3)) (s) :
    μ.map (cubicMotion p s) = μ :=
  hμ.map_eq p s (cubicMotion p s).toHomeomorph (cubicMotion_scaledSite p s)

end IsingScaling
end
end

/-! Source 14 · MathlibProbe.IsingGibbsPositivity. -/
section
/-! First Griffiths inequality for the finite Gibbs sums used by the
tangent definition. This also certifies positivity of the susceptibility
denominators for limits of these actual sums. -/
open Finset Filter MeasureTheory
open scoped Topology BigOperators CompactlySupported
noncomputable section
namespace IsingScaling

private def spinFlip {V : Type*} (η σ : V → Bool) : V → Bool :=
  fun i => if η i then σ i else !(σ i)

private def flipPerm {V : Type*} (η : V → Bool) : Equiv.Perm (V → Bool) where
  toFun := spinFlip η
  invFun := spinFlip η
  left_inv σ := by funext i; cases h : η i <;> simp [spinFlip, h]
  right_inv σ := by funext i; cases h : η i <;> simp [spinFlip, h]

private structure SpinMonomial {V : Type*} (F : (V → Bool) → ℝ) : Prop where
  sign : ∀ σ, F σ = 1 ∨ F σ = -1
  flip : ∀ η σ, F (spinFlip η σ) = F η * F σ

private theorem site_monomial {V : Type*} (i : V) :
    SpinMonomial (fun σ => value (σ i)) where
  sign σ := by cases σ i <;> simp [value]
  flip η σ := by cases h : η i <;> cases h' : σ i <;> simp [spinFlip, value, h, h']

private theorem SpinMonomial.mul {V : Type*} {F G : (V → Bool) → ℝ}
    (hF : SpinMonomial F) (hG : SpinMonomial G) :
    SpinMonomial (fun σ => F σ * G σ) where
  sign σ := by rcases hF.sign σ with h|h <;> rcases hG.sign σ with h'|h' <;> simp [h,h']
  flip η σ := by rw [hF.flip, hG.flip]; ring

private theorem sum_character_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    {F : (V → Bool) → ℝ} (hF : SpinMonomial F) : 0 ≤ ∑ σ, F σ := by
  classical
  by_cases h : ∀ σ, F σ = 1
  · exact Finset.sum_nonneg fun σ _ => by rw [h]; norm_num
  · push Not at h
    obtain ⟨η,hη⟩ := h
    have hm := (hF.sign η).resolve_left hη
    have eq := Equiv.sum_comp (flipPerm η) F
    have he (σ : V → Bool) : F (flipPerm η σ) = -F σ := by
      change F (spinFlip η σ) = _
      rw [hF.flip, hm, neg_one_mul]
    simp only [he, Finset.sum_neg_distrib] at eq
    linarith

private theorem gibbs_monomial_nonneg {V E : Type*} [Fintype V] [DecidableEq V]
    (K : Finset E) (J : E → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (B : E → (V → Bool) → ℝ) (hB : ∀ e, SpinMonomial (B e))
    (F : (V → Bool) → ℝ) (hF : SpinMonomial F) :
    0 ≤ ∑ σ, F σ * Real.exp (∑ e ∈ K, J e * B e σ) := by
  classical
  induction K using Finset.induction_on generalizing F with
  | empty => simpa using sum_character_nonneg hF
  | @insert e S he ih =>
    let W (σ : V → Bool) := Real.exp (∑ j ∈ S, J j * B j σ)
    have exp_term (σ : V → Bool) :
        Real.exp (J e * B e σ) = Real.cosh (J e) + B e σ * Real.sinh (J e) := by
      rcases (hB e).sign σ with h|h <;> simp [h, Real.cosh_eq, Real.sinh_eq] <;> ring
    have hex (σ : V → Bool) :
        F σ * Real.exp (∑ j ∈ insert e S, J j * B j σ) =
        Real.cosh (J e) * (F σ * W σ) + Real.sinh (J e) * ((F σ * B e σ) * W σ) := by
      rw [sum_insert he, Real.exp_add, exp_term]
      dsimp [W]
      ring
    simp only [hex, Finset.sum_add_distrib, ← Finset.mul_sum]
    exact add_nonneg (mul_nonneg (Real.cosh_pos _).le (ih F hF))
      (mul_nonneg (Real.sinh_nonneg_iff.mpr (hJ e)) (ih _ (hF.mul (hB e))))

private theorem freePartition_pos (β : ℝ) (L : ℕ) : 0 < ∑ σ : Spin L, gibbsWeight β L σ :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

private theorem spinFlip_comm {V : Type*} (η σ : V → Bool) : spinFlip η σ = spinFlip σ η := by
  funext i
  cases h : η i <;> cases h' : σ i <;> simp [spinFlip,h,h']

/-- The replica change of variables gives the second Griffiths inequality.
Each fixed relative spin configuration leaves ferromagnetic couplings. -/
private theorem gibbs_covariance_nonneg {V E : Type*} [Fintype V] [DecidableEq V]
    (K : Finset E) (J : E → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (B : E → (V → Bool) → ℝ) (hB : ∀ e, SpinMonomial (B e))
    (F G : (V → Bool) → ℝ) (hF : SpinMonomial F) (hG : SpinMonomial G) :
    let W (σ : V → Bool) := Real.exp (∑ e ∈ K, J e * B e σ)
    (∑ σ, W σ * F σ) * (∑ σ, W σ * G σ) ≤
      (∑ σ, W σ * F σ * G σ) * ∑ σ, W σ := by
  classical
  dsimp only
  let W (σ : V → Bool) := Real.exp (∑ e ∈ K, J e * B e σ)
  let f (σ τ : V → Bool) := W σ * W τ * (F σ-F τ) * (G σ-G τ)
  have hprod (η σ : V → Bool) : W σ * W (spinFlip η σ) =
      Real.exp (∑ e ∈ K, (J e * (1+B e η)) * B e σ) := by
    unfold W
    rw [← Real.exp_add, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro e _
    rw [(hB e).flip]
    ring
  have hη (η : V → Bool) : 0 ≤ ∑ σ, f σ (spinFlip η σ) := by
    have hplus (e : E) : 0 ≤ J e * (1+B e η) := by
      apply mul_nonneg (hJ e)
      rcases (hB e).sign η with h|h <;> rw [h] <;> norm_num
    have ht := gibbs_monomial_nonneg K _ hplus B hB _ (hF.mul hG)
    have nonneg_of_sign (A : (V → Bool) → ℝ) (hA : SpinMonomial A) : 0 ≤ 1 - A η := by
      rcases hA.sign η with h|h <;> rw [h] <;> norm_num
    apply (mul_nonneg (mul_nonneg (nonneg_of_sign F hF) (nonneg_of_sign G hG)) ht).trans_eq
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    dsimp only [f]
    rw [hprod, hF.flip, hG.flip]
    ring
  have htotal : 0 ≤ ∑ σ, ∑ τ, f σ τ := by
    have hpos := Finset.sum_nonneg (s := Finset.univ) fun η _ => hη η
    rw [Finset.sum_comm] at hpos
    apply hpos.trans_eq
    apply Finset.sum_congr rfl
    intro σ _
    calc
      _ = ∑ η, f σ (flipPerm σ η) := Finset.sum_congr rfl fun η _ =>
        congrArg (f σ) (spinFlip_comm η σ)
      _ = _ := Equiv.sum_comp (flipPerm σ) (f σ)
  have hex (σ τ : V → Bool) : f σ τ =
      (W σ*F σ*G σ)*W τ + W σ*(W τ*F τ*G τ) -
      (W σ*F σ)*(W τ*G τ) - (W σ*G σ)*(W τ*F τ) := by dsimp only [f]; ring
  simp only [hex, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul] at htotal
  change (∑ σ, W σ * F σ) * (∑ σ, W σ * G σ) ≤ (∑ σ, W σ * F σ * G σ) * ∑ σ, W σ
  linarith only [htotal]

/-- Unnormalized Griffiths covariance for two spin pairs on any finite
ferromagnetic graph, with arbitrary inhomogeneous bond weights. -/
theorem finite_pair_covariance_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (K : Finset (V × V)) (J : V × V → ℝ) (hJ : ∀ e, 0 ≤ J e) (a b c d : V) :
    let pair (i j : V) (σ : V → Bool) := value (σ i)*value (σ j)
    let W (σ : V → Bool) := Real.exp (∑ e ∈ K, J e * pair e.1 e.2 σ)
    (∑ σ, W σ * pair a b σ) * (∑ σ, W σ * pair c d σ) ≤
       (∑ σ, W σ * pair a b σ * pair c d σ) * ∑ σ, W σ :=
  gibbs_covariance_nonneg K J hJ _ (fun e => (site_monomial e.1).mul (site_monomial e.2))
    _ _ ((site_monomial a).mul (site_monomial b)) ((site_monomial c).mul (site_monomial d))

def bondScore {V : Type*} (e : V × V) (σ : V → Bool) : ℝ :=
  value (σ e.1) * value (σ e.2)

def bondWeight {V : Type*} (K : Finset (V × V)) (J : V × V → ℝ) (σ : V → Bool) : ℝ :=
  Real.exp (∑ e ∈ K, J e * bondScore e σ)

def graphPair {V : Type*} [Fintype V] [DecidableEq V]
    (K : Finset (V × V)) (J : V × V → ℝ) (p : V × V) : ℝ :=
  (∑ σ : V → Bool, bondWeight K J σ * bondScore p σ) / ∑ σ : V → Bool, bondWeight K J σ

private theorem graphPair_insert {V : Type*} [Fintype V] [DecidableEq V]
    (K : Finset (V × V)) (J : V × V → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (p e : V × V) (he : e ∉ K) : graphPair K J p ≤ graphPair (insert e K) J p := by
  classical
  let W := bondWeight K J
  let Z := ∑ σ : V → Bool, W σ
  let N (p : V × V) := ∑ σ : V → Bool, W σ * bondScore p σ
  let T := ∑ σ : V → Bool, W σ * bondScore p σ * bondScore e σ
  let c := Real.cosh (J e)
  let s := Real.sinh (J e)
  have hinc (σ : V → Bool) : bondWeight (insert e K) J σ = W σ * (c + s * bondScore e σ) := by
    rw [bondWeight, sum_insert he, Real.exp_add, mul_comm]
    apply congrArg (W σ * ·)
    rcases ((site_monomial e.1).mul (site_monomial e.2)).sign σ with h|h <;>
      change bondScore e σ = _ at h <;> simp [h,c,s,Real.cosh_eq,Real.sinh_eq] <;> ring
  have hZ (S : Finset (V × V)) : 0 < ∑ σ : V → Bool, bondWeight S J σ :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  unfold graphPair
  rw [div_le_div_iff₀ (hZ K) (hZ _)]
  have h1 : (∑ σ : V → Bool, bondWeight (insert e K) J σ) = c*Z+s*N e := by
    dsimp only [Z,N]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun σ _ => (hinc σ).trans (by ring)
  have h2 : (∑ σ : V → Bool, bondWeight (insert e K) J σ * bondScore p σ) =
      c*N p+s*T := by
    dsimp only [N,T]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro σ _
    rw [hinc]
    ring
  rw [h1,h2]
  have hcov : N p * N e ≤ T*Z := finite_pair_covariance_nonneg K J hJ p.1 p.2 e.1 e.2
  have hs : 0 ≤ s := Real.sinh_nonneg_iff.mpr (hJ e)
  change N p * (c*Z + s*N e) ≤ (c*N p+s*T)*Z
  linarith only [mul_le_mul_of_nonneg_left hcov hs]

/-- Free spin correlations increase under any enlargement of the edge set
on a fixed finite vertex space. -/
theorem graphPair_mono {V : Type*} [Fintype V] [DecidableEq V] {K K' : Finset (V × V)}
    (h : K ⊆ K') (J : V × V → ℝ) (hJ : ∀ e, 0 ≤ J e) (p : V × V) :
    graphPair K J p ≤ graphPair K' J p := by
  have extend (S : Finset (V × V)) : graphPair K J p ≤ graphPair (S ∪ K) J p := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert e S _ ih =>
      rw [Finset.insert_union]
      by_cases he : e ∈ S ∪ K
      · simpa [Finset.insert_eq_of_mem he] using ih
      · exact ih.trans (graphPair_insert _ J hJ p e he)
  simpa only [Finset.union_eq_left.mpr h] using extend K'

@[simp] private theorem zero_mem_cube (L : ℕ) : (0 : Site) ∈ cube L := by
  simp [cube, Fintype.mem_piFinset]

theorem freeTwoPoint_zero (β : ℝ) (L : ℕ) : freeTwoPoint β L 0 = 1 := by
  have hh (σ : Spin L) : gibbsWeight β L σ * occupation L σ 0 * occupation L σ 0 =
      gibbsWeight β L σ := by
    simp only [occupation, dif_pos (zero_mem_cube L), value]
    split <;> ring
  simp only [freeTwoPoint, hh, div_self (freePartition_pos β L).ne']

theorem freeTwoPoint_nonneg {β : ℝ} (hβ : 0 ≤ β) (L : ℕ) (x : Site) :
    0 ≤ freeTwoPoint β L x := by
  classical
  unfold freeTwoPoint
  apply div_nonneg _ (freePartition_pos _ _).le
  by_cases hx : x ∈ cube L
  · let V := ↥(cube L)
    let J (e : V × V) : ℝ := if latticeDistance e.1 e.2 = 1 then β/2 else 0
    let B (e : V × V) (σ : V → Bool) := value (σ e.1) * value (σ e.2)
    have hW (σ : Spin L) :
        Real.exp (∑ e : V × V, J e * B e σ) = gibbsWeight β L σ := by
      congr 1
      rw [Fintype.sum_prod_type]
      unfold interaction
      rw [← mul_div_assoc, Finset.mul_sum, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j _
      dsimp only [J,B]
      split <;> ring
    have h := gibbs_monomial_nonneg (V:=V) Finset.univ J
      (fun e => by dsimp [J]; split <;> positivity) B
      (fun e => (site_monomial e.1).mul (site_monomial e.2))
      _ ((site_monomial (⟨0,zero_mem_cube L⟩ : V)).mul (site_monomial (⟨x,hx⟩ : V)))
    apply h.trans_eq
    apply Finset.sum_congr rfl
    intro σ _
    rw [hW]
    simp only [occupation, dif_pos (zero_mem_cube L), dif_pos hx]
    ring
  · simp [occupation,hx]

theorem IsFreeTwoPoint.positive_cube_mass {β : ℝ} {g : Site → ℝ}
    (hg : IsFreeTwoPoint β g) (hβ : 0 ≤ β) :
    (∀ x, 0 ≤ g x) ∧ ∀ R, 0 < susceptibility g R := by
  have hp (x) : 0 ≤ g x :=
    ge_of_tendsto (hg x) (Eventually.of_forall fun L => freeTwoPoint_nonneg hβ L x)
  have h0 : g 0 = 1 := tendsto_nhds_unique (hg 0) (by
    simp only [freeTwoPoint_zero]
    exact tendsto_const_nhds)
  exact ⟨hp, fun R => lt_of_lt_of_le (by rw [h0]; norm_num : 0 < g 0)
    (Finset.single_le_sum (fun x _ => hp x) (zero_mem_cube R))⟩

/-- For ferromagnetic inverse temperature, every locally vague limit of the
normalized free correlations is a tangent in the sense used by AS-7. -/
theorem IsTwoPointTangent.of_free_vagueLimit {β : ℝ} (hβ : 0 ≤ β)
    {g : Site → ℝ} (hg : IsFreeTwoPoint β g) (R : ℕ → ℕ) (hR : Tendsto R atTop atTop)
    {μ : Measure Space} (hlim : ∀ f : C_c(Space, ℝ),
      Tendsto (fun j => ∫ x, f x ∂twoPointMeasure g (R j)) atTop (𝓝 (∫ x, f x ∂μ))) :
    IsTwoPointTangent β μ := by
  obtain ⟨hp, hχ⟩ := hg.positive_cube_mass hβ
  exact ⟨g, R, hg, hp, fun j => hχ (R j), hR, hlim⟩

/-- The pair numerator stays nonnegative when labelled ferromagnetic bonds share
endpoints, as happens after folding a site mirror. -/
theorem finite_pair_bond_sum_nonneg {V E : Type*} [Fintype V] [DecidableEq V]
    (K : Finset E) (edge : E → V × V) (J : E → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (a b : V) :
    0 ≤ ∑ σ : V → Bool, (value (σ a) * value (σ b)) *
      Real.exp (∑ e ∈ K, J e * (value (σ (edge e).1) * value (σ (edge e).2))) :=
  gibbs_monomial_nonneg K J hJ
    _ (fun e => (site_monomial (edge e).1).mul (site_monomial (edge e).2))
    _ ((site_monomial a).mul (site_monomial b))

end IsingScaling
end
end

/-! Source 15 · MathlibProbe.IsingFreePairLimit. -/
section
/-! A two-insertion correlation in a translated box is squeezed between
rooted correlations in smaller and larger centered boxes. -/
noncomputable section
open Finset Filter MeasureTheory
open scoped Topology
namespace IsingScaling

private lemma sum_restrict_spin {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V]
    [DecidableEq W] (e : V ↪ W) :
    ∃ c : ℝ, 0 < c ∧ ∀ f : (V → Bool) → ℝ,
      (∑ σ : W → Bool, f (σ ∘ e)) = c * ∑ τ : V → Bool, f τ := by
  classical
  let D := {w : W // w ∉ Set.range e}
  let e' : V ⊕ D ≃ W :=
    (Equiv.sumCongr (Equiv.ofInjective e e.injective) (Equiv.refl D)).trans
      (Equiv.Set.sumCompl (Set.range e))
  let E : (W → Bool) ≃ ((V → Bool) × (D → Bool)) :=
    (e'.symm.arrowCongr (Equiv.refl Bool)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  let : Fintype D := Fintype.ofFinite _
  refine ⟨Fintype.card (D → Bool), by exact_mod_cast Fintype.card_pos, ?_⟩
  intro f
  have he (σ : W → Bool) : (E σ).1 = σ ∘ e := rfl
  calc
    _ = ∑ σ : W → Bool, (fun k : (V → Bool) × (D → Bool) => f k.1) (E σ) := rfl
    _ = ∑ k : (V → Bool) × (D → Bool), f k.1 :=
      Equiv.sum_comp E (fun k : (V → Bool) × (D → Bool) => f k.1)
    _ = _ := by simp [Fintype.sum_prod_type, nsmul_eq_mul, Finset.mul_sum]

private def boxBonds (L : ℕ) : Finset (BoxSite L × BoxSite L) :=
  Finset.univ.filter fun e => latticeDistance e.1 e.2 = 1

private lemma cubeWeight_eq (β L) (σ : Spin L) :
    bondWeight (boxBonds L) (fun _ => β/2) σ = gibbsWeight β L σ := by
  unfold bondWeight gibbsWeight interaction boxBonds bondScore
  apply congrArg Real.exp
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  rw [← mul_div_assoc, ← div_mul_eq_mul_div]
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro y _
  split <;> simp_all

private lemma boxCorrelation_graphPair (β L) (x y : BoxSite L) :
    boxCorrelation β L x y = graphPair (boxBonds L) (fun _ => β/2) (x,y) := by
  unfold boxCorrelation graphPair
  simp only [cubeWeight_eq, bondScore, mul_assoc]

private lemma boxCorrelation_embed {L N : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    (e : BoxSite L ↪ BoxSite N)
    (hd : ∀ x y, latticeDistance (e x) (e y) = latticeDistance x y)
    (x y : BoxSite L) :
    boxCorrelation β L x y ≤ boxCorrelation β N (e x) (e y) := by
  classical
  let emb := e.prodMap e
  let K := (boxBonds L).map emb
  let J (_ : BoxSite N × BoxSite N) : ℝ := β/2
  let p := (e x, e y)
  have hk : K ⊆ boxBonds N := by
    intro q hq
    obtain ⟨q', hq', rfl⟩ := Finset.mem_map.mp hq
    exact Finset.mem_filter.mpr ⟨mem_univ _, (hd q'.1 q'.2).trans (mem_filter.mp hq').2⟩
  have hw (σ : Spin N) : bondWeight K J σ = gibbsWeight β L (σ ∘ e) := by
    rw [← cubeWeight_eq]
    unfold bondWeight
    rw [show K = (boxBonds L).map emb from rfl, Finset.sum_map]
    rfl
  have hcalc : graphPair K J p = boxCorrelation β L x y := by
    obtain ⟨C,hC,heq⟩ := sum_restrict_spin e
    unfold graphPair boxCorrelation
    simp only [hw]
    have h1 := heq (fun τ => gibbsWeight β L τ * value (τ x) * value (τ y))
    simp only [Function.comp_apply] at h1
    have h2 := heq (gibbsWeight β L)
    rw [h2]
    change (∑ σ, gibbsWeight β L (σ ∘ e) * (value (σ (e x)) * value (σ (e y)))) / _ = _
    simp_rw [← mul_assoc]
    rw [h1]
    field_simp
  rw [← hcalc, boxCorrelation_graphPair]
  exact graphPair_mono hk J (fun _ => by dsimp [J]; positivity) p

private def shiftCube (L N d : ℕ) (a : Site) (ha : ∀ i, (a i).natAbs ≤ d)
    (hLN : L+d ≤ N) : BoxSite L ↪ BoxSite N where
  toFun w := ⟨w.val + a, by
    have hw := w.property
    simp only [cube, Fintype.mem_piFinset, Finset.mem_Icc] at hw ⊢
    intro i
    change -(N:ℤ) ≤ w.val i + a i ∧ w.val i + a i ≤ N
    have hh := hw i
    have ha' := ha i
    omega⟩
  inj' := by
    intro u v huv
    apply Subtype.ext
    exact add_right_cancel (congrArg Subtype.val huv)

private theorem shiftCube_distance {L N d : ℕ} (a : Site) (ha : ∀ i, (a i).natAbs ≤ d)
    (hLN : L+d ≤ N) (u v : BoxSite L) :
    latticeDistance (shiftCube L N d a ha hLN u) (shiftCube L N d a ha hLN v) =
      latticeDistance u v := by
  unfold latticeDistance
  apply sum_congr rfl
  intro i _
  change (u.val i + a i - (v.val i + a i)).natAbs = _
  rw [add_sub_add_right_eq_sub]

private theorem shiftCube_val {L N d : ℕ} {a : Site} {ha : ∀ i, (a i).natAbs ≤ d}
    {hLN : L+d ≤ N} (u : BoxSite L) :
    ((shiftCube L N d a ha hLN) u).val = u.val + a := rfl

private theorem cube_eventually (x : Site) : ∀ᶠ L : ℕ in atTop, x ∈ cube L := by
  filter_upwards [eventually_ge_atTop (∑ i, (x i).natAbs)] with L hL
  simp only [cube, Fintype.mem_piFinset, Finset.mem_Icc]
  intro i
  have hi : (x i).natAbs ≤ ∑ j, (x j).natAbs :=
    Finset.single_le_sum (f := fun j => (x j).natAbs) (fun j _ => Nat.zero_le _) (mem_univ i)
  omega

private theorem freePair_comm (β L) (x y : Site) : freePair β L x y = freePair β L y x := by
  unfold freePair
  congr 1
  exact sum_congr rfl fun _ _ => mul_right_comm ..

/-- Every rooted thermodynamic two-point limit of the ferromagnetic nearest-
neighbour model is also the translation-invariant two-insertion limit of the
same finite Gibbs measures. -/
theorem IsFreeTwoPoint.stationary_pair_limit {β g} (hg : IsFreeTwoPoint β g) (hβ : 0 ≤ β) :
    IsFreePairLimit β (fun x y => g (x-y)) := by
  have h (x y : Site) : Tendsto (fun L : ℕ => freePair β L x y) atTop (𝓝 (g (y-x))) := by
    let d := ∑ i, (x i).natAbs
    have hx (i) : (x i).natAbs ≤ d :=
      Finset.single_le_sum (f := fun j => (x j).natAbs) (fun j _ => Nat.zero_le _) (mem_univ i)
    have hmx (i) : ((-x) i).natAbs ≤ d := by simpa using hx i
    have hm := (hg (y-x)).comp (Filter.tendsto_sub_atTop_nat d)
    have hp := (Filter.tendsto_add_atTop_iff_nat d).mpr (hg (y-x))
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hm hp
    · filter_upwards [eventually_ge_atTop d, (Filter.tendsto_sub_atTop_nat d).eventually
        (cube_eventually (y-x))] with L hL hxy
      have h0 : (0 : Site) ∈ cube (L-d) := by simp [cube, Fintype.mem_piFinset]
      let x0 : BoxSite (L-d) := ⟨0,h0⟩
      let x1 : BoxSite (L-d) := ⟨y-x,hxy⟩
      have hs := boxCorrelation_embed hβ (shiftCube (L-d) L d x hx (by omega))
        (shiftCube_distance x hx _) x0 x1
      change freeTwoPoint β (L-d) (y-x) ≤ freePair β L x y
      simpa only [boxCorrelation_eq_freePair, x0, x1, shiftCube_val,
        zero_add, sub_add_cancel, freePair_origin] using hs
    · filter_upwards [cube_eventually x, cube_eventually y] with L hxL hyL
      let x0 : BoxSite L := ⟨x,hxL⟩
      let x1 : BoxSite L := ⟨y,hyL⟩
      have hs := boxCorrelation_embed hβ (shiftCube L (L+d) d (-x) hmx le_rfl)
        (shiftCube_distance (-x) hmx _) x0 x1
      change freePair β L x y ≤ freeTwoPoint β (L+d) (y-x)
      simpa only [boxCorrelation_eq_freePair, x0, x1, shiftCube_val,
        add_neg_cancel, ← sub_eq_add_neg, sub_self, freePair_origin] using hs
  intro x y
  simpa only [freePair_comm β _ y x] using h y x



private lemma monotone_rooted_box {β : ℝ} (hβ : 0 ≤ β) (x : Site) :
    Monotone (fun L : ℕ => freeTwoPoint β L x) := by
  intro L N hLN
  by_cases hL : x ∈ cube L
  · have h0 : (0 : Site) ∈ cube L := by simp [cube, Fintype.mem_piFinset]
    let s : BoxSite L := ⟨0,h0⟩
    let t : BoxSite L := ⟨x,hL⟩
    have hs := boxCorrelation_embed hβ (shiftCube L N 0 0 (by simp) (by omega))
      (shiftCube_distance 0 _ _) s t
    simpa only [boxCorrelation_eq_freePair, s, t, shiftCube_val,
      add_zero, freePair_origin] using hs
  · have hz : freeTwoPoint β L x = 0 := by simp [freeTwoPoint, occupation, hL]
    change freeTwoPoint β L x ≤ freeTwoPoint β N x
    rw [hz]
    exact freeTwoPoint_nonneg hβ _ _

/-- The canonical free-boundary thermodynamic two-point function. -/
def thermodynamicTwoPoint (β : ℝ) (x : Site) : ℝ := ⨆ L : ℕ, freeTwoPoint β L x

theorem thermodynamicTwoPoint_isLimit {β : ℝ} (hβ : 0 ≤ β) :
    IsFreeTwoPoint β (thermodynamicTwoPoint β) := by
  intro x
  apply tendsto_atTop_ciSup (monotone_rooted_box hβ x)
  refine ⟨1, ?_⟩
  rintro z ⟨L,rfl⟩
  exact (le_abs_self _).trans (abs_freePair_le_one β L 0 x)

theorem thermodynamicTwoPoint_stationary {β : ℝ} (hβ : 0 ≤ β) :
    IsFreePairLimit β (fun x y => thermodynamicTwoPoint β (x-y)) :=
  (thermodynamicTwoPoint_isLimit hβ).stationary_pair_limit hβ

theorem IsFreeTwoPoint.eq_thermodynamic {β g} (hg : IsFreeTwoPoint β g) (hβ : 0 ≤ β) :
    g = thermodynamicTwoPoint β :=
  funext fun x => tendsto_nhds_unique (hg x) (thermodynamicTwoPoint_isLimit hβ x)

/-- The susceptibility-normalized tangent uses exactly the physical g
whose time spectra are constructed below. -/
theorem IsTwoPointTangent.realizes_thermodynamic {β : ℝ} {μ : Measure Space}
    (hμ : IsTwoPointTangent β μ) (hβ : 0 ≤ β) :
    ∃ R : ℕ → ℕ, Tendsto R atTop atTop ∧
      ∀ f : CompactlySupportedContinuousMap Space ℝ,
        Tendsto (fun j => ∫ x, f x ∂twoPointMeasure (thermodynamicTwoPoint β) (R j))
          atTop (𝓝 (∫ x, f x ∂μ)) := by
  obtain ⟨g,R,hg,_,_,hr,hlim⟩ := hμ.realizes
  rw [hg.eq_thermodynamic hβ] at hlim
  exact ⟨R, hr, hlim⟩

/-- Positive face-diagonal spectral measure for the original thermodynamic
two-point function for every finite real packet. -/
theorem thermodynamic_diagonal_packet_spectrum {β : ℝ} (hβ : 0 ≤ β) {ι : Type} [Fintype ι]
    (c : ι → ℝ) (x y : ι → ℤ) :
    ∃ μ : FiniteMeasure Packet.UnitInterval, ∀ n,
      (∫ t, (t:ℝ)^n ∂(μ : Measure Packet.UnitInterval)) =
      evenPacket c (fun m i j =>
        thermodynamicTwoPoint β ![x i-x j+(m:ℤ), x i-x j-(m:ℤ), y i-y j]) n :=
  Packet.diagonal_evenPacket_spectrum (thermodynamicTwoPoint_stationary hβ) c x y



inductive PacketNormal | axis | faceDiagonal

def PacketNormal.displacement (d : PacketNormal) (m : ℕ) (x y : ℤ) : Site :=
  match d with
  | .axis => ![(m:ℤ), x, y]
  | .faceDiagonal => ![x+(m:ℤ), x-(m:ℤ), y]

/-- The three coordinate normals and six unoriented face diagonals are the
signed-coordinate-permutation orbits of the displayed two displacements.
This original-lattice result includes their physical mesh factors. -/
theorem thermodynamic_packet_spectrum {β : ℝ} (hβ : 0 ≤ β)
    (d : PacketNormal) (p : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool)
    {ι : Type} [Fintype ι] (c : ι → ℝ) (x y : ι → ℤ) :
    ∃ μ : FiniteMeasure Packet.UnitInterval, ∀ n,
      (∫ t, (t:ℝ)^n ∂(μ : Measure Packet.UnitInterval)) =
      evenPacket c (fun m i j => thermodynamicTwoPoint β
        (signedPerm p s (d.displacement m (x i - x j) (y i - y j)))) n := by
  simp only [freeLimit_signedPerm (thermodynamicTwoPoint_isLimit hβ)]
  cases d with
  | axis => exact Packet.axis_evenPacket_spectrum (thermodynamicTwoPoint_stationary hβ) c x y
  | faceDiagonal => exact thermodynamic_diagonal_packet_spectrum hβ c x y



end IsingScaling
end
end

/-! Source 16 · MathlibProbe.TwoPointAngularRotation. -/
section
/-! Desmoothing and the Euclidean and Fourier steps in §§12.3–12.4.
The analytic extension of each angular average is an explicit input. -/

open Filter MeasureTheory
open scoped Topology Real FourierTransform SchwartzMap

noncomputable section
namespace IsingRotation

abbrev Space3 := EuclideanSpace ℝ (Fin 3)

def xyz (x y z : ℝ) : Space3 := WithLp.toLp 2 ![x, y, z]

theorem continuous_xyz {X : Type*} [TopologicalSpace X] {a b c : X → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) :
    Continuous (fun t ↦ xyz (a t) (b t) (c t)) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact ha
  · exact hb
  · exact hc

theorem xyz_nonzero {x y z : ℝ} (hz : z ≠ 0) : xyz x y z ≠ 0 := by
  intro h
  exact hz (congrArg (fun v : Space3 ↦ v 2) h)

def circleValue (C : Space3 → ℝ) (z r θ : ℝ) : ℝ :=
  C (xyz (r * Real.cos θ) (r * Real.sin θ) z)

/-- Standardized log-radius smoothing. Take ν to be standard normal for AS-5. -/
def logAverage (ν : Measure ℝ) (C : Space3 → ℝ) (z a θ : ℝ) (n : ℕ) : ℝ :=
  ∫ u, circleValue C z (Real.exp (a + (1 / ((n : ℝ) + 1)) * u)) θ ∂ν

private theorem logAverage_tendsto (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (C : Space3 → ℝ) (hc : ContinuousOn C {0}ᶜ) (z a θ : ℝ) (hz : z ≠ 0)
    (B : ℝ) (hb : ∀ x y, ‖C (xyz x y z)‖ ≤ B) :
    Tendsto (logAverage ν C z a θ) atTop (𝓝 (circleValue C z (Real.exp a) θ)) := by
  have hcirc : Continuous (circleValue C z · θ) := by
    apply hc.comp_continuous (continuous_xyz (continuous_id.mul continuous_const)
      (continuous_id.mul continuous_const) continuous_const)
    intro r
    exact xyz_nonzero hz
  have h := tendsto_integral_of_dominated_convergence (μ := ν)
    (F := fun n (u : ℝ) ↦ circleValue C z (Real.exp (a + (1 / ((n : ℝ) + 1)) * u)) θ)
    (f := fun _ ↦ circleValue C z (Real.exp a) θ) (fun _ ↦ B)
    (fun n ↦ (hcirc.comp (Real.continuous_exp.comp
      (continuous_const.add (continuous_const.mul continuous_id)))).aestronglyMeasurable)
    (integrable_const _) (fun n ↦ Filter.Eventually.of_forall (fun _ ↦ hb _ _)) (by
      refine Filter.Eventually.of_forall fun u ↦ ?_
      have ht := tendsto_one_div_add_atTop_nhds_zero_nat.mul_const u
      have hs : Tendsto (fun n : ℕ ↦ a + (1 / ((n : ℝ) + 1)) * u) atTop (𝓝 a) := by
        simpa using ht.const_add a
      exact hcirc.continuousAt.tendsto.comp (Real.continuous_exp.continuousAt.tendsto.comp hs))
  change Tendsto (fun n : ℕ ↦ ∫ u, circleValue C z (Real.exp (a + (1 / ((n : ℝ) + 1)) * u)) θ ∂ν) atTop _
  simpa only [integral_const, probReal_univ, one_smul] using h

/-- Complex angular continuation, growth and period imply pointwise constancy
after removing the log-radius smoothing. No all-scale power-law hypothesis. -/
theorem circleValue_eq_of_angularExtensions (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (C : Space3 → ℝ) (hc : ContinuousOn C {0}ᶜ)
    (hbound : ∀ z : ℝ, z ≠ 0 → ∃ B : ℝ, ∀ x y, ‖C (xyz x y z)‖ ≤ B)
    (hext : ∀ z : ℝ, z ≠ 0 → ∀ a : ℝ, ∀ n : ℕ, ∃ F : ℂ → ℂ,
      Differentiable ℂ F ∧ Function.Periodic F ((Real.pi / 2 : ℝ) : ℂ) ∧
      (∃ B : ℝ, 0 ≤ B ∧ ∀ w, ‖F w‖ ≤ B * Real.exp (2 * |w.im|)) ∧
      ∀ θ : ℝ, F θ = (logAverage ν C z a θ n : ℂ))
    {z r : ℝ} (hz : z ≠ 0) (hr : 0 < r) (θ : ℝ) :
    circleValue C z r θ = circleValue C z r 0 := by
  obtain ⟨B, hb⟩ := hbound z hz
  have heq : logAverage ν C z (Real.log r) θ = logAverage ν C z (Real.log r) 0 := by
    funext n
    obtain ⟨F, hF, hp, ⟨b, hb0, hG⟩, hreal⟩ := hext z hz _ n
    apply Complex.ofReal_injective
    rw [← hreal θ, ← hreal 0]
    exact angularEntire_constant F hF hp b hb0 hG _ _
  have h1 := logAverage_tendsto ν C hc z (Real.log r) θ hz B hb
  have h2 := logAverage_tendsto ν C hc z (Real.log r) 0 hz B hb
  rw [heq] at h1
  simpa [Real.exp_log hr] using tendsto_nhds_unique h1 h2

private theorem collapse_plane (C : Space3 → ℝ) (hc : ContinuousOn C {0}ᶜ)
    (hθ : ∀ z : ℝ, z ≠ 0 → ∀ r : ℝ, 0 < r → ∀ θ, circleValue C z r θ = circleValue C z r 0)
    (x y z : ℝ) : C (xyz x y z) = C (xyz ‖(⟨x,y⟩ : ℂ)‖ 0 z) := by
  let w : ℂ := ⟨x,y⟩
  by_cases hw : w = 0
  · have hx : x = 0 := congrArg Complex.re hw
    have hy : y = 0 := congrArg Complex.im hw
    change C (xyz x y z) = C (xyz ‖w‖ 0 z)
    rw [hw, norm_zero, hx, hy]
  have heq : ∀ b : ℝ, b ≠ 0 → C (xyz x y b) = C (xyz ‖w‖ 0 b) := by
    intro b hb
    simpa [circleValue, Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg, w] using
      hθ b hb ‖w‖ (norm_pos_iff.mpr hw) w.arg
  by_cases hz : z ≠ 0
  · exact heq z hz
  have hxy : xyz x y z ≠ 0 := by
    intro h
    apply hw
    exact Complex.ext (congrArg (fun v : Space3 ↦ v 0) h) (congrArg (fun v : Space3 ↦ v 1) h)
  have hr : xyz ‖w‖ 0 z ≠ 0 := by
    intro h
    exact hw (norm_eq_zero.mp (congrArg (fun v : Space3 ↦ v 0) h))
  have hz0 := not_ne_iff.mp hz
  subst z
  have cont (u v : ℝ) (huv : xyz u v 0 ≠ 0) : ContinuousAt (fun t ↦ C (xyz u v t)) 0 :=
    (hc.continuousAt (isOpen_compl_singleton.mem_nhds huv)).comp
      (continuous_xyz continuous_const continuous_const continuous_id).continuousAt
  have h1 := (cont x y hxy).tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat
  have h2 := (cont ‖w‖ 0 hr).tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat
  apply tendsto_nhds_unique _ h2
  exact h1.congr (fun n ↦ heq _ (by positivity : 0 < 1 / ((n : ℝ) + 1)).ne')

/-- A single coordinate-plane circle result off the spectator zero plane,
continuity away from the origin, and the cyclic lattice permutation suffice. -/
theorem radial_of_circles (C : Space3 → ℝ) (hc : ContinuousOn C {0}ᶜ)
    (hcycle : ∀ x y z, C (xyz x y z) = C (xyz z x y))
    (hθ : ∀ z : ℝ, z ≠ 0 → ∀ r : ℝ, 0 < r → ∀ θ, circleValue C z r θ = circleValue C z r 0)
    (p : Space3) : C p = C (xyz ‖p‖ 0 0) := by
  have hrep : p = xyz (p 0) (p 1) (p 2) := by ext i; fin_cases i <;> rfl
  let w : ℂ := ⟨p 0,p 1⟩
  let v : ℂ := ⟨p 2,‖w‖⟩
  have hv : ‖v‖ = ‖p‖ := by
    have hv2 := Complex.sq_norm v
    have hw2 := Complex.sq_norm w
    have hp2 := EuclideanSpace.real_norm_sq_eq p
    simp [Fin.sum_univ_three] at hp2
    simp only [Complex.normSq_apply, v, w] at hv2 hw2
    nlinarith [norm_nonneg v, norm_nonneg p, sq_nonneg (‖v‖ - ‖p‖)]
  calc C p = C (xyz (p 0) (p 1) (p 2)) := congrArg C hrep
       _ = C (xyz ‖w‖ 0 (p 2)) := collapse_plane C hc hθ _ _ _
       _ = C (xyz (p 2) ‖w‖ 0) := hcycle _ _ _
       _ = C (xyz ‖v‖ 0 0) := collapse_plane C hc hθ _ _ _
       _ = C (xyz ‖p‖ 0 0) := by rw [hv]

theorem orthogonal_of_radial (C : Space3 → ℝ)
    (h : ∀ p : Space3, C p = C (xyz ‖p‖ 0 0))
    (O : Space3 ≃ₗᵢ[ℝ] Space3) (p : Space3) : C (O p) = C p := by
  rw [h (O p), h p, O.norm_map]

/-- Fourier density identification in the Fourier convention of mathlib.
This permits an arbitrary contact in the spatial measure. -/
def HasTwoPointFourierDensity (μ : Measure Space3) (C : Space3 → ℝ) : Prop :=
  ∀ f : 𝓢(Space3, ℂ), (∫ x, (𝓕 f) x ∂μ) = ∫ p, (C p : ℂ) * f p

/-- Inverting a radial Fourier density preserves every spatial Schwartz test. -/
theorem schwartz_integral_rotation_of_fourierDensity
    {μ : Measure Space3} {C : Space3 → ℝ} (hμ : HasTwoPointFourierDensity μ C)
    (O : Space3 ≃ₗᵢ[ℝ] Space3) (hinv : ∀ p : Space3, C (O p) = C p)
    (φ : 𝓢(Space3, ℂ)) : (∫ x, φ (O x) ∂μ) = ∫ x, φ x ∂μ := by
  let f := 𝓕⁻ φ
  let fO := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ O.toContinuousLinearEquiv f
  have hφ : 𝓕 f = φ := by simp [f]
  have hcomp (x : Space3) : (𝓕 fO) x = φ (O x) := by
    rw [← hφ]
    exact Real.fourier_comp_linearIsometry O (f : Space3 → ℂ) x
  calc
    _ = ∫ x, (𝓕 fO) x ∂μ := by simp only [hcomp]
    _ = ∫ p, (C p : ℂ) * fO p := hμ fO
    _ = ∫ p, (C (O p) : ℂ) * f (O p) := by simp only [hinv]; rfl
    _ = ∫ p, (C p : ℂ) * f p :=
      O.measurePreserving.integral_comp O.toHomeomorph.measurableEmbedding (fun p : Space3 ↦ (C p : ℂ) * f p)
    _ = ∫ x, φ x ∂μ := by rw [← hμ f, hφ]

end IsingRotation
end
end

/-! Source 17 · MathlibProbe.IsingOffOriginPackets. -/
section
/-! Annular convergence of the lattice two-point function supplies the
positive-time convergence used by the packet spectral construction. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology NNReal
namespace IsingScaling.Packet
open IsingRotation

def normalization (g : Site → ℝ) (R : ℕ) : ℝ := (R:ℝ)^3 / susceptibility g R

def OffOriginLimit (g : Site → ℝ) (R : ℕ → ℕ) (f : Space → ℝ) : Prop :=
  ∀ v : Space, v ≠ 0 → ∀ q : ℕ → Site,
    Tendsto (fun n => scaledSite (R n) (q n)) atTop (𝓝 v) →
    Tendsto (fun n => normalization g (R n) * g (q n)) atTop (𝓝 (f v))

/-- Signed cubic permutations on the physical displacement variable. -/
def CubicKernel (g : Site → ℝ) : Prop :=
  ∀ (p : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) (x : Site), g (signedPerm p s x) = g x

/-- Discrete data on the sequence defining the actual cube normalization.
The fixed microscopic inward offset accommodates finite supported spin
marks. A single-site mark uses zero delay. -/
structure NormalizedPacketSource (g : Site → ℝ) (R : ℕ → ℕ) (delay : ℕ := 0) : Prop where
  moments : HasDelayedGridPacketMoments g delay
  cubic : CubicKernel g
  cube_pos : ∀ n, 0 < susceptibility g (R n)

theorem normalizedPacketSource_of_free {β : ℝ} {g : Site → ℝ}
    (hβ : 0 ≤ β) (hg : IsFreeTwoPoint β g) (R : ℕ → ℕ) : NormalizedPacketSource g R :=
  ⟨gridPacketMoments_of_freePair (hg.stationary_pair_limit hβ), freeLimit_signedPerm hg,
    fun n => (hg.positive_cube_mass hβ).2 (R n)⟩

/-- Displacements along the two reflected lattice geometries in units of
two layers. The diagonal parametrization keeps the actual Euclidean
length of (1,-1,0), rather than replacing it by the unit normal. -/
def packetVector (diagonal : Bool) (t x y : ℝ) : Space :=
  match diagonal with
  | true => xyz (x+2*t) (x-2*t) y
  | false => xyz (2*t) x y

def packetSite (diagonal : Bool) (k : ℕ) (x y : ℤ) : Site :=
  match diagonal with
  | true => ![x+(2*k:ℕ), x-(2*k:ℕ), y]
  | false => ![(2*k:ℕ), x, y]

def roundPoint (r : ℕ) (x : ℝ) : ℤ :=
  (⌊max x 0 * r⌋₊ : ℤ) - (⌊max (-x) 0 * r⌋₊ : ℤ)

private theorem roundPoint_tendsto {R : ℕ → ℕ} (hR : Tendsto R atTop atTop) (x : ℝ) :
    Tendsto (fun n => (roundPoint (R n) x : ℝ)/(R n:ℝ)) atTop (𝓝 x) := by
  have hp (a : ℝ) (ha : 0 ≤ a) := (tendsto_nat_floor_mul_div_atTop ha).comp
    (tendsto_natCast_atTop_atTop.comp hR)
  have hh := (hp _ (le_max_right x 0)).sub (hp _ (le_max_right (-x) 0))
  have he : max x 0 - max (-x) 0 = x := by
    cases le_total x 0 with
    | inl h => simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
    | inr h => simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
  simpa only [roundPoint, Int.cast_sub, Int.cast_natCast, sub_div, Function.comp_apply, he] using hh

theorem packetVector_ne (d : Bool) {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    packetVector d t x y ≠ 0 := by
  intro h
  have h0 := congrArg (fun v : Space => v 0) h
  have h1 := congrArg (fun v : Space => v 1) h
  cases d
  · change 2*t = 0 at h0
    linarith
  · change x+2*t = 0 at h0
    change x-2*t = 0 at h1
    linarith

theorem delayed_packetSite_tendsto {R : ℕ → ℕ} (hR : Tendsto R atTop atTop)
    (d : Bool) {t : ℝ} (ht : 0 < t) (x₁ x₂ y₁ y₂ : ℝ) (delay : ℕ) :
    Tendsto (fun n => scaledSite (R n) (packetSite d (⌊t*R n⌋₊+delay)
      (roundPoint (R n) x₁-roundPoint (R n) x₂) (roundPoint (R n) y₁-roundPoint (R n) y₂)))
      atTop (𝓝 (packetVector d t (x₁-x₂) (y₁-y₂))) := by
  have hT₀ := (tendsto_nat_floor_mul_div_atTop ht.le).comp (tendsto_natCast_atTop_atTop.comp hR)
  have hd := (tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp hR)).const_mul (delay:ℝ)
  have hT : Tendsto (fun n => ((⌊t*R n⌋₊+delay:ℕ):ℝ)/(R n:ℝ)) atTop (𝓝 t) := by
    simpa only [Nat.cast_add,add_div,div_eq_mul_inv,add_mul,mul_zero,add_zero,Function.comp_apply] using hT₀.add hd
  have h2 := hT.const_mul (2:ℝ)
  have hx := (roundPoint_tendsto hR x₁).sub (roundPoint_tendsto hR x₂)
  have hy := (roundPoint_tendsto hR y₁).sub (roundPoint_tendsto hR y₂)
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).continuousAt.tendsto.comp
  apply tendsto_pi_nhds.mpr
  intro i
  cases d <;> fin_cases i
  · simpa [packetSite,packetVector,xyz,Function.comp_def,mul_div_assoc] using h2
  · simpa [packetSite,packetVector,xyz,sub_div] using hx
  · simpa [packetSite,packetVector,xyz,sub_div] using hy
  · simpa [packetSite,packetVector,xyz,sub_div,add_div,Function.comp_def,mul_div_assoc] using hx.add h2
  · simpa [packetSite,packetVector,xyz,sub_div,Function.comp_def,mul_div_assoc] using hx.sub h2
  · simpa [packetSite,packetVector,xyz,sub_div] using hy

theorem packetSite_tendsto {R : ℕ → ℕ} (hR : Tendsto R atTop atTop)
    (d : Bool) {t : ℝ} (ht : 0 < t) (x₁ x₂ y₁ y₂ : ℝ) :
    Tendsto (fun n => scaledSite (R n) (packetSite d ⌊t*R n⌋₊
      (roundPoint (R n) x₁-roundPoint (R n) x₂) (roundPoint (R n) y₁-roundPoint (R n) y₂)))
      atTop (𝓝 (packetVector d t (x₁-x₂) (y₁-y₂))) :=
  delayed_packetSite_tendsto hR d ht x₁ x₂ y₁ y₂ 0

def finiteTimePacket {ι : Type} [Fintype ι] (f : Space → ℝ) (d : Bool)
    (c x y : ι → ℝ) (t : ℝ) : ℝ :=
  ∑ i, ∑ j, c i * c j * f (packetVector d t (x i-x j) (y i-y j))

/-- Every fixed finite real packet in a locally uniform off-origin spatial
limit has a positive energy measure on positive normal times. No spectral
representation, scale ratio, or zero-time bound is an input. -/
theorem finiteTimePacket_laplace_of_moments {g : Site → ℝ} {R : ℕ → ℕ} {delay : ℕ}
    (hmom : HasDelayedGridPacketMoments g delay) (hχ : ∀ n, 0 < susceptibility g (R n)) (hR : Tendsto R atTop atTop) {f : Space → ℝ}
    (hf : ContinuousOn f {0}ᶜ) (hsp : OffOriginLimit g R f) (d : Bool)
    {ι : Type} [Fintype ι] (c x y : ι → ℝ) :
    ∃ ρ : Measure ℝ≥0, ∀ t : ℝ, 0 < t →
      Integrable (fun E : ℝ≥0 => Real.exp (-t*(E:ℝ))) ρ ∧
      (∫ E : ℝ≥0, Real.exp (-t*(E:ℝ)) ∂ρ) = finiteTimePacket f d c x y t := by
  let A (n : ℕ) := normalization g (R n)
  have hA (n) : 0 ≤ A n := div_nonneg (by positivity) (hχ n).le
  let Cn (n : ℕ) (i : ι) := Real.sqrt (A n) * c i
  let X (n : ℕ) (i : ι) := roundPoint (R n) (x i)
  let Y (n : ℕ) (i : ι) := roundPoint (R n) (y i)
  apply scaled_packet_laplace_of_moments hmom d (fun _ => ι) Cn X Y R hR
    (finiteTimePacket f d c x y)
  · apply continuousOn_finset_sum
    intro i _
    apply continuousOn_finset_sum
    intro j _
    apply continuousOn_const.mul
    apply hf.comp _ (fun t ht => packetVector_ne d ht _ _)
    cases d <;> apply Continuous.continuousOn <;> apply continuous_xyz <;> fun_prop
  · intro t ht
    have hk (n : ℕ) : gridPacket d g (Cn n) (X n) (Y n) (⌊t*R n⌋₊+delay) =
        ∑ i, ∑ j, (c i*c j) * (A n*g
          (packetSite d (⌊t*R n⌋₊+delay) (X n i-X n j) (Y n i-Y n j))) := by
      have hw (i j : ι) (v : Site) : Cn n i * Cn n j * g v =
          c i*c j*(A n*g v) := by
        calc _ = c i*c j*((Real.sqrt (A n))^2*g v) := by dsimp [Cn]; ring
             _ = _ := by rw [Real.sq_sqrt (hA n)]
      cases d <;> apply Finset.sum_congr rfl <;> intro i _ <;> apply Finset.sum_congr rfl <;>
        intro j _ <;> exact hw i j _
    simp_rw [hk]
    apply tendsto_finset_sum
    intro i _
    apply tendsto_finset_sum
    intro j _
    exact (hsp _ (packetVector_ne d ht _ _) _ (delayed_packetSite_tendsto hR d ht _ _ _ _ delay)).const_mul _

theorem finiteTimePacket_laplace {β : ℝ} {g : Site → ℝ} (hβ : 0 ≤ β)
    (hg₀ : IsFreeTwoPoint β g)
    {R : ℕ → ℕ} (hR : Tendsto R atTop atTop) {f : Space → ℝ}
    (hf : ContinuousOn f {0}ᶜ) (hsp : OffOriginLimit g R f) (d : Bool)
    {ι : Type} [Fintype ι] (c x y : ι → ℝ) :
    ∃ ρ : Measure ℝ≥0, ∀ t : ℝ, 0 < t →
      Integrable (fun E : ℝ≥0 => Real.exp (-t*(E:ℝ))) ρ ∧
      (∫ E : ℝ≥0, Real.exp (-t*(E:ℝ)) ∂ρ) = finiteTimePacket f d c x y t :=
  finiteTimePacket_laplace_of_moments (gridPacketMoments_of_freePair (hg₀.stationary_pair_limit hβ))
    (fun n => (hg₀.positive_cube_mass hβ).2 (R n)) hR hf hsp d c x y

end IsingScaling.Packet
end
end

/-! Source 18 · MathlibProbe.SpatialEnvelopeDoubling. -/
section
/-!
# Susceptibility bound for a scalar pair function on the cubic lattice

Let g be a nonnegative even stationary covariance with g(0) = 1 and g ≤ 1.
Write U(r) for its supremum outside the open cube of radius r. Assume the
local oscillation estimate (4.2) above an integer threshold r₀. Choose an
integer M ≥ 80 so large that 4 C D³ ≤ M. At scale r put m = ⌊r/M⌋ and
S = Λ_m. For p,q in S, (4.2) applies to the displacement p-q, of size at
most 2m. Stationary covariance positivity, tested on the difference of two
translated block sums, gives

  ∑_{p,q ∈ S} g(x + p - q) ≤ ∑_{p,q ∈ S} g(p - q) ≤ |S| χ_r.

The second inequality follows by summing each row over its distinct
displacements, all in Λ_r. Averaging (4.2) over p,q therefore bounds
U(r) by χ_r/|S| + (2C/M) U(⌊r/D⌋). Use r+1 as the scale factor:
|S| ≥ (m+1)³, r+1 ≤ M(m+1) and r+1 ≤ D(⌊r/D⌋+1). Since χ is
nondecreasing, strong induction absorbs the second coefficient, at most
1/2. Boundedness of g and χ ≥ g(0) handle every initial radius. This
argument uses no doubling or decay assumption on χ.
-/

noncomputable section
open Finset
open scoped BigOperators

namespace IsingScaling.SpatialEnvelope

/-- The boundary of the radius-r cube is included in the supremum. -/
def outside (r : ℕ) (x : Site) : Prop := ∃ i, r ≤ (x i).natAbs

/-- Adjoining zero makes the supremum nonempty and preserves its value for
a nonnegative kernel. -/
def tail (g : Site → ℝ) (r : ℕ) : ℝ :=
  sSup (insert 0 (g '' {x | outside r x}))

private theorem bounded_tailSet {g : Site → ℝ} (hg : ∀ x, g x ≤ 1) (r : ℕ) :
    BddAbove (insert 0 (g '' {x | outside r x})) := by
  refine ⟨1, ?_⟩
  intro y hy
  rcases hy with h | ⟨x, _, rfl⟩
  · simp [h]
  · exact hg x

theorem tail_nonneg {g : Site → ℝ} (hg : ∀ x, g x ≤ 1) (r : ℕ) :
    0 ≤ tail g r :=
  le_csSup (bounded_tailSet hg r) (Set.mem_insert _ _)

theorem le_tail {g : Site → ℝ} (hg : ∀ x, g x ≤ 1) {r : ℕ} {x : Site}
    (hx : outside r x) : g x ≤ tail g r :=
  le_csSup (bounded_tailSet hg r) (Set.mem_insert_of_mem _ ⟨x, hx, rfl⟩)

theorem tail_le {g : Site → ℝ} {r : ℕ} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ x, outside r x → g x ≤ b) : tail g r ≤ b := by
  apply csSup_le (Set.insert_nonempty _ _)
  rintro y (rfl | ⟨x, hx, rfl⟩)
  · exact hb
  · exact h x hx

/-- Finite stationary covariance quadratic forms, including lists with
coincident sites. -/
def StationaryPositive (g : Site → ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι] (x : ι → Site) (c : ι → ℝ),
    0 ≤ ∑ i, ∑ j, c i * c j * g (x i - x j)

/-- The translated block covariance bound (4.3), before normalizing by
the block size. -/
theorem translated_block_le_center {g : Site → ℝ}
    (hsym : ∀ z, g (-z) = g z) (hpos : StationaryPositive g)
    (S : Finset Site) (x : Site) :
    (∑ p ∈ S, ∑ q ∈ S, g (x + (p - q))) ≤
      ∑ p ∈ S, ∑ q ∈ S, g (p - q) := by
  classical
  let X : (↥S ⊕ ↥S) → Site := Sum.elim (fun p => x + p.val) Subtype.val
  let c : (↥S ⊕ ↥S) → ℝ := Sum.elim (fun _ => 1) (fun _ => -1)
  have H := hpos X c
  have hdiag (p q : ↥S) : x + p.val - (x + q.val) = p.val - q.val := by abel
  have hforward (p q : ↥S) : x + p.val - q.val = x + (p.val - q.val) := by abel
  have hback (p q : ↥S) : g (p.val - (x + q.val)) = g (x + (q.val - p.val)) := by
    rw [← hsym (x + (q.val - p.val))]
    congr 1
    abel
  simp only [Fintype.sum_sum_type, X, c, Sum.elim_inl, Sum.elim_inr, one_mul,
    neg_one_mul, neg_neg, hdiag, hforward, hback, Finset.sum_neg_distrib,
    Finset.sum_add_distrib] at H
  have hswap : (∑ p : ↥S, ∑ q : ↥S, g (x + (q.val - p.val))) =
      ∑ p : ↥S, ∑ q : ↥S, g (x + (p.val - q.val)) := Finset.sum_comm
  rw [hswap] at H
  have hco (F : Site → Site → ℝ) :
      (∑ p : ↥S, ∑ q : ↥S, F p.val q.val) = ∑ p ∈ S, ∑ q ∈ S, F p q := calc
    _ = ∑ p : ↥S, ∑ q ∈ S, F p.val q := by
      apply Finset.sum_congr rfl
      intro p _
      exact Finset.sum_coe_sort S (F p.val)
    _ = _ := Finset.sum_coe_sort S (fun p => ∑ q ∈ S, F p q)
  rw [← hco (fun p q => g (x+(p-q))), ← hco (fun p q => g (p-q))]
  linarith

/-- A singleton translated block gives the zero-displacement maximum,
including for unnormalized marks of variance smaller than one. -/
theorem le_origin_of_stationary {g : Site → ℝ} (hsym : ∀ z, g (-z) = g z)
    (hpos : StationaryPositive g) (x : Site) : g x ≤ g 0 := by
  simpa using translated_block_le_center hsym hpos ({0} : Finset Site) x

private theorem sub_mem_cube {m : ℕ} {p q : Site} (hp : p ∈ cube m) (hq : q ∈ cube m) :
    p - q ∈ cube (2*m) := by
  simp only [cube, Fintype.mem_piFinset, Finset.mem_Icc] at hp hq ⊢
  intro i
  simp only [Pi.sub_apply]
  have := hp i
  have := hq i
  omega

private theorem cube_subset {m r : ℕ} (h : m ≤ r) : cube m ⊆ cube r := by
  intro x hx
  simp only [cube, Fintype.mem_piFinset, Finset.mem_Icc] at hx ⊢
  intro i
  have := hx i
  omega

private theorem cube_mass_mono {g : Site → ℝ} (hn : ∀ x, 0 ≤ g x)
    {m r : ℕ} (h : m ≤ r) : susceptibility g m ≤ susceptibility g r :=
  Finset.sum_le_sum_of_subset_of_nonneg (cube_subset h) (fun x _ _ => hn x)

private theorem one_le_cube_mass {g : Site → ℝ} (hn : ∀ x, 0 ≤ g x)
    (h0 : g 0 = 1) (r : ℕ) : 1 ≤ susceptibility g r := by
  rw [← h0]
  apply Finset.single_le_sum (f := g) (fun x _ => hn x)
  simp [cube, Fintype.mem_piFinset]

private theorem cubeCard (m : ℕ) : (cube m).card = (2*m+1)^3 := by
  rw [cube, Fintype.card_piFinset_const, Int.card_Icc]
  have h : ((m:ℤ)+1 - (-(m:ℤ))).toNat = 2*m+1 := by omega
  rw [h]

/-- Every ordered difference of two points in the centered cube of radius
m belongs to the cube of radius 2m. Each row charges a displacement once. -/
theorem center_block_le_susceptibility {g : Site → ℝ} (hn : ∀ x, 0 ≤ g x)
    (m : ℕ) :
    (∑ p ∈ cube m, ∑ q ∈ cube m, g (p - q)) ≤
      ((cube m).card : ℝ) * susceptibility g (2*m) := by
  classical
  calc
    _ ≤ ∑ p ∈ cube m, susceptibility g (2*m) := by
      apply Finset.sum_le_sum
      intro p hp
      let f : Site → Site := fun q => p - q
      have hsub : (cube m).image f ⊆ cube (2*m) := by
        rintro z hz
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hz
        exact sub_mem_cube hp hq
      calc
        _ = ∑ z ∈ (cube m).image f, g z := by
          symm
          apply Finset.sum_image
          intro a _ b _ hab
          exact sub_right_injective hab
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun z _ _ => hn z)
    _ = _ := by simp

/-- Integer-radius version of (4.2), with a ball containing every allowed
displacement of coordinate size at most k. -/
def LocalOscillation (g : Site → ℝ) (C : ℝ) (D r₀ : ℕ) : Prop :=
  ∀ r, r₀ ≤ r → 0 < r → ∀ x, outside r x → ∀ k, 40*k ≤ r →
    ∀ z ∈ cube k, |g (x+z) - g x| ≤ C * (k:ℝ) / r * tail g (r/D)

private theorem radius_rounding (r M : ℕ) (hM : 0 < M) :
    (r:ℝ) + 1 ≤ (M:ℝ) * ((r/M:ℕ) + 1 : ℝ) := by
  have h : r < (r/M+1)*M :=
    (Nat.div_lt_iff_lt_mul hM).mp (Nat.lt_succ_self _)
  have h' : r+1 ≤ M*(r/M+1) := by simpa [Nat.mul_comm] using h
  exact_mod_cast h'

theorem tail_block_recurrence {g : Site → ℝ} {C : ℝ} {D r₀ : ℕ}
    (hn : ∀ x, 0 ≤ g x) (hb : ∀ x, g x ≤ 1) (hsym : ∀ z, g (-z) = g z)
    (hpos : StationaryPositive g) (hC : 0 ≤ C) (hosc : LocalOscillation g C D r₀)
    {M r : ℕ} (hM : 80 ≤ M) (hr₀ : r₀ ≤ r) (hr : 0 < r) :
    tail g r ≤ susceptibility g r / ((cube (r/M)).card : ℝ) +
      (2*C / M) * tail g (r/D) := by
  classical
  let m := r/M
  let A : ℝ := (cube m).card
  let e : ℝ := (2*C/M) * tail g (r/D)
  have hA : 0 < A := by
    dsimp [A]
    rw [cubeCard]
    positivity
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  have hM' : 0 < (M:ℝ) := by exact_mod_cast (show 0<M by omega)
  have hm : m*M ≤ r := Nat.div_mul_le_self r M
  have hk : 40*(2*m) ≤ r := calc
    _ = m*80 := by ring
    _ ≤ m*M := Nat.mul_le_mul_left m hM
    _ ≤ _ := hm
  have hmn : (m:ℝ)*M ≤ r := by exact_mod_cast hm
  have hfrac : C * ((2*m:ℕ):ℝ) / r ≤ 2*C/M := by
    apply (div_le_div_iff₀ hr' hM').mpr
    push_cast
    linarith [mul_le_mul_of_nonneg_left hmn (mul_nonneg (by norm_num : (0:ℝ)≤2) hC)]
  have he : 0 ≤ e := mul_nonneg (by positivity) (tail_nonneg hb _)
  have hχ : 0 ≤ susceptibility g r := Finset.sum_nonneg (fun z _ => hn z)
  change tail g r ≤ susceptibility g r / A + e
  apply tail_le (add_nonneg (div_nonneg hχ hA.le) he)
  intro x hx
  have hterm (p q : Site) (hp : p ∈ cube m) (hq : q ∈ cube m) :
      g x - e ≤ g (x + (p-q)) := by
    have h := hosc r hr₀ hr x hx (2*m) hk (p-q) (sub_mem_cube hp hq)
    have hv := (abs_le.mp (h.trans (mul_le_mul_of_nonneg_right hfrac
      (tail_nonneg hb (r/D))))).1
    linarith
  have havg : A * (A * (g x - e)) ≤ A * susceptibility g r := calc
    _ = ∑ p ∈ cube m, ∑ q ∈ cube m, (g x - e) := by simp [A, mul_sub]
    _ ≤ ∑ p ∈ cube m, ∑ q ∈ cube m, g (x+(p-q)) :=
      Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => hterm p q hp hq
    _ ≤ ∑ p ∈ cube m, ∑ q ∈ cube m, g (p-q) :=
      translated_block_le_center hsym hpos _ _
    _ ≤ A * susceptibility g (2*m) := center_block_le_susceptibility hn m
    _ ≤ _ := mul_le_mul_of_nonneg_left (cube_mass_mono hn (by omega)) hA.le
  have hrow := (mul_le_mul_iff_right₀ hA).mp havg
  have hpoint : g x - e ≤ susceptibility g r / A :=
    (le_div_iff₀ hA).mpr (by simpa [mul_comm] using hrow)
  linarith

/-- Estimate (4.4) at every integer radius. The implicit constant is uniform
in the radius and the kernel once C, D and the initial threshold are fixed. -/
theorem norm_bound_explicit_of_stationary {g : Site → ℝ} {C : ℝ} {D r₀ M : ℕ}
    (hn : ∀ x, 0 ≤ g x) (hb : ∀ x, g x ≤ 1)
    (hsym : ∀ z, g (-z) = g z) (hpos : StationaryPositive g)
    (hC : 0 ≤ C) (hD : 2 ≤ D) (hosc : LocalOscillation g C D r₀)
    (hM : 80 ≤ M) (htune : 4*C*(D:ℝ)^3 ≤ M) (r : ℕ) :
    ((r:ℝ)+1)^3 * tail g r ≤
      (2*(M:ℝ)^3 + ((r₀:ℝ)+1)^3) * susceptibility g r := by
  let B : ℝ := 2*(M:ℝ)^3 + ((r₀:ℝ)+1)^3
  change _ ≤ B * _
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hmpos : 0 < M := by omega
  have hM' : 0 < (M:ℝ) := by exact_mod_cast hmpos
  have hcoeff : (2*C/M) * (D:ℝ)^3 ≤ 1/2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hM']
    linarith
  have hmul : 0 ≤ 2*C/(M:ℝ) := by positivity
  induction r using Nat.strong_induction_on with
  | h r ih =>
    have hχ₀ : g 0 ≤ susceptibility g r := Finset.single_le_sum
      (f:=g) (fun x _ => hn x) (by simp [cube,Fintype.mem_piFinset])
    have hχ : 0 ≤ susceptibility g r := (hn 0).trans hχ₀
    by_cases hr : r₀ ≤ r ∧ 0 < r
    · let s := r/D
      let m := r/M
      let A : ℝ := (cube m).card
      have hA : 0 < A := by
        dsimp [A]
        rw [cubeCard]
        positivity
      have hs : s < r := Nat.div_lt_self hr.2 (by omega)
      have hstep : tail g r ≤ susceptibility g r / A + (2*C/M) * tail g s :=
        tail_block_recurrence hn hb hsym hpos hC hosc hM hr.1 hr.2
      have hscaleM : ((r:ℝ)+1)^3 ≤ (M:ℝ)^3 * A := calc
        _ ≤ ((M:ℝ) * ((m:ℝ)+1))^3 := by
          gcongr
          exact radius_rounding r M hmpos
        _ = (M:ℝ)^3 * ((m:ℝ)+1)^3 := mul_pow _ _ _
        _ ≤ _ := by
          dsimp [A]
          rw [cubeCard]
          push_cast
          gcongr
          linarith [Nat.cast_nonneg (α:=ℝ) m]
      have hscaleD : ((r:ℝ)+1)^3 ≤ (D:ℝ)^3 * ((s:ℝ)+1)^3 := by
        rw [← mul_pow]
        gcongr
        exact radius_rounding r D (by omega)
      have hfirst : ((r:ℝ)+1)^3 * (susceptibility g r / A) ≤
          (M:ℝ)^3 * susceptibility g r := calc
        _ ≤ ((M:ℝ)^3*A) * (susceptibility g r/A) :=
          mul_le_mul_of_nonneg_right hscaleM (div_nonneg hχ hA.le)
        _ = _ := by field_simp
      have hsecond : ((r:ℝ)+1)^3 * ((2*C/M) * tail g s) ≤
          (1/2:ℝ) * (B * susceptibility g r) := calc
        _ ≤ ((D:ℝ)^3*((s:ℝ)+1)^3) * ((2*C/M) * tail g s) :=
          mul_le_mul_of_nonneg_right hscaleD (mul_nonneg hmul (tail_nonneg hb s))
        _ = ((2*C/M)*(D:ℝ)^3)*(((s:ℝ)+1)^3*tail g s) := by ring
        _ ≤ (1/2:ℝ) * (B*susceptibility g s) :=
          mul_le_mul hcoeff (ih s hs)
            (mul_nonneg (by positivity) (tail_nonneg hb s)) (by norm_num)
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact mul_le_mul_of_nonneg_left (cube_mass_mono hn hs.le) hB
      calc
        _ ≤ ((r:ℝ)+1)^3 * (susceptibility g r / A + (2*C/M)*tail g s) :=
          mul_le_mul_of_nonneg_left hstep (by positivity)
        _ = _ := mul_add _ _ _
        _ ≤ (M:ℝ)^3*susceptibility g r+(1/2:ℝ)*(B*susceptibility g r) :=
          add_le_add hfirst hsecond
        _ ≤ _ := by
          have hMB : (M:ℝ)^3 ≤ B/2 := by
            dsimp [B]
            linarith [show (0:ℝ) ≤ ((r₀:ℝ)+1)^3 by positivity]
          linarith [mul_le_mul_of_nonneg_right hMB hχ]
    · have hrr : r ≤ r₀ := by omega
      have hrpow : ((r:ℝ)+1)^3 ≤ ((r₀:ℝ)+1)^3 := by gcongr
      have htail : tail g r ≤ g 0 := tail_le (hn 0) (fun x _ => le_origin_of_stationary hsym hpos x)
      have hrB : ((r:ℝ)+1)^3 ≤ B := by
        dsimp [B]
        linarith only [hrpow,show 0≤(M:ℝ)^3 by positivity]
      exact mul_le_mul hrB (htail.trans hχ₀) (tail_nonneg hb _) hB

theorem norm_bound_explicit {g : Site → ℝ} {C : ℝ} {D r₀ M : ℕ}
    (hn : ∀ x, 0 ≤ g x) (hb : ∀ x, g x ≤ 1) (_h0 : g 0 = 1)
    (hsym : ∀ z, g (-z) = g z) (hpos : StationaryPositive g)
    (hC : 0 ≤ C) (hD : 2 ≤ D) (hosc : LocalOscillation g C D r₀)
    (hM : 80 ≤ M) (htune : 4*C*(D:ℝ)^3 ≤ M) (r : ℕ) :
    ((r:ℝ)+1)^3 * tail g r ≤
      (2*(M:ℝ)^3 + ((r₀:ℝ)+1)^3) * susceptibility g r :=
  norm_bound_explicit_of_stationary hn hb hsym hpos hC hD hosc hM htune r

/-- Pointwise real-radius version with the exact original sharp cube mass.
The constant works at the first lattice shell and at every larger radius. -/
theorem pointwise_envelope_of_stationary {g : Site → ℝ} {C : ℝ} {D r₀ : ℕ}
    (hn : ∀ x, 0 ≤ g x) (hb : ∀ x, g x ≤ 1)
    (hsym : ∀ z, g (-z) = g z) (hpos : StationaryPositive g)
    (hC : 0 ≤ C) (hD : 2 ≤ D) (hosc : LocalOscillation g C D r₀) :
    ∃ B : ℝ, 0 < B ∧ ∀ r : ℝ, 1 ≤ r → ∀ x : Site,
      (∃ i, r ≤ ((x i).natAbs : ℝ)) → g x ≤ B*susceptibility g ⌊r⌋₊ / r^3 := by
  obtain ⟨M,hM⟩ := exists_nat_ge (max (80:ℝ) (4*C*(D:ℝ)^3))
  have hM1 : 80 ≤ M := by exact_mod_cast (le_max_left _ _).trans hM
  have hM2 := (le_max_right _ _).trans hM
  let B : ℝ := 2*(M:ℝ)^3 + ((r₀:ℝ)+1)^3
  refine ⟨B, by dsimp [B]; positivity, ?_⟩
  intro r hr x hx
  have hr' : 0 < r := zero_lt_one.trans_le hr
  have hx' : outside ⌊r⌋₊ x := by
    obtain ⟨i,hi⟩ := hx
    exact ⟨i, by exact_mod_cast (Nat.floor_le hr'.le).trans hi⟩
  apply (le_div_iff₀ (pow_pos hr' 3)).mpr
  have hbound := norm_bound_explicit_of_stationary hn hb hsym hpos hC hD hosc hM1 hM2 ⌊r⌋₊
  calc
    _ = r^3 * g x := mul_comm _ _
    _ ≤ ((⌊r⌋₊:ℝ)+1)^3 * tail g ⌊r⌋₊ := by
      apply mul_le_mul _ (le_tail hb hx') (hn _) (by positivity)
      gcongr
      exact (Nat.lt_floor_add_one r).le
    _ ≤ _ := hbound

theorem pointwise_susceptibility_envelope {g : Site → ℝ} {C : ℝ} {D r₀ : ℕ}
    (hn : ∀ x, 0 ≤ g x) (hb : ∀ x, g x ≤ 1) (_h0 : g 0 = 1)
    (hsym : ∀ z, g (-z) = g z) (hpos : StationaryPositive g)
    (hC : 0 ≤ C) (hD : 2 ≤ D) (hosc : LocalOscillation g C D r₀) :
    ∃ B : ℝ, 0 < B ∧ ∀ r : ℝ, 1 ≤ r → ∀ x : Site,
      (∃ i, r ≤ ((x i).natAbs : ℝ)) → g x ≤ B*susceptibility g ⌊r⌋₊ / r^3 :=
  pointwise_envelope_of_stationary hn hb hsym hpos hC hD hosc





end IsingScaling.SpatialEnvelope
end
end
