import StrictIsing.Newton
import StrictIsing.Continuum
import StrictIsing.Geometry
import StrictIsing.Lebowitz
import IsingModel.TranslationInvariance.InfiniteCorrelation

/-! The top-level theorems are conditional. See FRONTIER.md. -/
noncomputable section
namespace StrictIsing.Cubic
open IsingModel IsingModel.Ambient
open scoped symmDiff Classical

theorem stationary : Stationary := by
  intro k hk z y
  letI : IsTranslationInvariant Site (latticeGraph 3) := by
    constructor
    intro t u v
    change (∑ i, |(t i + u i) - (t i + v i)|) = 1 ↔ (∑ i, |u i - v i|) = 1
    simp
  by_cases he : z = y
  · simp [he]
  have hne : (0 : Site) ≠ y-z := Ne.symm (sub_ne_zero.mpr (Ne.symm he))
  have both {p q : Site} (h : p ≠ q) :
      ({p} : Finset Site) ∆ {q} = {p,q} := by
    ext x
    simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
    grind
  have shift : vaddFinset z ({0,y-z} : Finset Site) = {z,y} := by
    simp [vaddFinset, vadd_eq_add, add_sub_cancel]
  unfold pair moment
  rw [both he, both hne, ← shift]
  exact correlationInfinite_vaddFinset_of_translationInvariant
    (latticeGraph 3) (cubicExhaustion 3) z ⟨1,0,k⟩ ⟨zero_le_one,le_rfl,hk⟩ _

theorem sign_free : SignInput := by
  intro K R h hk hr a
  obtain ⟨p,q,s⟩ := third_ne hr
  exact div_nonneg (deficit_free_nonneg hk a _ _ _ p q s) (sq_nonneg _)

/-- Proposed relative estimate with the mathematical inputs still open in Lean. -/
theorem relative_from_inputs (h : 0 < Kχ)
    (cmp : ∀ k, 0 ≤ k → k < Kχ → Comparison k)
    (currents : CurrentInput) (compactness : CompactnessInput)
    (reflection : ReflectionInput) : RelativeBubbleBound bubble Kχ :=
  relative_conditional h cmp compactness (window_of_current currents stationary)
    reflection sign_free

/-- Spin decay and truncated susceptibility with a common strictly positive saving. -/
theorem power_from_inputs (h : 0 < Kχ)
    (cmp : ∀ k, 0 ≤ k → k ≤ Kχ → Comparison k)
    (currents : CurrentInput) (compactness : CompactnessInput)
    (reflection : ReflectionInput) : StrictPower :=
  power_of_relative cmp (relative_from_inputs h (fun k hk he => cmp k hk he.le)
    currents compactness reflection)

/-- Include the independent state for sampling a sequence whose first few
couplings could be zero. -/
theorem stationary_nonneg (k : ℝ) (hk : 0 ≤ k) (z y : Site) :
    pair k z y = pair k 0 (y-z) := by
  rcases hk.eq_or_lt with rfl|hp
  · by_cases he : z = y
    · simp [he]
    have hn : (0 : Site) ≠ y-z := Ne.symm (sub_ne_zero.mpr (Ne.symm he))
    have vanish (a b : Site) (hab : a ≠ b) : pair 0 a b = 0 := by
      have hm : (({a} : Finset Site) ∆ {b}).Nonempty := ⟨a, by simp [symmDiff, hab]⟩
      exact correlationInfinite_beta_zero_vanish (latticeGraph 3) (cubicExhaustion 3) 1 0 _ hm
    rw [vanish z y he, vanish _ _ hn]
  · exact stationary _ hp z y

def GradientInput : Prop :=
  ∀ K R h, BubbleScales bubble Kχ K R h → LocalGridGradient K R h

/-- Refined reduction. Neither an abstract compact spectral family nor
any estimates on reflected spin tests are hypotheses of this theorem. -/
theorem relative_from_estimates (h : 0 < Kχ)
    (cmp : ∀ k, 0 ≤ k → k < Kχ → Comparison k)
    (currents : CurrentInput) (gradient : GradientInput)
    (fourier : FourierInput) (newton : NewtonInput) : RelativeBubbleBound bubble Kχ := by
  by_contra bad
  obtain ⟨hc,f,hf,hn,_⟩ := spatial_consequence h cmp gradient bad
  obtain ⟨K,R,s,A,ha,hs,hu⟩ := fourier.realize stationary_nonneg hc ⟨f,hf,hn⟩
  have hw := window_of_current currents stationary
  exact exclude hw (reflection_of_newton currents hw newton) sign_free ha hs hu

theorem power_from_estimates (h : 0 < Kχ)
    (cmp : ∀ k, 0 ≤ k → k ≤ Kχ → Comparison k)
    (currents : CurrentInput) (gradient : GradientInput)
    (fourier : FourierInput) (newton : NewtonInput) : StrictPower :=
  power_of_relative cmp (relative_from_estimates h (fun k hk he => cmp k hk he.le)
    currents gradient fourier newton)

end StrictIsing.Cubic
