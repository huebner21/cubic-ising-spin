import StrictIsing.Geometry
import StrictIsing.Lebowitz
import IsingModel.TranslationInvariance.InfiniteCorrelation

/-! The two top-level theorems are conditional. See VALIDATION.md. -/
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

end StrictIsing.Cubic
