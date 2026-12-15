import StrictIsing.Power
import StrictIsing.Comparison

/-!
## The zero endpoint of the susceptibility interval

The totalized real supremum in `Kχ` does not itself prove the existence
of a nontrivial transition. If this endpoint is nonpositive, the only
admissible nonnegative parameter is zero, where the free bubble equals one.
-/
noncomputable section
namespace StrictIsing.Cubic
open IsingModel IsingModel.Ambient
open scoped symmDiff Classical

theorem pair_zero_of_ne {x y : Site} (h : x ≠ y) : pair 0 x y = 0 := by
  have hn : (({x} : Finset Site) ∆ {y}).Nonempty := ⟨x, by simp [symmDiff,h]⟩
  exact correlationInfinite_beta_zero_vanish (latticeGraph 3) (cubicExhaustion 3) 1 0 _ hn

theorem summable_pair_zero (x : Site) : Summable (pair 0 x) := by
  apply summable_of_ne_finset_zero (s := {x})
  intro y hy
  exact pair_zero_of_ne (fun h => hy (Finset.mem_singleton.mpr h.symm))

theorem bubble_zero (r : ℕ) : bubble 0 r = 1 := by
  have hz : (0 : Site) ∈ cubicBox 3 r := mem_cubicBox.mpr (by intro i; simp)
  unfold bubble
  rw [Finset.sum_eq_single_of_mem 0 hz]
  · simp
  · intro x _ hx
    rw [pair_zero_of_ne hx.symm]
    norm_num

theorem relative_of_nonpos (h : Kχ ≤ 0) : RelativeBubbleBound bubble Kχ := by
  refine ⟨1/2,1,by norm_num,by norm_num,by norm_num,?_⟩
  intro K hk hu r R hr hrR
  have he : K = 0 := le_antisymm (hu.trans h) hk
  have hp : (0:ℝ) < r := by exact_mod_cast hr
  have ht : (1:ℝ) ≤ (R:ℝ) / r := (one_le_div hp).mpr (by exact_mod_cast hrR)
  rw [he, bubble_zero, bubble_zero, one_mul, mul_one]
  exact Real.one_le_rpow ht (by norm_num)

theorem strict_of_nonpos (h : Kχ ≤ 0) : StrictPower :=
  power_of_relative (fun k hk _ => comparison_free k hk) (relative_of_nonpos h)

end StrictIsing.Cubic
