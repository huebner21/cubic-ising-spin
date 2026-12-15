import Mathlib.Tactic.LinearCombination
import StrictIsing.Groups
import StrictIsing.BoxWords

/-! The sum of connected allocations equals the physical negative
half-cumulant on each finite cube. Coincident marks are permitted. -/
noncomputable section
namespace StrictIsing.Words
open StrictIsing.Cubic StrictIsing.FourColour Finset HigherVoa.Ising
open scoped symmDiff Classical

variable {N : ℕ} {k : ℝ} {a b z y : Site}

theorem box_meet (hk : 0 ≤ k) (ha : a ∈ region N) (hb : b ∈ region N)
    (hz : z ∈ region N) (hy : y ∈ region N) :
    HasSum (fun t : BoxWord N => mass k t * meetCount (ends t) a b z y)
      (J (rowG N k) (stage k (Cubic.marks a b z y) N) a b z y) := by
  apply (((((box_pair hk ha hb hz hy).add (box_pair hk ha hz hb hy)).add
    (box_pair hk ha hy hb hz)).sub (box_line hk ha hb hz hy)).div_const 2).congr_fun
  intro t
  rw [← mul_add,← mul_add,← mul_sub,pairCount_sum_sub (ends t) (not_diag t)]
  ring

theorem swap_atom (N : ℕ) (k : ℝ) (A B : Finset Site) (H : Pool) :
    atom N k A B H = atom N k B A H := by
  apply sub_unique
  intro D _
  rw [atom_sum,atom_sum,mul_comm]

theorem total_atom (N : ℕ) (k : ℝ) (A B : Finset Site) :
    ∑ H ∈ (pool N).powerset, atom N k A B H = stage k A N * stage k B N := by
  rw [atom_sum,restricted_pool,restricted_pool]

theorem connected_identity (H : Pool) (a z y : Site) :
    connInd H a z * connInd H a y + connInd H z y * (1 - connInd H a z) =
      connInd H z y := by
  by_cases haz : Conn H a z
  · have hh : Conn H a y ↔ Conn H z y := ⟨fun h => haz.symm.trans h,fun h => haz.trans h⟩
    simp [connInd,haz,hh]
  · simp [connInd,haz]

theorem visit_and_outside
    (sw : ∀ H ⊆ pool N, atom N k (two z y) (two a b ∆ two z y) H =
      connInd H z y * atom N k ∅ (two a b) H) :
    visitsMass N k a b z y +
      mean N k (two z y) (two a b ∆ two z y) (fun H => 1 - connInd H a z) =
      rowG N k z y * stage k (Cubic.marks a b z y) N := by
  unfold visitsMass mean
  rw [← sum_add_distrib, show Cubic.marks a b z y = two a b ∆ two z y from rfl,
    rowG, ← total_atom]
  apply sum_congr rfl
  intro H hh
  rw [sw H (mem_powerset.mp hh)]
  linear_combination atom N k ∅ (two a b) H * connected_identity H a z y

end StrictIsing.Words
