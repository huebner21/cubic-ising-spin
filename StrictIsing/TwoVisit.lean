import StrictIsing.Meeting
import StrictIsing.Single
import StrictIsing.Variance

/-! The two-visit estimate follows by exposing the marked component. -/
noncomputable section
namespace StrictIsing.Words
open StrictIsing.Cubic StrictIsing.FourColour Finset HigherVoa.Ising
open scoped symmDiff Classical

variable {N : ℕ} {k : ℝ} {a b z y : Site}

theorem atom_forced_right (hk : 0 ≤ k) (ha : a ∈ region N) (hb : b ∈ region N)
    {A : Finset Site} (hA : A ⊆ region N) {H : Pool} (hh : H ⊆ pool N) (hn : ¬Conn H a b) :
    atom N k A (two a b) H = 0 := by
  rw [swap_atom]
  exact atom_forced_left hk ha hb hA hh hn

theorem erase_identity (hk : 0 ≤ k) (ha : a ∈ region N) (hb : b ∈ region N)
    (hz : z ∈ region N) (hy : y ∈ region N) :
    mean N k (two z y) (two a b) (fun H => 1 - connInd H a z) =
      rowG N k a b * rowG N k z y -
        J (rowG N k) (stage k (Cubic.marks a b z y) N) a b z y := by
  have he : J (rowG N k) (stage k (Cubic.marks a b z y) N) a b z y =
      mean N k (two a b) (two z y) (fun H => meetInd H a b z y) :=
    (box_meet hk ha hb hz hy).unique (single_sum hk (two_subset ha hb)
      (two_subset hz hy) (fun H => meetInd H a b z y))
  rw [he, rowG, rowG, ← total_atom, mean, mean, ← sum_sub_distrib]
  apply sum_congr rfl
  intro H hh
  have hs := mem_powerset.mp hh
  rw [swap_atom N k (two z y) (two a b)]
  by_cases hab : Conn H a b
  · by_cases hzy : Conn H z y
    · have hmeet : meetInd H a b z y = connInd H a z := by
        by_cases haz : Conn H a z
        · simp [meetInd,connInd,hab,haz,haz.trans hzy]
        · simp [meetInd,connInd,haz]
      rw [hmeet]
      ring
    · rw [atom_forced_right hk hz hy (two_subset ha hb) hs hzy]
      ring
  · rw [atom_forced_left hk ha hb (two_subset hz hy) hs hab]
    ring

theorem visits_bound (hk : 0 < k) (ha : a ∈ region N) (hb : b ∈ region N)
    (hz : z ∈ region N) (hy : y ∈ region N) :
    0 ≤ visitsMass N k a b z y ∧
    visitsMass N k a b z y ≤ pairRow (rowG N k) a b z y := by
  have hab := two_subset ha hb
  have hzy := two_subset hz hy
  have hboth : two a b ∆ two z y ⊆ region N := fun _ hx =>
    (mem_symmDiff.mp hx).elim (fun h => hab h.1) (fun h => hzy h.1)
  have h0 := fun H (hh : H ⊆ pool N) => atom_nonneg hk.le (empty_subset _) hab hh
  constructor
  · exact sum_nonneg fun H hh => mul_nonneg (h0 H (mem_powerset.mp hh))
      (mul_nonneg (connInd_nonneg _ _ _) (connInd_nonneg _ _ _))
  have sw := fun H (hh : H ⊆ pool N) => atom_switch hk.le hz hy hab hh
  refine two_visit (visit_and_outside sw) (erase_identity hk.le ha hb hz hy) ?_
  have hvar := atom_variance ha hb hz hy (rowG N k z y) h0
    (fun _ hh => atom_nonneg hk.le hzy hboth hh)
    (fun _ hh => atom_forced_right hk.le ha hb hzy hh)
    (fun _ hh => atom_forced_left hk.le hz hy hab hh)
  have h₀ : stage k ∅ N = 1 := IsingModel.Ambient.correlationAlongExhaustion_empty _ _ _ _
  rw [← sum_mul, total_atom,h₀,one_mul] at hvar
  exact hvar

end StrictIsing.Words
