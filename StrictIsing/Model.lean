import IsingModel.AmbientLattice.MagnetizationAlongExhaustion
import IsingModel.AmbientLattice.MagnetizationInfiniteEmptyTrivial
import IsingModel.AmbientLattice.CorrelationInfinite.Bounds
import IsingModel.AmbientLattice.BetaDerivative
import IsingModel.Concrete.CubicExhaustion
import StrictIsing.Selection

/-! Free infinite-volume moments and bubble sums on the nearest-neighbour cubic lattice. -/
noncomputable section
open IsingModel IsingModel.Ambient Filter
open scoped Topology symmDiff Classical
namespace StrictIsing.Cubic

abbrev Site := Fin 3 → ℤ

/-- J = 1, external field = 0, inverse temperature = K. -/
def moment (K : ℝ) (A : Finset Site) : ℝ :=
  correlationInfinite (latticeGraph 3) (cubicExhaustion 3) ⟨1, 0, K⟩ A

def stage (K : ℝ) (A : Finset Site) (n : ℕ) : ℝ :=
  correlationAlongExhaustion (latticeGraph 3) (cubicExhaustion 3) ⟨1, 0, K⟩ A n

/-- Repeated marks cancel. In particular the diagonal equals one. -/
def pair (K : ℝ) (x y : Site) := moment K ({x} ∆ {y})

def bubble (K : ℝ) (r : ℕ) := ∑ x ∈ cubicBox 3 r, pair K 0 x ^ 2

def row (K : ℝ) (r : ℕ) := ∑ x ∈ cubicBox 3 r, pair K 0 x

theorem moment_limit {K : ℝ} (h : 0 < K) (A : Finset Site) :
    Tendsto (stage K A) atTop (𝓝 (moment K A)) :=
  tendsto_correlationAlongExhaustion_correlationInfinite
    (latticeGraph 3) (cubicExhaustion 3) ⟨1, 0, K⟩ ⟨zero_le_one, le_rfl, h⟩ A

theorem bubble_limit {K : ℝ} (h : 0 < K) (r : ℕ) :
    Tendsto (fun n => ∑ x ∈ cubicBox 3 r, stage K ({0} ∆ {x}) n ^ 2)
      atTop (𝓝 (bubble K r)) := by
  exact tendsto_finset_sum _ (fun x _ => (moment_limit h ({0} ∆ {x})).pow 2)

theorem moment_left {K : ℝ} (h : 0 < K) (A : Finset Site) :
    Tendsto (fun k => moment k A) (𝓝[<] K) (𝓝 (moment K A)) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    obtain ⟨n, hn⟩ := ((moment_limit h A).eventually (lt_mem_nhds ha)).exists
    have hc : ContinuousAt (fun k => stage k A n) K :=
      correlationAlongExhaustion_continuousAt_beta_gen (latticeGraph 3)
        (cubicExhaustion 3) 1 K A n
    filter_upwards [hc.continuousWithinAt.eventually (lt_mem_nhds hn)] with k hk
    exact lt_of_lt_of_le hk (correlationAlongExhaustion_le_correlationInfinite
      (latticeGraph 3) (cubicExhaustion 3) ⟨1, 0, k⟩ A n)
  · intro b hb
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Ioi_mem_nhds h)] with k hk hk0
    exact lt_of_le_of_lt (correlationInfinite_monotone_beta (latticeGraph 3)
      (cubicExhaustion 3) (J := 1) zero_le_one (h := 0) le_rfl A hk0 h
        (le_of_lt (show k < K from hk))) hb

theorem bubble_left {K : ℝ} (h : 0 < K) (r : ℕ) :
    Tendsto (fun k => bubble k r) (𝓝[<] K) (𝓝 (bubble K r)) := by
  exact tendsto_finset_sum _ (fun x _ => (moment_left h ({0} ∆ {x})).pow 2)

@[simp] theorem pair_self (K : ℝ) (x : Site) : pair K x x = 1 := by
  unfold pair moment
  rw [symmDiff_self]
  exact correlationInfinite_empty (latticeGraph 3) (cubicExhaustion 3) ⟨1, 0, K⟩

theorem pair_bounds {K : ℝ} (h : 0 ≤ K) (x y : Site) :
    0 ≤ pair K x y ∧ pair K x y ≤ 1 := by
  refine ⟨?_, correlationInfinite_le_one (latticeGraph 3) (cubicExhaustion 3)
    ⟨1, 0, K⟩ _⟩
  rcases h.eq_or_lt with rfl | h
  · by_cases he : x = y
    · simp [he]
    have hn : (({x} : Finset Site) ∆ {y}).Nonempty := by
      exact ⟨x, by simp [symmDiff, he]⟩
    exact le_of_eq (correlationInfinite_beta_zero_vanish (latticeGraph 3)
      (cubicExhaustion 3) 1 0 _ hn).symm
  · exact correlationInfinite_nonneg (latticeGraph 3) (cubicExhaustion 3)
      ⟨1, 0, K⟩ ⟨zero_le_one, le_rfl, h⟩ _

theorem bubble_one_le (K : ℝ) (r : ℕ) : 1 ≤ bubble K r := by
  have hz : (0 : Site) ∈ cubicBox 3 r := mem_cubicBox.mpr (by intro i; simp)
  have hl := Finset.single_le_sum (f := fun x => pair K 0 x ^ 2)
    (fun x _ => sq_nonneg _) hz
  simpa only [pair_self, one_pow, bubble] using hl

theorem bubble_le_card {K : ℝ} (h : 0 ≤ K) (r : ℕ) :
    bubble K r ≤ ((2 : ℝ) * r + 1)^3 := by
  calc
    _ ≤ ∑ _x ∈ cubicBox 3 r, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro x _
      obtain ⟨hx, hx'⟩ := pair_bounds h 0 x
      exact pow_le_one₀ hx hx' (n := 2)
    _ = _ := by simp [card_cubicBox]

theorem bubble_mono (K : ℝ) : Monotone (bubble K) := by
  intro r R hr
  exact Finset.sum_le_sum_of_subset_of_nonneg (cubicBox_mono 3 hr)
    (fun _ _ _ => sq_nonneg _)

/-- Finite susceptibility bounds every truncated bubble without any limit interchange. -/
theorem bubble_bounded {K : ℝ} (h : 0 ≤ K) (hs : Summable (pair K 0)) :
    ∃ M : ℝ, ∀ n, bubble K n ≤ M := by
  refine ⟨∑' x, pair K 0 x, fun n => ?_⟩
  refine le_trans ?_ (hs.sum_le_tsum (cubicBox 3 n) (fun x _ => (pair_bounds h 0 x).1))
  apply Finset.sum_le_sum
  intro x _
  obtain ⟨hx, hx'⟩ := pair_bounds h 0 x
  simpa [sq] using mul_le_mul_of_nonneg_left hx' hx

end StrictIsing.Cubic
