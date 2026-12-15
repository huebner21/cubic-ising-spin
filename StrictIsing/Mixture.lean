import StrictIsing.KernelDef
import StrictIsing.Comparison
import StrictIsing.Spatial

/-! Compact mixtures of fixed kernels and scale-dependent row estimates. -/
noncomputable section
namespace StrictIsing.Cubic
open Filter IsingModel IsingModel.Ambient Finset
open scoped Topology Classical

def massAt (g : Site → ℝ) (r : ℕ) := ∑ z ∈ cubicBox 3 r, g z

def generators : Set (Site → ℝ) := {g | ∃ k, 0 < k ∧ k < Kχ ∧ g = doubled k}
def mixtures := convexHull ℝ generators

theorem mass_doubled {k : ℝ} (hk : 0 < k) (r : ℕ) :
    massAt (doubled k) r ≤ row k r := by
  refine sum_le_sum fun z _ => Folding.compare_abs hk (fun i => ?_)
  change |z i| ≤ |2 * z i|
  rw [abs_mul]
  have h : |(2:ℤ)| = 2 := by decide
  rw [h]; linarith [abs_nonneg (z i)]

theorem mass_bounded {k : ℝ} (hk : 0 < k) (hk' : k < Kχ) :
    ∃ B, ∀ r, massAt (doubled k) r ≤ B := by
  obtain ⟨t,⟨_,hs⟩,ht⟩ := exists_lt_of_lt_csSup
    (s := {b : ℝ | 0 ≤ b ∧ Summable (pair b 0)})
    (show {b : ℝ | 0 ≤ b ∧ Summable (pair b 0)}.Nonempty by
      by_contra he
      rw [Kχ,Set.not_nonempty_iff_eq_empty.mp he,Real.sSup_empty] at hk'
      exact hk.not_ge hk'.le) hk'
  refine ⟨∑' x, pair t 0 x, fun r => (mass_doubled hk r).trans ?_⟩
  have hp := hk.trans ht
  refine le_trans ?_ (hs.sum_le_tsum (cubicBox 3 r) (fun x _ => (pair_bounds hp.le 0 x).1))
  apply sum_le_sum
  intro z _
  exact correlationInfinite_monotone_beta (latticeGraph 3) (cubicExhaustion 3)
    (J := 1) zero_le_one (h := 0) le_rfl _ hk hp ht.le

theorem mixture_bounds {g : Site → ℝ} (hg : g ∈ mixtures) :
    (∀ x, g x ∈ Set.Icc (0:ℝ) 1) ∧ ∃ B, ∀ r, massAt g r ≤ B := by
  let S : Set (Site → ℝ) := {f | (∀ x, f x ∈ Set.Icc (0:ℝ) 1) ∧ ∃ B, ∀ r, massAt f r ≤ B}
  have sub : generators ⊆ S := by
    rintro _ ⟨k,hk,hk',rfl⟩
    exact ⟨fun x => pair_bounds hk.le _ _,mass_bounded hk hk'⟩
  have cv : Convex ℝ S := by
    rintro f ⟨hf,B,hB⟩ j ⟨hj,C,hC⟩ a b ha hb he
    constructor
    · intro x
      change a * f x + b * j x ∈ Set.Icc (0:ℝ) 1
      exact ⟨add_nonneg (mul_nonneg ha (hf x).1) (mul_nonneg hb (hj x).1),
        (add_le_add (mul_le_of_le_one_right ha (hf x).2)
          (mul_le_of_le_one_right hb (hj x).2)).trans_eq he⟩
    · refine ⟨a*B + b*C,fun r => ?_⟩
      simp only [massAt, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left (hB r) ha) (mul_le_mul_of_nonneg_left (hC r) hb)
  exact convexHull_min sub cv hg

theorem scale_mass {K R h : ℕ → ℝ} (hs : BubbleScales bubble Kχ K R h) :
    ∀ᶠ n in atTop, R n / 2 ≤ R n ^ 3 * h n ∧
      row (K n) ⌊R n⌋₊ ≤ 8 * (R n ^ 3 * h n) := by
  filter_upwards [hs.2.1.eventually (eventually_ge_atTop 1),
    hs.2.2 1 one_pos 2 (by norm_num)] with n hr hb
  obtain ⟨_,_,hp,hh⟩ := hs.1 n
  rw [one_mul,div_lt_iff₀ (by positivity)] at hb
  have he : 1 ≤ 2 * (R n ^ 3 * h n ^ 2) := (bubble_one_le _ _).trans hb.le
  have hr' : 1 ≤ ⌊R n⌋₊ := Nat.le_floor (by simpa using hr)
  have hc : ((cubicBox 3 ⌊R n⌋₊).card : ℝ) ≤ 27 * R n ^ 3 :=
    (card_estimate hr').trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le hp.le) _) (by norm_num))
  constructor
  · apply le_of_sq_le_sq _ (by positivity)
    have h1 := mul_le_mul_of_nonneg_left he (show 0 ≤ R n ^ 3 by positivity)
    have h2 := mul_le_mul_of_nonneg_left hr (show 0 ≤ R n ^ 2 by positivity)
    linarith [sq_nonneg (R n)]
  · apply le_of_sq_le_sq _ (by positivity)
    refine (row_sq (K n) _).trans ((mul_le_mul hc hb.le
      (zero_le_one.trans (bubble_one_le _ _)) (by positivity)).trans ?_)
    linarith [sq_nonneg (R n ^ 3 * h n)]

end StrictIsing.Cubic
