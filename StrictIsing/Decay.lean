import StrictIsing.Model

/-! Scale selection and consequences of strict relative bubble growth on ℤ³. -/
noncomputable section
namespace StrictIsing.Cubic
open Filter IsingModel IsingModel.Ambient
open scoped symmDiff Classical Topology

/-- Susceptibility threshold. Equality to other definitions is not used. -/
def Kχ : ℝ := sSup {k : ℝ | 0 ≤ k ∧ Summable (pair k 0)}

theorem subcritical_bounded {K : ℝ} (hk : 0 ≤ K) (h : K < Kχ) :
    ∃ M : ℝ, ∀ n, bubble K n ≤ M := by
  obtain ⟨k, ⟨_, hs⟩, hkt⟩ := exists_lt_of_lt_csSup
    (s := {k : ℝ | 0 ≤ k ∧ Summable (pair k 0)})
    (show {k : ℝ | 0 ≤ k ∧ Summable (pair k 0)}.Nonempty by
      by_contra he
      have hh := Set.not_nonempty_iff_eq_empty.mp he
      unfold Kχ at h
      rw [hh, Real.sSup_empty] at h
      exact hk.not_gt h) h
  apply bubble_bounded hk
  apply Summable.of_nonneg_of_le (fun x => (pair_bounds hk 0 x).1) _ hs
  intro x
  rcases hk.eq_or_lt with rfl | hk
  · by_cases he : (0 : Site) = x
    · simp [← he]
    have hn : (({0} : Finset Site) ∆ {x}).Nonempty := ⟨0, by simp [symmDiff, he]⟩
    exact (correlationInfinite_beta_zero_vanish (latticeGraph 3)
      (cubicExhaustion 3) 1 0 _ hn).le.trans (pair_bounds hkt.le 0 x).1
  · exact correlationInfinite_monotone_beta (latticeGraph 3)
      (cubicExhaustion 3) (J := 1) zero_le_one (h := 0) le_rfl _ hk
        (hk.trans hkt) hkt.le

/-- A weak form of the Messager–Miracle-Solé comparisons. A point at
max-norm at least r is compared with points of one-norm at most r. -/
def Comparison (k : ℝ) : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∀ x : Site, x ∉ cubicBox 3 (r-1) →
    ∀ y ∈ cubicBox 3 (r/3), pair k 0 x ≤ pair k 0 y

theorem pointwise_sq {K : ℝ} (hk : 0 ≤ K) (hc : Comparison K)
    {r : ℕ} (hr : 1 ≤ r) {x : Site} (hx : x ∉ cubicBox 3 (r-1)) :
    (r : ℝ)^3 * pair K 0 x ^ 2 ≤ 27 * bubble K r := by
  have hn : r ≤ 3 * (2 * (r/3) + 1) := by omega
  have hp : (r : ℝ)^3 ≤ 27 * (cubicBox 3 (r/3)).card := by
    rw [card_cubicBox]
    have ht := Nat.pow_le_pow_left hn 3
    rw [mul_pow] at ht
    exact_mod_cast ht
  calc
    _ ≤ 27 * (cubicBox 3 (r/3)).card * pair K 0 x ^ 2 :=
      mul_le_mul_of_nonneg_right hp (sq_nonneg _)
    _ = 27 * ∑ _y ∈ cubicBox 3 (r/3), pair K 0 x ^ 2 := by simp [mul_assoc]
    _ ≤ 27 * bubble K (r/3) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Finset.sum_le_sum
      intro y hy
      exact pow_le_pow_left₀ (pair_bounds hk 0 x).1 (hc r hr x hx y hy) _
    _ ≤ _ := mul_le_mul_of_nonneg_left (bubble_mono K (Nat.div_le_self _ _)) (by norm_num)

theorem card_estimate {r : ℕ} (hr : 1 ≤ r) :
    ((cubicBox 3 r).card : ℝ) ≤ 27 * (r : ℝ)^3 := by
  rw [card_cubicBox]
  have ht := Nat.pow_le_pow_left (show 2*r+1 ≤ 3*r by omega) 3
  rw [mul_pow] at ht
  exact_mod_cast ht

theorem coarse {K : ℝ} (hk : 0 ≤ K) (hc : Comparison K)
    {r R : ℕ} (hr : 1 ≤ r) (hs : r ≤ R) :
    bubble K R ≤ 730 * ((R : ℝ) / r)^3 * bubble K r := by
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have hb : 0 ≤ bubble K r := le_trans zero_le_one (bubble_one_le _ _)
  have he : (r : ℝ)^3 * (bubble K R - bubble K r) ≤ 729 * (R : ℝ)^3 * bubble K r := by
    unfold bubble
    rw [← Finset.sum_sdiff_eq_sub (cubicBox_mono 3 hs), Finset.mul_sum]
    calc
      _ ≤ ∑ _x ∈ cubicBox 3 R \ cubicBox 3 r, 27 * bubble K r := by
        apply Finset.sum_le_sum
        intro x hx
        have hnx := (Finset.mem_sdiff.mp hx).2
        exact pointwise_sq hk hc hr (fun h => hnx (cubicBox_mono 3 (Nat.sub_le r 1) h))
      _ = ((cubicBox 3 R \ cubicBox 3 r).card : ℝ) * (27 * bubble K r) := by simp
      _ ≤ (27 * (R : ℝ)^3) * (27 * bubble K r) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact le_trans (Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset))
          (card_estimate (hr.trans hs))
      _ = _ := by unfold bubble; ring
  have hle : (r : ℝ)^3 * bubble K r ≤ (R : ℝ)^3 * bubble K r :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr'.le (by exact_mod_cast hs) 3) hb
  rw [div_pow]
  field_simp
  nlinarith

theorem select_scales (h : 0 < Kχ)
    (hc : ∀ K, 0 ≤ K → K < Kχ → Comparison K)
    (bad : ¬ RelativeBubbleBound bubble Kχ) :
    ∃ K R, BubbleSequence bubble Kχ K R :=
  bubbleSequence_of_failure h (bubble_left h)
    (fun _ _ _ _ _ => lt_of_lt_of_le zero_lt_one (bubble_one_le _ _))
    (fun _ hk hs => subcritical_bounded hk hs)
    ⟨730, by norm_num, fun K hk hs _ _ hr hR => coarse hk (hc K hk hs) hr hR⟩ bad

theorem row_sq (K : ℝ) (r : ℕ) :
    row K r ^ 2 ≤ (cubicBox 3 r).card * bubble K r := by
  simpa [row, bubble] using
    Finset.sum_mul_sq_le_sq_mul_sq (cubicBox 3 r) (fun _ => (1 : ℝ)) (pair K 0)

end StrictIsing.Cubic
