import StrictIsing.Decay

noncomputable section
namespace StrictIsing.Cubic
open IsingModel.Ambient

/-- Uniform power saving expressed without rounding issues at the origin. -/
def StrictPower : Prop :=
  ∃ η D : ℝ, 0 < η ∧ η < 1 / 2 ∧ 0 < D ∧
    ∀ K, 0 ≤ K → K ≤ Kχ → ∀ r : ℕ, 1 ≤ r →
      (∀ x : Site, x ∉ cubicBox 3 (r-1) → (r : ℝ) ^ (1+η) * pair K 0 x ≤ D) ∧
      row K r ≤ D * (r : ℝ) ^ (2-η)

theorem power_of_relative
    (hc : ∀ K, 0 ≤ K → K ≤ Kχ → Comparison K)
    (bound : RelativeBubbleBound bubble Kχ) : StrictPower := by
  obtain ⟨δ,C,hδ,hδ',hC,est⟩ := bound
  refine ⟨δ/2, Real.sqrt (729*C), by positivity, by linarith, by positivity, ?_⟩
  intro K hk hkc r hr
  have hp : 0 < (r : ℝ) := by exact_mod_cast hr
  have hb : bubble K r ≤ 27 * C * (r : ℝ) ^ (1-δ) := by
    have hu := bubble_le_card hk 1
    norm_num at hu
    have ht := est K hk hkc 1 r le_rfl hr
    simp only [Nat.cast_one, div_one] at ht
    exact ht.trans ((mul_le_mul_of_nonneg_left hu (by positivity)).trans_eq (by ring))
  have hs : Real.sqrt (729*C) ^ 2 = 729*C := Real.sq_sqrt (by positivity)
  constructor
  · intro x hx
    apply le_of_sq_le_sq _ (by positivity)
    rw [hs, mul_pow, ← Real.rpow_mul_natCast hp.le, show
      (1+δ/2) * ((2 : ℕ) : ℝ) = 2 + δ by push_cast; ring]
    apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hp (1-δ))
    have ht := (pointwise_sq hk (hc K hk hkc) hr hx).trans
      (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 27))
    rw [← mul_assoc, ← Real.rpow_add hp, show 1 - δ + (2 + δ) = ((3 : ℕ) : ℝ)
      by push_cast; ring, Real.rpow_natCast]
    exact ht.trans_eq (by ring)
  · apply le_of_sq_le_sq _ (by positivity)
    have hnn := le_trans zero_le_one (bubble_one_le K r)
    refine (row_sq K r).trans ((mul_le_mul (card_estimate hr) hb hnn (by positivity)).trans ?_)
    rw [mul_pow (Real.sqrt _), hs, ← Real.rpow_mul_natCast hp.le,
      show (2-δ/2) * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) + (1-δ) by push_cast; ring,
      Real.rpow_add hp, Real.rpow_natCast]
    exact le_of_eq (by ring)

end StrictIsing.Cubic
