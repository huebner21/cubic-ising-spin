import StrictIsing.Endpoint

/-! Identification of the endpoint from the two conventional phase estimates.
The general sharpness, Gibbs-state classification and phase transition
theorems themselves are not part of this module. -/
noncomputable section
namespace StrictIsing.Cubic
open Filter

theorem Kχ_nonneg : 0 ≤ Kχ := by
  let S := {k : ℝ | 0 ≤ k ∧ Summable (pair k 0)}
  by_cases hb : BddAbove S
  · exact le_csSup hb (show (0:ℝ) ∈ S from ⟨le_rfl, summable_pair_zero 0⟩)
  · change 0 ≤ sSup S
    rw [Real.sSup_of_not_bddAbove hb]

theorem Kχ_eq_of_phases {c : ℝ}
    (below : ∀ k : ℝ, 0 ≤ k → k < c → Summable (pair k 0))
    (above : ∀ k : ℝ, c < k → ∃ m : ℝ, 0 < m ∧ ∀ z, m ≤ pair k 0 z) :
    Kχ = c := by
  let S := {k : ℝ | 0 ≤ k ∧ Summable (pair k 0)}
  have upper : c ∈ upperBounds S := by
    rintro k ⟨_,hs⟩
    by_contra! h
    obtain ⟨m,hm,hl⟩ := above k h
    have hcst : Summable (fun _ : Site => m) :=
      Summable.of_nonneg_of_le (fun _ => hm.le) hl hs
    exact hm.ne' (tendsto_nhds_unique tendsto_const_nhds hcst.tendsto_cofinite_zero)
  refine le_antisymm (csSup_le (show S.Nonempty from
    ⟨0,le_rfl,summable_pair_zero 0⟩) upper) ?_
  by_contra! h
  obtain ⟨k,hk,hkc⟩ := exists_between h
  have hp := Kχ_nonneg.trans hk.le
  exact hk.not_ge (le_csSup (show BddAbove S from ⟨c,upper⟩) ⟨hp,below k hp hkc⟩)

end StrictIsing.Cubic
