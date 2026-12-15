import StrictIsing.Model
import StrictIsing.Current

/-! The finite current representation is a hypothesis, free volume convergence is proved. -/
noncomputable section
namespace StrictIsing.Cubic
open Filter FourColour
open scoped symmDiff Classical Topology

def marks (a b c d : Site) : Finset Site := ({a} ∆ {b}) ∆ ({c} ∆ {d})

def deficit (K : ℝ) (a b c d : Site) : ℝ :=
  J (pair K) (moment K (marks a b c d)) a b c d

def FiniteCurrents (K : ℝ) (U : Finset Site) (a b c d : Site) : Prop :=
  ∀ᶠ n in atTop, Nonempty (Data ℕ ℕ Site U (fun x y => stage K ({x} ∆ {y}) n)
    (stage K (marks a b c d) n) a b c d)

variable {K : ℝ} {a b c d : Site} {U : Finset Site} {m h : ℝ}

theorem one_bubble (hK : 0 < K) (hf : FiniteCurrents K U a b c d)
    (hm : 0 ≤ m) (hr : Rows U (pair K) a b c d m h) :
    (U.card : ℝ) ^ 2 * m ^ 8 ≤
      8 * deficit K a b c d * h ^ 4 * (∑ z ∈ U, ∑ y ∈ U, pair K z y ^ 2) := by
  exact limit_bound (Gn := fun n x y => stage K ({x} ∆ {y}) n)
    (Mn := stage K (marks a b c d)) (fun x y => moment_limit hK ({x} ∆ {y}))
    (moment_limit hK _) hf hm hr (fun z _ y _ => (pair_bounds hK.le z y).1)

theorem deficit_upper (hK : 0 < K) (hf : FiniteCurrents K U a b c d) :
    deficit K a b c d ≤ pair K a b * pair K c d ∧
    deficit K a b c d ≤ pair K a c * pair K b d ∧
    deficit K a b c d ≤ pair K a d * pair K b c := by
  exact limit_upper (Gn := fun n x y => stage K ({x} ∆ {y}) n)
    (Mn := stage K (marks a b c d)) (G := pair K)
    (fun x y => moment_limit hK ({x} ∆ {y})) (moment_limit hK _) hf

theorem deficit_nonneg (hK : 0 < K) (hf : FiniteCurrents K U a b c d) :
    0 ≤ deficit K a b c d := by
  have hp := moment_limit hK (marks a b c d)
  let g : ℕ → Site → Site → ℝ := fun n x y => stage K ({x} ∆ {y}) n
  have hG : ∀ x y, Tendsto (fun n => g n x y) atTop (𝓝 (pair K x y)) :=
    fun x y => moment_limit hK _
  have ht : Tendsto (fun n => J (g n) (stage K (marks a b c d) n) a b c d)
      atTop (𝓝 (deficit K a b c d)) :=
    (((((hG a b).mul (hG c d)).add ((hG a c).mul (hG b d))).add
      ((hG a d).mul (hG b c))).sub hp).div_const 2
  apply ge_of_tendsto ht
  filter_upwards [hf] with n hn
  obtain ⟨A⟩ := hn
  rw [← A.connected.tsum_eq]
  exact tsum_nonneg (fun i => mul_nonneg (A.hw i) (A.D i).nonneg)

theorem deficit_lower {r C B s : ℝ}
    (hK : 0 < K) (hf : FiniteCurrents K U a b c d) (hu : U.Nonempty)
    (hs : 0 < s) (hr : 0 < r) (hc : 0 < C) (hb : 0 < B)
    (rows : Rows U (pair K) a b c d (r*s) (C*s))
    (bub : (∑ z ∈ U, ∑ y ∈ U, pair K z y ^ 2) ≤ (U.card : ℝ) ^ 2 * B * s ^ 2) :
    r ^ 8 / (8 * C ^ 4 * B) ≤ deficit K a b c d / s ^ 2 :=
  (scaled_lower hs hr hc hb hu (deficit_nonneg hK hf) bub
    (one_bubble hK hf (by positivity) rows)).2

end StrictIsing.Cubic
