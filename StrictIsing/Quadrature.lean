import StrictIsing.Six

/-! Uniform approximation of signed pair sums on separated sets. -/
noncomputable section
namespace StrictIsing.Cubic
open Filter Finset
open scoped symmDiff Classical Topology

/-- Entirely geometric data. The signed Newton sum tends to zero.
Both the number of sample points and their weights may vary. -/
structure NullRule {ι : Type*} (R : ℕ → ℝ) (s : ℕ → Finset ι)
    (w : ℕ → ι → ℝ) (x y : ℕ → ι → Site) : Prop where
  bounded : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∑ i ∈ s n, |w n i| ≤ C
  separated : ∃ l L : ℝ, 0 < l ∧ l ≤ L ∧ ∀ᶠ n in atTop, ∀ i ∈ s n,
    l ≤ separation (x n i) (y n i) (R n) ∧ separation (x n i) (y n i) (R n) ≤ L
  cancel : Tendsto (fun n => ∑ i ∈ s n, w n i / separation (x n i) (y n i) (R n))
    atTop (𝓝 0)

variable {K R h : ℕ → ℝ} {A : ℝ}

theorem NullRule.vanish {ι : Type*} {s : ℕ → Finset ι}
    {w : ℕ → ι → ℝ} {x y : ℕ → ι → Site} (rule : NullRule R s w x y)
    (hc : Coulomb K R h A) :
    Tendsto (fun n => (∑ i ∈ s n, w n i * pair (K n) (x n i) (y n i)) / h n)
      atTop (𝓝 0) := by
  obtain ⟨C,hC,hb⟩ := rule.bounded
  obtain ⟨l,L,hl,hlL,hs⟩ := rule.separated
  let d := fun n i => separation (x n i) (y n i) (R n)
  let err := fun n i => pair (K n) (x n i) (y n i) / h n - A / d n i
  have he : Tendsto (fun n => ∑ i ∈ s n, w n i * err n i) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr ?_
    intro ε hε
    have ep : 0 < ε/(2*C) := by positivity
    filter_upwards [hb,hs,hc l L _ hl hlL ep] with n hn hn' ha
    rw [Real.dist_eq, sub_zero]
    calc
      _ ≤ ∑ i ∈ s n, |w n i * err n i| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ s n, |w n i| * (ε/(2*C)) := by
        refine sum_le_sum (fun i hi => ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (ha _ _ (hn' i hi).1 (hn' i hi).2).le (abs_nonneg _)
      _ = (∑ i ∈ s n, |w n i|) * (ε/(2*C)) := (sum_mul ..).symm
      _ ≤ C * (ε/(2*C)) := mul_le_mul_of_nonneg_right hn ep.le
      _ < ε := by field_simp; linarith
  have hz : Tendsto (fun n => (∑ i ∈ s n, w n i * err n i) +
      A * (∑ i ∈ s n, w n i / d n i)) atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero] using he.add (rule.cancel.const_mul A)
  refine hz.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [mul_sum, ← sum_add_distrib, Finset.sum_div]
  refine sum_congr rfl fun i _ => ?_
  unfold err
  ring

def Probe.six (p : Probe) (b c d : Site) :=
  tripleMarks b c d ∆ tripleMarks (p.mirror b) (p.mirror c) (p.mirror d)

structure SixApart (R : ℕ → ℝ) (Q : ℕ → Finset Site) : Prop where
  apart : ∃ l L : ℝ, 0 < l ∧ l ≤ L ∧ ∀ᶠ n in atTop,
    (Q n).card = 6 ∧ ∀ i ∈ Q n, ∀ j ∈ Q n, i ≠ j →
      l ≤ separation i j (R n) ∧ separation i j (R n) ≤ L

theorem SixApart.wick {Q : ℕ → Finset Site} (q : SixApart R Q)
    (ha : 0 < A) (hc : Coulomb K R h A)
    (hk : ∀ᶠ n in atTop, 0 < K n) (hs : ∀ n, 0 < h n) :
    ∃ B : ℝ, ∀ᶠ n in atTop, moment (K n) (Q n) / (h n)^3 ≤ B := by
  obtain ⟨l,L,hl,hlL,ht⟩ := q.apart
  refine ⟨51 * (A/l + 1)^3, ?_⟩
  filter_upwards [ht, hk, hc l L 1 hl hlL one_pos] with n hn hk' he
  have hp := hs n
  have hb : ∀ i ∈ Q n, ∀ j ∈ Q n, i ≠ j → pair (K n) i j ≤ (A/l + 1)*h n := by
    intro i hi j hj hij
    obtain ⟨hd,hD⟩ := hn.2 i hi j hj hij
    apply (div_le_iff₀ hp).mp
    have hu := (abs_lt.mp (he _ _ hd hD)).2
    linarith [div_le_div_of_nonneg_left ha.le hl hd]
  rw [div_le_iff₀ (by positivity : 0 < h n ^ 3)]
  exact (free_six hk' (by positivity) (Q n) hn.1 hb).trans_eq (by ring)

/-- Requirements on a sequence of signed probes involving no spin correlations. -/
structure Sampled (R : ℕ → ℝ) (p : ℕ → Probe) (b c d : ℕ → Site) : Prop where
  reflected : NullRule R (fun n => (p n).U ×ˢ (p n).U)
    (fun n ij => (p n).w ij.1 * (p n).w ij.2)
    (fun _ ij => ij.1) (fun n ij => (p n).mirror ij.2)
  six : SixApart R (fun n => (p n).six (b n) (c n) (d n))

theorem Sampled.single_zero {p : ℕ → Probe} {b c d : ℕ → Site}
    (q : Sampled R p b c d) (hc : Coulomb K R h A) :
    Tendsto (fun n => (p n).single (K n) / h n) atTop (𝓝 0) := by
  simpa only [sum_product, Probe.single] using q.reflected.vanish hc

end StrictIsing.Cubic
