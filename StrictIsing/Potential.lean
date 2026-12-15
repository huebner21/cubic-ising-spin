import StrictIsing.Quadrature

/-!
## Checking a signed probe by one-variable Newton potentials

Uniformly small potentials on reflected targets imply cancellation of the
reflected double sum. A finite-net criterion below reduces uniformity to
pointwise limits on finitely many target sequences at each fixed accuracy.
-/
noncomputable section
namespace StrictIsing.Cubic
open Filter Finset
open scoped Topology Classical

def Probe.potential (p : Probe) (R : ℝ) (y : Site) :=
  ∑ x ∈ p.U, p.w x / separation x y R

variable {R : ℕ → ℝ} {p : ℕ → Probe} {b c d : ℕ → Site} {C l L : ℝ}

/-- The signed weights need only bounded total variation. -/
theorem Sampled.of_potentials (hc : 0 < C) (hl : 0 < l) (hlL : l ≤ L)
    (hb : ∀ᶠ n in atTop, ∑ x ∈ (p n).U, |(p n).w x| ≤ C)
    (hd : ∀ᶠ n in atTop, ∀ x ∈ (p n).U, ∀ y ∈ (p n).U,
      l ≤ separation x ((p n).mirror y) (R n) ∧ separation x ((p n).mirror y) (R n) ≤ L)
    (hp : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ y ∈ (p n).U,
      |(p n).potential (R n) ((p n).mirror y)| ≤ ε)
    (hs : SixApart R (fun n => (p n).six (b n) (c n) (d n))) : Sampled R p b c d := by
  refine ⟨⟨⟨C^2, by positivity, ?_⟩, ⟨l,L,hl,hlL,?_⟩, ?_⟩,hs⟩
  · filter_upwards [hb] with n hn
    rw [sum_product]
    simp only [abs_mul, ← mul_sum, ← sum_mul]
    rw [← sq]
    exact pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) hn _
  · filter_upwards [hd] with n hn
    intro t ht
    exact hn _ (mem_product.mp ht).1 _ (mem_product.mp ht).2
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    let δ := ε / (2*C)
    have hδ : 0 < δ := by unfold δ; positivity
    filter_upwards [hb,hp δ hδ] with n hn he
    rw [Real.dist_eq, sub_zero, sum_product, sum_comm]
    have eq (y : Site) : (∑ x ∈ (p n).U,
        (p n).w x * (p n).w y / separation x ((p n).mirror y) (R n)) =
        (p n).w y * (p n).potential (R n) ((p n).mirror y) := by
      unfold Probe.potential
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    simp_rw [eq]
    refine lt_of_le_of_lt (abs_sum_le_sum_abs _ _) ?_
    calc
      _ ≤ ∑ y ∈ (p n).U, |(p n).w y| * δ := by
        refine sum_le_sum fun y hy => ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (he y hy) (abs_nonneg _)
      _ = (∑ y ∈ (p n).U, |(p n).w y|) * δ := (sum_mul ..).symm
      _ ≤ C * δ := mul_le_mul_of_nonneg_right hn hδ.le
      _ < ε := by unfold δ; field_simp; linarith

private theorem triangle {r : ℝ} (hr : 0 < r) (x y z : Site) :
    separation x z r ≤ separation x y r + separation y z r := by
  let f (i : Fin 3) : ℝ := x i - (y i : ℝ)
  let g (i : Fin 3) : ℝ := y i - (z i : ℝ)
  have hf : 0 ≤ ∑ i, f i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  have hg : 0 ≤ ∑ i, g i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  have he : (∑ i, ((x i : ℝ) - z i) ^ 2) =
      (∑ i, f i ^ 2) + (∑ i, g i ^ 2) + 2 * ∑ i, f i * g i := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by unfold f g; ring
  have hh : (∑ i, f i * g i) ≤ Real.sqrt (∑ i, f i ^ 2) * Real.sqrt (∑ i, g i ^ 2) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt hf, Real.sq_sqrt hg]
    exact sum_mul_sq_le_sq_mul_sq _ _ _
  unfold separation
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ hr.le
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity, ?_⟩
  change _ ≤ (Real.sqrt (∑ i, f i ^ 2) + Real.sqrt (∑ i, g i ^ 2)) ^ 2
  rw [he, add_sq, Real.sq_sqrt hf, Real.sq_sqrt hg]
  linarith only [hh]

private theorem symm_sep (x y : Site) (r : ℝ) : separation x y r = separation y x r := by
  unfold separation
  have he : (∑ i, ((x i : ℝ) - y i)^2) = ∑ i, ((y i : ℝ) - x i)^2 :=
    sum_congr rfl fun _ _ => by ring
  rw [he]

private theorem weighted_diff {a b δ : ℝ} (hl : 0 < l) (ha : l ≤ a)
    (hd : δ ≤ l / 2) (h₁ : a ≤ b + δ) (h₂ : b ≤ a + δ) (w : ℝ) :
    |w/a - w/b| ≤ |w| * (δ / (l * (l / 2))) := by
  have ha' := hl.trans_le ha
  have hb : l/2 ≤ b := by linarith
  have hb' : 0 < b := by linarith
  have hn : |b-a| ≤ δ := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [div_sub_div _ _ ha'.ne' hb'.ne', mul_comm a w, ← mul_sub, abs_div, abs_mul,
    abs_of_pos (mul_pos ha' hb'), mul_div_assoc]
  exact mul_le_mul_of_nonneg_left
    (div_le_div₀ ((abs_nonneg _).trans hn) hn (by positivity)
      (mul_le_mul ha hb (by positivity) ha'.le)) (abs_nonneg _)

private theorem potential_diff {r δ : ℝ} (hr : 0 < r) (hl : 0 < l)
    (p : Probe) (hb : ∑ x ∈ p.U, |p.w x| ≤ C) (y z : Site)
    (hs : ∀ x ∈ p.U, l ≤ separation x y r) (hd : δ ≤ l / 2)
    (ht : separation y z r ≤ δ) :
    |p.potential r y - p.potential r z| ≤ C * (δ / (l * (l/2))) := by
  have hp : 0 ≤ δ := le_trans (show 0 ≤ separation y z r from by unfold separation; positivity) ht
  unfold Probe.potential
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hb (show 0 ≤ δ / (l * (l/2)) by positivity))
  rw [sum_mul]
  refine sum_le_sum fun x hx => weighted_diff hl (hs x hx) hd ?_ ?_ _
  · exact (triangle hr x z y).trans (add_le_add le_rfl ((symm_sep z y r).le.trans ht))
  · exact (triangle hr x y z).trans (add_le_add le_rfl ht)

/-- For every mesh tolerance there are finitely many moving evaluation
points covering the reflected support. Cancellation at each of these
points is only a single sum, with no uniformity in the tolerance. -/
def PotentialNet (R : ℕ → ℝ) (p : ℕ → Probe) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ t : Finset (ℕ → Site),
    (∀ v ∈ t, Tendsto (fun n => (p n).potential (R n) (v n)) atTop (𝓝 0)) ∧
    ∀ᶠ n in atTop, ∀ y ∈ (p n).U, ∃ v ∈ t, separation ((p n).mirror y) (v n) (R n) ≤ δ

/-- Converts one-variable cancellation on finite nets directly to the
sampling condition used in the Ising argument. -/
theorem Sampled.of_net (hr : ∀ n, 0 < R n) (hc : 0 < C) (hl : 0 < l) (hlL : l ≤ L)
    (hb : ∀ᶠ n in atTop, ∑ x ∈ (p n).U, |(p n).w x| ≤ C)
    (hd : ∀ᶠ n in atTop, ∀ x ∈ (p n).U, ∀ y ∈ (p n).U,
      l ≤ separation x ((p n).mirror y) (R n) ∧ separation x ((p n).mirror y) (R n) ≤ L)
    (net : PotentialNet R p)
    (hs : SixApart R (fun n => (p n).six (b n) (c n) (d n))) : Sampled R p b c d := by
  refine Sampled.of_potentials hc hl hlL hb hd ?_ hs
  intro ε hε
  let δ := min (l/2) ((ε/2) * (l*(l/2)) / C)
  have hδ : 0 < δ := by unfold δ; positivity
  have he : C * (δ / (l * (l/2))) ≤ ε/2 := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm C]
    exact (le_div_iff₀ hc).mp (min_le_right _ _)
  obtain ⟨t,ht,cover⟩ := net δ hδ
  have hu : ∀ᶠ n in atTop, ∀ v ∈ t, |(p n).potential (R n) (v n)| < ε/2 := by
    apply (Filter.eventually_all_finset t).mpr
    intro v hv
    simpa only [Real.dist_eq, sub_zero] using
      (Metric.tendsto_nhds.mp (ht v hv) (ε/2) (by positivity))
  filter_upwards [hb, hd, cover, hu] with n hn hsep hcover small
  intro y hy
  obtain ⟨v,hv,dist⟩ := hcover y hy
  have hz := (potential_diff (hr n) hl (p n) hn _ _
    (fun x hx => (hsep x hx y hy).1) (show δ ≤ l/2 from min_le_left _ _) dist).trans he
  exact (abs_le.mpr ⟨by linarith [(abs_le.mp hz).1, (abs_lt.mp (small v hv)).1],
    by linarith [(abs_le.mp hz).2, (abs_lt.mp (small v hv)).2]⟩)

end StrictIsing.Cubic
