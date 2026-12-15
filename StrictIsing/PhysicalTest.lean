import StrictIsing.Linear
import StrictIsing.Anchors

/-! From separated Newton sums to the reflected test for actual Ising correlations. -/
noncomputable section
namespace StrictIsing.Cubic
open Filter Finset
open scoped Topology Classical

def disconnected (p : Probe) (k h : ℝ) (b c d : Site) :=
  p.linear k b / h * (pair k c d / h) +
  p.linear k c / h * (pair k b d / h) +
  p.linear k d / h * (pair k b c / h)

theorem split_probe (p : Probe) (k h : ℝ) (b c d : Site) :
    p.sum (fun x => deficit k x b c d / h^2) =
    (disconnected p k h b c d - p.mixed k b c d / h^2) / 2 := by
  simp only [Probe.sum, disconnected, Probe.linear, Probe.mixed, deficit, FourColour.J,
    Finset.sum_div, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  ring

variable {K R h : ℕ → ℝ} {A : ℝ} {p : ℕ → Probe}

theorem Sampled.patch
    (q : Sampled R p (fun n => -third (R n)) (fun _ => 0) (fun n => third (R n)))
    (ha : 0 < A) (hs : BubbleScales bubble Kχ K R h) (hc : Coulomb K R h A)
    (hk : ∀ᶠ n in atTop, 0 < K n)
    (hp : ∀ᶠ n in atTop, ∃ r : Site → ℤ, (p n).Plane (-third (R n)) 0 (third (R n)) r) :
    Nonempty (Patch (fun n => (p n).sum (moving K R h n))) := by
  have hh : ∀ n, 0 < h n := fun n => (hs.1 n).2.2.2
  obtain ⟨B,hB⟩ := q.six.wick ha hc hk hh
  let b := fun n => -third (R n)
  let c := fun _ : ℕ => (0 : Site)
  let d := fun n => third (R n)
  refine ⟨⟨fun n => (p n).mixed (K n) (b n) (c n) (d n) / h n ^ 2,
    fun n => (p n).single (K n) / h n,
    fun n => (p n).triple (K n) (b n) (c n) (d n) / h n ^ 3,
    fun n => disconnected (p n) (K n) (h n) (b n) (c n) (d n), B,
    Eventually.of_forall (fun n => split_probe _ _ _ _ _ _),
    q.single_zero hc, ?_, hB, ?_, ?_⟩⟩
  · have hl := q.linear_zero ha hc hk hh hp
    have hu := anchor_bound ha hs hc
    have hb := pair_product_zero (A := A) (x := c) (y := d) hs
      (hl b (by simp [b])) (hu.mono fun _ hv => hv.1)
    have h0 := pair_product_zero (A := A) (x := b) (y := d) hs
      (hl c (by simp [c])) (hu.mono fun _ hv => hv.2.1)
    have hd := pair_product_zero (A := A) (x := b) (y := c) hs
      (hl d (by simp [d])) (hu.mono fun _ hv => hv.2.2)
    simpa only [disconnected, add_zero] using (hb.add h0).add hd
  · filter_upwards [hk,hp] with n hn hm
    exact div_nonneg ((p n).schwarz hn _ _ _ hm.choose_spec).1 (hh n).le
  · filter_upwards [hk,hp] with n hn hm
    have hu := ((p n).schwarz hn _ _ _ hm.choose_spec).2
    rw [div_pow, div_mul_div_comm, show (h n ^ 2)^2 = h n * h n ^ 3 by ring]
    exact div_le_div_of_nonneg_right hu (mul_nonneg (hh n).le (pow_nonneg (hh n).le _))

end StrictIsing.Cubic
