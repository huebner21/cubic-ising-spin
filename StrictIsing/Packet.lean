import StrictIsing.QuadDef
import StrictIsing.Potential

/-! Rounding finite signed quadratures, allowing collisions of lattice sites.
The exact cancellation is imposed only on the unrounded kernel at the
finitely many reflected targets, before pushing the weights to the grid. -/
noncomputable section
namespace StrictIsing.Cubic
open Finset Filter
open scoped Classical Topology

structure Packet where
  labels : Finset Quad.Pt
  site : Quad.Pt → Site
  coeff : Quad.Pt → ℝ
  mirror : Site → Site

namespace Packet

def probe (p : Packet) : Probe :=
  ⟨p.labels.image p.site, fun x => ∑ i ∈ p.labels with p.site i = x, p.coeff i, p.mirror⟩

private theorem regroup (p : Packet) (w : Quad.Pt → ℝ) :
    (∑ x ∈ p.probe.U, ∑ i ∈ p.labels with p.site i = x, w i) = ∑ i ∈ p.labels, w i :=
  sum_fiberwise_of_maps_to (fun _ hi => mem_image_of_mem p.site hi) w

theorem push_sum (p : Packet) (f : Site → ℝ) :
    p.probe.sum f = ∑ i ∈ p.labels, p.coeff i * f (p.site i) := by
  refine Eq.trans ?_ (p.regroup (fun i => p.coeff i * f (p.site i)))
  apply sum_congr rfl
  intro x _
  change (∑ i ∈ p.labels with p.site i = x, p.coeff i) * f x = _
  rw [sum_mul]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

theorem variation (p : Packet) :
    ∑ x ∈ p.probe.U, |p.probe.w x| ≤ ∑ i ∈ p.labels, |p.coeff i| := by
  refine le_trans ?_ (p.regroup (fun i => |p.coeff i|)).le
  exact sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _

theorem rounded_potential (p : Packet) {r δ : ℝ} (y : Site) (g : Quad.Pt → ℝ)
    (cancel : ∑ i ∈ p.labels, p.coeff i * g i = 0)
    (err : ∀ i ∈ p.labels, |(separation (p.site i) y r)⁻¹ - g i| ≤ δ) :
    |p.probe.potential r y| ≤ (∑ i ∈ p.labels, |p.coeff i|) * δ := by
  have hid : p.probe.potential r y =
      ∑ i ∈ p.labels, p.coeff i * ((separation (p.site i) y r)⁻¹ - g i) := by
    simp only [mul_sub, sum_sub_distrib, cancel, sub_zero]
    simpa only [Probe.sum, Probe.potential, div_eq_mul_inv] using
      p.push_sum (fun x => (separation x y r)⁻¹)
  rw [hid, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (err i hi) (abs_nonneg _)

/-- It is sufficient to match one finite list of exterior kernels at
each scale. Both the list and the number of atoms may vary with n. -/
theorem sampled {p : ℕ → Packet} {R δ : ℕ → ℝ} {C l L : ℝ} {b c d : ℕ → Site}
    (hc : 0 < C) (hl : 0 < l) (hlL : l ≤ L)
    (hb : ∀ᶠ n in atTop, ∑ i ∈ (p n).labels, |(p n).coeff i| ≤ C)
    (hd : ∀ᶠ n in atTop, ∀ x ∈ (p n).probe.U, ∀ y ∈ (p n).probe.U,
      l ≤ separation x ((p n).mirror y) (R n) ∧ separation x ((p n).mirror y) (R n) ≤ L)
    (hδ : Tendsto δ atTop (𝓝 0)) (hn : ∀ n, 0 ≤ δ n)
    (hg : ∀ᶠ n in atTop, ∀ y ∈ (p n).probe.U, ∃ g : Quad.Pt → ℝ,
      (∑ i ∈ (p n).labels, (p n).coeff i * g i) = 0 ∧ ∀ i ∈ (p n).labels,
        |(separation ((p n).site i) ((p n).mirror y) (R n))⁻¹ - g i| ≤ δ n)
    (hs : SixApart R (fun n => (p n).probe.six (b n) (c n) (d n))) :
    Sampled R (fun n => (p n).probe) b c d := by
  refine Sampled.of_potentials hc hl hlL (hb.mono fun n h => (p n).variation.trans h) hd ?_ hs
  intro ε hε
  filter_upwards [hb,hg,hδ.eventually (gt_mem_nhds (div_pos hε hc))] with n hn' hg' hε'
  intro y hy
  obtain ⟨g,hg₀,hg₁⟩ := hg' y hy
  exact ((p n).rounded_potential _ g hg₀ hg₁).trans
    ((mul_le_mul_of_nonneg_right hn' (hn n)).trans
      ((mul_comm C _).le.trans ((lt_div_iff₀ hc).mp hε').le))

end Packet
end StrictIsing.Cubic
