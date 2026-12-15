import StrictIsing.Compact
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# From dyadic Fourier shells to compact spectral families

Each shell contributes to the normalized profile |p|² F(p). The series
is over all integer scales. Local majorants suffice for exchanging the
shell sum with limits. A finite set of shells controls an entire frequency
neighborhood, uniformly over every member of the family.

Shell estimates and extraction refer to the individual terms. No convergence
of full profiles and no compactness of the family are assumed.
-/

namespace StrictIsing

open Filter Set
open scoped Topology
noncomputable section

/-- A common summable majorant on a neighborhood of each nonzero frequency.
The neighborhood may shrink towards the excluded origin. -/
def LocalShellMajorant {ι : Type*} (S : ι → ℤ → NonzeroFrequency → ℝ) : Prop :=
  ∀ p : NonzeroFrequency, ∃ U ∈ 𝓝 p, ∃ B : ℤ → ℝ, Summable B ∧
    ∀ i k q, q ∈ U → ‖S i k q‖ ≤ B k

/-- Conditions on the terms of a dyadic expansion. The subsequence in
`extract` must realize one common member for every shell and frequency. -/
structure FourierShells {ι : Type*} (F : ι → ℝ → ℝ → ℝ → ℝ)
    (S : ι → ℤ → NonzeroFrequency → ℝ) : Prop where
  repr : ∀ i p, spectrumProfile (F i) p = ∑' k, S i k p
  majorant : LocalShellMajorant S
  equi : ∀ k, Equicontinuous (fun i => S i k)
  extract : ∀ u : ℕ → ι, ∃ (j : ι) (φ : ℕ → ℕ), StrictMono φ ∧
    ∀ k p, Tendsto (fun n => S (u (φ n)) k p) atTop (𝓝 (S j k p))

namespace FourierShells

variable {ι : Type*} {F : ι → ℝ → ℝ → ℝ → ℝ}
    {S : ι → ℤ → NonzeroFrequency → ℝ}

theorem absolute (H : FourierShells F S) (i : ι) (p : NonzeroFrequency) :
    Summable (fun k => ‖S i k p‖) := by
  obtain ⟨_, hU, B, hB, h⟩ := H.majorant p
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun k => h i k p (mem_of_mem_nhds hU)) hB

theorem bound (H : FourierShells F S) (p : NonzeroFrequency) :
    ∃ B, ∀ i, |spectrumProfile (F i) p| ≤ B := by
  obtain ⟨_, hU, B, hB, h⟩ := H.majorant p
  refine ⟨∑' k, B k, fun i => ?_⟩
  rw [← Real.norm_eq_abs, H.repr]
  exact (norm_tsum_le_tsum_norm (H.absolute i p)).trans
    ((H.absolute i p).tsum_le_tsum (fun k => h i k p (mem_of_mem_nhds hU)) hB)

/-- Uniform approximation near p by a common finite list of shells.
Both the member and the frequency may vary after the list is chosen. -/
theorem truncate (H : FourierShells F S) (p : NonzeroFrequency)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ U ∈ 𝓝 p, ∃ T : Finset ℤ, ∀ i q, q ∈ U →
      dist (spectrumProfile (F i) q) (∑ k ∈ T, S i k q) < ε := by
  obtain ⟨U, hU, B, hB, h⟩ := H.majorant p
  have ht := tendstoUniformlyOn_tsum
    (f := fun k (x : ι × NonzeroFrequency) => S x.1 k x.2)
    (s := (univ : Set ι) ×ˢ U) hB (fun k x hx => h x.1 k x.2 hx.2)
  obtain ⟨T, hT⟩ := (Metric.tendstoUniformlyOn_iff.mp ht ε hε).exists
  refine ⟨U, hU, T, fun i q hq => ?_⟩
  rw [H.repr]
  exact hT (i, q) ⟨mem_univ _, hq⟩

theorem finite_equi (H : FourierShells F S) (T : Finset ℤ) :
    Equicontinuous (fun i q => ∑ k ∈ T, S i k q) := by
  induction T using Finset.induction_on with
  | empty =>
    intro p
    rw [Metric.equicontinuousAt_iff_right]
    intro ε hε
    simp [hε]
  | @insert k T hk ih =>
    intro p
    rw [Metric.equicontinuousAt_iff_right]
    intro ε hε
    filter_upwards [Metric.equicontinuousAt_iff_right.mp (H.equi k p) _ (half_pos hε),
      Metric.equicontinuousAt_iff_right.mp (ih p) _ (half_pos hε)] with q hq hq' i
    rw [Finset.sum_insert hk, Finset.sum_insert hk]
    exact (dist_add_add_le _ _ _ _).trans_lt
      (by simpa only [add_halves] using add_lt_add (hq i) (hq' i))

theorem profile_equi (H : FourierShells F S) :
    Equicontinuous (fun i => spectrumProfile (F i)) := by
  intro p
  rw [Metric.equicontinuousAt_iff_right]
  intro ε hε
  have hε' : 0 < ε/3 := by positivity
  obtain ⟨U, hU, T, hT⟩ := H.truncate p hε'
  filter_upwards [hU, Metric.equicontinuousAt_iff_right.mp (H.finite_equi T p) _ hε']
    with q hq he i
  apply (dist_triangle4 _ (∑ k ∈ T, S i k p) (∑ k ∈ T, S i k q) _).trans_lt
  have hp := hT i p (mem_of_mem_nhds hU)
  have hq' := hT i q hq
  rw [dist_comm] at hq'
  linarith [he i]

/-- At each fixed nonzero frequency the common bound permits passage
from termwise convergence to convergence of the whole transform. -/
theorem tendsto_profile (H : FourierShells F S) {u : ℕ → ι} {j : ι}
    (p : NonzeroFrequency)
    (h : ∀ k, Tendsto (fun n => S (u n) k p) atTop (𝓝 (S j k p))) :
    Tendsto (fun n => spectrumProfile (F (u n)) p) atTop
      (𝓝 (spectrumProfile (F j) p)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε' : 0 < ε/3 := by positivity
  obtain ⟨U, hU, T, hT⟩ := H.truncate p hε'
  have hl : Tendsto (fun n => ∑ k ∈ T, S (u n) k p) atTop (𝓝 (∑ k ∈ T, S j k p)) :=
    tendsto_finset_sum T (fun k _ => h k)
  filter_upwards [Metric.tendsto_nhds.mp hl _ hε'] with n hn
  apply (dist_triangle4 _ (∑ k ∈ T, S (u n) k p) (∑ k ∈ T, S j k p) _).trans_lt
  have hi := hT (u n) p (mem_of_mem_nhds hU)
  have hj := hT j p (mem_of_mem_nhds hU)
  rw [dist_comm] at hj
  linarith

theorem closed (H : FourierShells F S) (u : ℕ → ι) (g : NonzeroFrequency → ℝ)
    (h : ∀ p, Tendsto (fun n => spectrumProfile (F (u n)) p) atTop (𝓝 (g p))) :
    ∃ j, spectrumProfile (F j) = g := by
  obtain ⟨j, φ, hφ, hlim⟩ := H.extract u
  refine ⟨j, funext fun p => ?_⟩
  exact tendsto_nhds_unique
    (H.tendsto_profile (u := u ∘ φ) p (fun k => hlim k p)) ((h p).comp hφ.tendsto_atTop)

theorem toPointwiseFamily (H : FourierShells F S)
    (hp : ∃ i x y z, 0 < x^2+y^2+z^2 ∧ 0 < normalizedDensity (F i) x y z)
    (hd : ∀ i (t : ℝ), 0 < t → ∃ j, ∀ x y z,
      normalizedDensity (F j) x y z = normalizedDensity (F i) (t*x) (t*y) (t*z)) :
    PointwiseFamily F :=
  ⟨H.bound, H.profile_equi, H.closed, hp, hd⟩

theorem exists_coulomb_member (H : FourierShells F S)
    (hp : ∃ i x y z, 0 < x^2+y^2+z^2 ∧ 0 < normalizedDensity (F i) x y z)
    (hd : ∀ i (t : ℝ), 0 < t → ∃ j, ∀ x y z,
      normalizedDensity (F j) x y z = normalizedDensity (F i) (t*x) (t*y) (t*z))
    (lines : ∀ i, MirrorLines (F i)) :
    ∃ i M, 0 < M ∧ ∀ x y z : ℝ, 0 < x^2+y^2+z^2 →
      F i x y z = M/(x^2+y^2+z^2) :=
  (H.toPointwiseFamily hp hd).exists_coulomb_member lines

end FourierShells

/-- Squared Euclidean frequency. This avoids square roots in dyadic estimates. -/
def frequencySquare (p : NonzeroFrequency) : ℝ :=
  p.val.1^2+p.val.2.1^2+p.val.2.2^2

theorem frequencySquare_pos (p : NonzeroFrequency) : 0 < frequencySquare p := p.property

theorem frequencySquare_continuous : Continuous frequencySquare := by
  unfold frequencySquare
  fun_prop

/-- Summability in both dyadic directions, including the small shells. -/
theorem quartic_geometric (D : ℝ) :
    Summable (fun k : ℤ => D * (1/4 : ℝ)^k.natAbs) := by
  have h := (summable_geometric_of_lt_one (r := (1/4 : ℝ))
    (by norm_num) (by norm_num)).mul_left D
  rw [summable_int_iff_summable_nat_and_neg]
  constructor <;> simpa using h

/-- The two regimes of the normalized shell estimate. If the squared
frequency is between r/2 and 2r, the right side is a geometric envelope. -/
theorem dyadic_envelope {r s : ℝ} (hr : 0 < r) (hs : s ∈ Ioo (r/2) (2*r)) (k : ℤ) :
    min ((4:ℝ)^k*s) ((4:ℝ)^k*s)⁻¹ ≤ (2*r + 2/r) * (1/4 : ℝ)^k.natAbs := by
  have hs' : 0 < s := lt_trans (by positivity) hs.1
  have hlo : s⁻¹ ≤ 2/r := by
    rw [← one_div, div_le_div_iff₀ hs' hr]
    linarith [hs.1]
  have hhi : s ≤ 2*r + 2/r := hs.2.le.trans (le_add_of_nonneg_right (by positivity))
  have hi : s⁻¹ ≤ 2*r + 2/r := hlo.trans (le_add_of_nonneg_left (by positivity))
  rcases Int.natAbs_eq k with hk | hk
  · apply (min_le_right _ _).trans
    conv_lhs => rw [hk, zpow_natCast, mul_inv_rev]
    rw [one_div, inv_pow]
    exact mul_le_mul_of_nonneg_right hi (by positivity)
  · apply (min_le_left _ _).trans
    conv_lhs => rw [hk, zpow_neg, zpow_natCast, mul_comm]
    rw [one_div, inv_pow]
    exact mul_le_mul_of_nonneg_right hhi (by positivity)

/-- If r = |p|², then 4^k r = (2^k |p|)². Thus the usual minimum
of a squared and inverse-squared bound implies local summability. -/
theorem LocalShellMajorant.of_dyadic {ι : Type*}
    {S : ι → ℤ → NonzeroFrequency → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ i k p, ‖S i k p‖ ≤ C * min ((4:ℝ)^k * frequencySquare p)
      ((4:ℝ)^k * frequencySquare p)⁻¹) :
    LocalShellMajorant S := by
  intro p
  let r := frequencySquare p
  have hr : 0 < r := frequencySquare_pos p
  have hU : Ioo (r/2) (2*r) ∈ 𝓝 (frequencySquare p) :=
    Ioo_mem_nhds (show r/2 < r by linarith) (show r < 2*r by linarith)
  refine ⟨_, frequencySquare_continuous.continuousAt.preimage_mem_nhds hU,
    _, quartic_geometric (C * (2*r + 2/r)), ?_⟩
  intro i k q hq
  rw [mul_assoc]
  exact (hb i k q).trans (mul_le_mul_of_nonneg_left
    (dyadic_envelope hr (s := frequencySquare q) hq k) hC)

/-- Convert a shell estimate before normalizing F to its estimate
after multiplying by the squared frequency r. -/
theorem normalize_shell_bound {r C a : ℝ} (hr : 0 < r) (hC : 0 ≤ C) (k : ℤ)
    (h : ‖a‖ ≤ C * (4:ℝ)^k * min 1 (((4:ℝ)^k*r)⁻¹^2)) :
    ‖r*a‖ ≤ C * min ((4:ℝ)^k*r) ((4:ℝ)^k*r)⁻¹ := by
  have hpos : 0 < (4:ℝ)^k*r := by positivity
  rw [norm_mul, Real.norm_of_nonneg hr.le]
  apply (mul_le_mul_of_nonneg_left h hr.le).trans
  rw [mul_min_of_nonneg _ _ hC]
  apply le_min
  · have hl := mul_le_mul_of_nonneg_left (min_le_left (1:ℝ) (((4:ℝ)^k*r)⁻¹^2))
      (show 0 ≤ C * (4:ℝ)^k by positivity)
    apply (mul_le_mul_of_nonneg_left hl hr.le).trans
    exact le_of_eq (by ring)
  · have hh := mul_le_mul_of_nonneg_left (min_le_right (1:ℝ) (((4:ℝ)^k*r)⁻¹^2))
      (show 0 ≤ C * (4:ℝ)^k by positivity)
    apply (mul_le_mul_of_nonneg_left hh hr.le).trans
    calc
      _ = C * (((4:ℝ)^k*r) * ((4:ℝ)^k*r)⁻¹) * ((4:ℝ)^k*r)⁻¹ := by ring
      _ ≤ _ := by rw [mul_inv_cancel₀ hpos.ne', mul_one]

open MeasureTheory

/-- An integral model for individual normalized shells. A is the spatial
amplitude after multiplication by the cutoff at scale k. K is the
Fourier kernel including the factor |p|². -/
def shellIntegral {X ι : Type*} [MeasurableSpace X] (μ : Measure X)
    (A : ι → ℤ → X → ℝ) (K : NonzeroFrequency → X → ℝ)
    (i : ι) (k : ℤ) (p : NonzeroFrequency) : ℝ :=
  ∫ x, A i k x * K p x ∂μ

/-- The domination can depend on the shell. Its integral need not be
summable over k, since cancellation in the transform controls large k. -/
structure ShellData {X ι : Type*} [MeasurableSpace X] (μ : Measure X)
    (A : ι → ℤ → X → ℝ) (K : NonzeroFrequency → X → ℝ) : Prop where
  kernel_meas : ∀ p, AEStronglyMeasurable (K p) μ
  kernel_cont : ∀ x, Continuous (fun p => K p x)
  kernel_bound : ∀ p x, ‖K p x‖ ≤ frequencySquare p
  amp_meas : ∀ i k, AEStronglyMeasurable (A i k) μ
  dom : ∀ k, ∃ B : X → ℝ, Integrable B μ ∧ ∀ i, ∀ᵐ x ∂μ, ‖A i k x‖ ≤ B x

namespace ShellData

variable {X ι : Type*} [MeasurableSpace X] {μ : Measure X}
    {A : ι → ℤ → X → ℝ} {K : NonzeroFrequency → X → ℝ}

theorem integrable (H : ShellData μ A K) (i : ι) (k : ℤ) (p : NonzeroFrequency) :
    Integrable (fun x => A i k x * K p x) μ := by
  obtain ⟨B, hB, h⟩ := H.dom k
  apply (hB.mul_const (frequencySquare p)).mono'
    ((H.amp_meas i k).mul (H.kernel_meas p))
  filter_upwards [h i] with x hx
  rw [Pi.mul_apply, norm_mul]
  exact mul_le_mul hx (H.kernel_bound p x) (norm_nonneg _) ((norm_nonneg _).trans hx)

/-- Dominated convergence on one spatial shell gives convergence of
its transform whenever the amplitudes converge almost everywhere. -/
theorem tendsto (H : ShellData μ A K) {u : ℕ → ι} {j : ι} (k : ℤ)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => A (u n) k x) atTop (𝓝 (A j k x)))
    (p : NonzeroFrequency) :
    Tendsto (fun n => shellIntegral μ A K (u n) k p) atTop
      (𝓝 (shellIntegral μ A K j k p)) := by
  obtain ⟨B, hB, h⟩ := H.dom k
  refine tendsto_integral_of_dominated_convergence
    (F := fun n x => A (u n) k x * K p x) (f := fun x => A j k x * K p x)
    (fun x => B x * frequencySquare p)
    (fun n => (H.integrable (u n) k p).aestronglyMeasurable)
    (hB.mul_const _) ?_ ?_
  · intro n
    filter_upwards [h (u n)] with x hx
    rw [norm_mul]
    exact mul_le_mul hx (H.kernel_bound p x) (norm_nonneg _) ((norm_nonneg _).trans hx)
  · filter_upwards [hlim] with x hx
    exact hx.mul_const (K p x)

/-- A second dominated-convergence argument gives an equicontinuity
estimate independent of the index i, for each fixed shell. -/
theorem equi (H : ShellData μ A K) (k : ℤ) :
    Equicontinuous (fun i => shellIntegral μ A K i k) := by
  obtain ⟨B, hB, h⟩ := H.dom k
  intro p
  let D := fun q x => ‖B x‖ * ‖K p x - K q x‖
  let E := fun x => ‖B x‖ * (3 * frequencySquare p)
  have he : Integrable E μ := hB.norm.mul_const _
  have hm (q) : AEStronglyMeasurable (D q) μ :=
    hB.norm.aestronglyMeasurable.mul ((H.kernel_meas p).sub (H.kernel_meas q)).norm
  have hp := frequencySquare_pos p
  have hu : ∀ᶠ q in 𝓝 p, frequencySquare q < 2 * frequencySquare p :=
    frequencySquare_continuous.continuousAt.eventually_lt continuousAt_const
      (show frequencySquare p < 2 * frequencySquare p by linarith)
  have hh : ∀ᶠ q in 𝓝 p, ∀ᵐ x ∂μ, ‖D q x‖ ≤ E x := by
    filter_upwards [hu] with q hq
    filter_upwards with x
    unfold E D
    rw [norm_mul, norm_norm, norm_norm]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    linarith [norm_sub_le (K p x) (K q x), H.kernel_bound p x, H.kernel_bound q x]
  have hzero : Tendsto (fun q => ∫ x, D q x ∂μ) (𝓝 p) (𝓝 0) := by
    have hl := tendsto_integral_filter_of_dominated_convergence
      (l := 𝓝 p) (F := D) (f := fun _ => (0:ℝ)) E (Eventually.of_forall hm) hh he
    rw [integral_zero] at hl
    apply hl
    filter_upwards with x
    have hcont : Continuous (fun q => D q x) :=
      continuous_const.mul (continuous_const.sub (H.kernel_cont x)).norm
    simpa [D] using hcont.tendsto p
  rw [Metric.equicontinuousAt_iff_right]
  intro ε hε
  filter_upwards [hh, hzero.eventually (gt_mem_nhds hε)] with q hq hεq i
  have hD : Integrable (D q) μ := he.mono' (hm q) hq
  unfold shellIntegral
  rw [dist_eq_norm, ← integral_sub (H.integrable i k p) (H.integrable i k q)]
  apply lt_of_le_of_lt (norm_integral_le_of_norm_le hD _) hεq
  filter_upwards [h i] with x hx
  rw [← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_right (hx.trans (Real.le_norm_self _)) (norm_nonneg _)

end ShellData

/-- The real Fourier kernel for reflection-symmetric spatial data. -/
def shellCos (p : NonzeroFrequency) (x : ℝ × ℝ × ℝ) : ℝ :=
  Real.cos (p.val.1*x.1 + p.val.2.1*x.2.1 + p.val.2.2*x.2.2)

def weightedCos (p : NonzeroFrequency) (x : ℝ × ℝ × ℝ) : ℝ :=
  frequencySquare p * shellCos p x

theorem cosine_data {ι : Type*} {μ : Measure (ℝ × ℝ × ℝ)}
    {A : ι → ℤ → (ℝ × ℝ × ℝ) → ℝ}
    (hm : ∀ i k, AEStronglyMeasurable (A i k) μ)
    (hd : ∀ k, ∃ B : (ℝ × ℝ × ℝ) → ℝ, Integrable B μ ∧ ∀ i, ∀ᵐ x ∂μ, ‖A i k x‖ ≤ B x) :
    ShellData μ A weightedCos := by
  refine ⟨?_, ?_, ?_, hm, hd⟩
  · intro p
    have hc : Continuous (weightedCos p) := by
      unfold weightedCos shellCos
      fun_prop
    exact hc.aestronglyMeasurable
  · intro x
    unfold weightedCos shellCos
    apply frequencySquare_continuous.mul
    fun_prop
  · intro p x
    unfold weightedCos shellCos
    rw [norm_mul, Real.norm_of_nonneg (frequencySquare_pos p).le, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (frequencySquare_pos p).le (Real.abs_cos_le_one _)

/-- A common subsequence for all cutoff amplitudes is enough for the
integral model. It follows from a pointwise bounded, locally equicontinuous
spatial family closed under convergence on compact sets. The spatial
domain X can be punctured space. The cutoff representation only needs
to hold almost everywhere, so it need not assign a spatial value at zero. -/
theorem cutoff_extract {X Y ι : Type*} [TopologicalSpace X]
    [TopologicalSpace.SeparableSpace X] [Nonempty X] [MeasurableSpace Y]
    {μ : Measure Y} {f : ι → X → ℝ} {A : ι → ℤ → Y → ℝ}
    (hb : ∀ x, ∃ B, ∀ i, |f i x| ≤ B)
    (he : Equicontinuous f)
    (hcl : ∀ (u : ℕ → ι) (g : X → ℝ), Continuous g →
      (∀ L : Set X, IsCompact L → TendstoUniformlyOn (f ∘ u) g atTop L) → ∃ j, f j = g)
    (ha : ∀ k, ∀ᵐ y ∂μ, ∃ (x : X) (c : ℝ), ∀ i, A i k y = c * f i x)
    (u : ℕ → ι) :
    ∃ (j : ι) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ k, ∀ᵐ y ∂μ, Tendsto (fun n => A (u (φ n)) k y) atTop (𝓝 (A j k y)) := by
  obtain ⟨g, _, φ, hφ, h⟩ := profile_extract hb he u
  obtain ⟨j, hj⟩ := profile_closed_of_compact_convergence he hcl (u ∘ φ) g h
  refine ⟨j, φ, hφ, fun k => ?_⟩
  filter_upwards [ha k] with y hy
  obtain ⟨x, c, hx⟩ := hy
  simp only [hx, hj]
  exact (h x).const_mul c

/-- Start from cosine transforms of the cutoff amplitudes. Spatial
subsequence convergence and a per-shell bound yield the spectral family
inputs. The identity reconstructing the density is assumed off zero. -/
theorem fourierShells_of_cosine {ι : Type*} {F : ι → ℝ → ℝ → ℝ → ℝ}
    {μ : Measure (ℝ × ℝ × ℝ)} {A : ι → ℤ → (ℝ × ℝ × ℝ) → ℝ}
    (hm : ∀ i k, AEStronglyMeasurable (A i k) μ)
    (hd : ∀ k, ∃ B : (ℝ × ℝ × ℝ) → ℝ, Integrable B μ ∧ ∀ i, ∀ᵐ x ∂μ, ‖A i k x‖ ≤ B x)
    (he : ∀ u : ℕ → ι, ∃ (j : ι) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ k, ∀ᵐ x ∂μ, Tendsto (fun n => A (u (φ n)) k x) atTop (𝓝 (A j k x)))
    (hr : ∀ i (p : NonzeroFrequency), F i p.val.1 p.val.2.1 p.val.2.2 =
      ∑' k, ∫ x, A i k x * shellCos p x ∂μ)
    {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ i k p, ‖∫ x, A i k x * shellCos p x ∂μ‖ ≤
      C * (4:ℝ)^k * min 1 (((4:ℝ)^k * frequencySquare p)⁻¹^2)) :
    FourierShells F (shellIntegral μ A weightedCos) := by
  have H := cosine_data hm hd
  have ident (i : ι) (k : ℤ) (p : NonzeroFrequency) :
      shellIntegral μ A weightedCos i k p =
        frequencySquare p * ∫ x, A i k x * shellCos p x ∂μ := by
    unfold shellIntegral weightedCos
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    ring
  refine ⟨?_, LocalShellMajorant.of_dyadic hC ?_, H.equi, ?_⟩
  · intro i p
    change frequencySquare p * F i p.val.1 p.val.2.1 p.val.2.2 = _
    rw [hr i p, ← tsum_mul_left]
    exact tsum_congr fun k => (ident i k p).symm
  · intro i k p
    rw [ident]
    exact normalize_shell_bound (frequencySquare_pos p) hC k (hb i k p)
  · intro u
    obtain ⟨j, φ, hφ, h⟩ := he u
    exact ⟨j, φ, hφ, fun k p => H.tendsto (u := u ∘ φ) k (h k) p⟩


end
end StrictIsing
