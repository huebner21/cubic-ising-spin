import StrictIsing.SameScale

/-!
## Spatial subsequences for normalized two-point functions

The comparison and bubble bounds control the samples even though the
piecewise constant extensions need not be continuous. The extraction uses
only eventual (tail) equicontinuity, first on a countable dense set and
then on the whole punctured space. Norms on real triples are max norms.
-/

noncomputable section
namespace StrictIsing.Cubic
open Filter IsingModel.Ambient
open scoped Topology Classical

abbrev Punctured := {x : Fin 3 → ℝ // x ≠ 0}

def grid (R : ℝ) (x : Punctured) : Site := fun i => ⌊R * x.val i⌋

def sample (K R h : ℕ → ℝ) (n : ℕ) (x : Punctured) : ℝ :=
  pair (K n) 0 (grid (R n) x) / h n

theorem grid_outer {d R : ℝ} (hd : 0 < d) (hR : 0 < R)
    (hr : 1 ≤ ⌊d * R⌋₊) {x : Punctured} (hx : d ≤ ‖x.val‖) :
    grid R x ∉ cubicBox 3 (⌊d * R⌋₊ - 1) := by
  intro hin
  apply hx.not_gt
  refine (pi_norm_lt_iff hd).mpr ?_
  intro i
  have hb := mem_cubicBox.mp hin i
  have hb' : -((⌊d * R⌋₊ : ℝ) - 1) ≤ (⌊R * x.val i⌋ : ℝ) ∧
      (⌊R * x.val i⌋ : ℝ) ≤ (⌊d * R⌋₊ : ℝ) - 1 := by
    rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub hr]
    exact_mod_cast hb
  have hm := Nat.floor_le (mul_pos hd hR).le
  rw [Real.norm_eq_abs, abs_lt]
  constructor
  · apply lt_of_mul_lt_mul_left _ hR.le
    nlinarith [Int.floor_le (R * x.val i), hb'.1]
  · apply lt_of_mul_lt_mul_left _ hR.le
    nlinarith [Int.lt_floor_add_one (R * x.val i), hb'.2]

private theorem outer_algebra {p d R h r : ℝ}
    (hd : 0 < d) (hR : 0 < R) (hh : 0 < h) (hr : d * R / 2 ≤ r)
    (hbound : r ^ 3 * p ^ 2 ≤ 27 * (2 * d * (R ^ 3 * h ^ 2))) :
    p / h ≤ 21 / d := by
  have hsmall := (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) hr 3) (sq_nonneg p)).trans hbound
  have hsq : (d * p) ^ 2 ≤ (21 * h) ^ 2 := by
    apply le_of_mul_le_mul_left _ (show 0 < d * R ^ 3 by positivity)
    have hpos : 0 ≤ d * R ^ 3 * h ^ 2 := by positivity
    linarith
  rw [div_le_div_iff₀ hh hd, mul_comm p d]
  exact le_of_sq_le_sq hsq (by positivity)

/-- Outside any fixed scaled cube, the entire sampled tail is bounded
by 21 times the inverse radius. There is no upper cutoff on the radius. -/
theorem sample_outer {K R h : ℕ → ℝ} (seq : BubbleScales bubble Kχ K R h)
    (cmp : ∀ k, 0 ≤ k → k < Kχ → Comparison k) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ n in atTop, ∀ x : Punctured, d ≤ ‖x.val‖ →
      0 ≤ sample K R h n x ∧ sample K R h n x ≤ 21 / d := by
  have ht := seq.2.1.const_mul_atTop hd
  filter_upwards [seq.2.2 d hd (2*d) (by linarith),
    ht.eventually (eventually_ge_atTop 2)] with n hb hge
  obtain ⟨hk, hkc, hR, hh⟩ := seq.1 n
  have hr : 1 ≤ ⌊d * R n⌋₊ := Nat.le_floor (by norm_num; linarith)
  have he : d * R n / 2 ≤ (⌊d * R n⌋₊ : ℝ) := by
    linarith [Nat.lt_floor_add_one (d * R n)]
  intro x hx
  refine ⟨div_nonneg (pair_bounds hk _ _).1 hh.le, ?_⟩
  apply outer_algebra hd hR hh he
  refine (pointwise_sq hk (cmp _ hk hkc) hr (grid_outer hd hR hr hx)).trans ?_
  exact mul_le_mul_of_nonneg_left ((div_lt_iff₀ (by positivity)).mp hb).le (by norm_num)

theorem grid_inner {R : ℝ} (hR : 24 ≤ R)
    {x : Punctured} (hx : ‖x.val‖ ≤ 1 / 12) :
    grid R x ∈ cubicBox 3 (⌊(1 / 2 : ℝ) * R⌋₊ / 3) := by
  let r := ⌊(1 / 2 : ℝ) * R⌋₊
  have hm : (r : ℝ) ≤ 3 * ((r/3 : ℕ) : ℝ) + 2 := by
    exact_mod_cast (show r ≤ 3 * (r/3) + 2 by omega)
  have he : R / 12 + 1 ≤ ((r/3 : ℕ) : ℝ) := by
    have hh : (1 / 2 : ℝ) * R < (r : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  apply mem_cubicBox.mpr
  intro i
  have hb := (norm_le_pi_norm x.val i).trans hx
  rw [Real.norm_eq_abs, abs_le] at hb
  have hp : 0 ≤ R := by linarith
  have h₁ := mul_le_mul_of_nonneg_left hb.1 hp
  have h₂ := mul_le_mul_of_nonneg_left hb.2 hp
  have hl : -((r/3 : ℕ) : ℝ) ≤ (⌊R * x.val i⌋ : ℝ) := by
    linarith [Int.lt_floor_add_one (R * x.val i)]
  have hu : (⌊R * x.val i⌋ : ℝ) ≤ ((r/3 : ℕ) : ℝ) := by
    linarith [Int.floor_le (R * x.val i)]
  change -((r/3 : ℕ) : ℤ) ≤ ⌊R * x.val i⌋ ∧ ⌊R * x.val i⌋ ≤ ((r/3 : ℕ) : ℤ)
  constructor
  · apply (Int.cast_le (R := ℝ)).mp
    simpa only [Int.cast_neg, Int.cast_natCast] using hl
  · apply (Int.cast_le (R := ℝ)).mp
    simpa only [Int.cast_natCast] using hu

/-- An entire inner cube dominates the square mass of the exterior
annulus. Thus nonvanishing does not depend on convergence of Riemann sums. -/
theorem annular_upper {k : ℝ} (hk : 0 ≤ k) (hc : Comparison k)
    {r R : ℕ} (hr : 1 ≤ r) (hle : r ≤ R)
    {y : Site} (hy : y ∈ cubicBox 3 (r / 3)) :
    bubble k R - bubble k r ≤ 27 * (R : ℝ) ^ 3 * pair k 0 y ^ 2 := by
  unfold bubble
  rw [← Finset.sum_sdiff_eq_sub (cubicBox_mono 3 hle)]
  calc
    _ ≤ ∑ _x ∈ cubicBox 3 R \ cubicBox 3 r, pair k 0 y ^ 2 := by
      apply Finset.sum_le_sum
      intro x hx
      have hnx := (Finset.mem_sdiff.mp hx).2
      exact pow_le_pow_left₀ (pair_bounds hk _ _).1
        (hc r hr x (fun h => hnx (cubicBox_mono 3 (Nat.sub_le r 1) h)) y hy) _
    _ = ((cubicBox 3 R \ cubicBox 3 r).card : ℝ) * pair k 0 y ^ 2 := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)).trans
        (card_estimate (hr.trans hle))) (sq_nonneg _)

/-- The selected normalization forces a uniform lower bound on all samples
in a fixed punctured cube. -/
theorem sample_inner {K h : ℕ → ℝ} {R : ℕ → ℕ} (seq : BubbleSequence bubble Kχ K R)
    (norm : ∀ n, (R n : ℝ) ^ 3 * h n ^ 2 = bubble (K n) (R n))
    (sc : BubbleScales bubble Kχ K (fun n => R n) h)
    (cmp : ∀ k, 0 ≤ k → k < Kχ → Comparison k) :
    ∀ᶠ n in atTop, ∀ x : Punctured, ‖x.val‖ ≤ 1 / 12 →
      1 / 9 ≤ sample K (fun i => R i) h n x := by
  filter_upwards [seq.annularMass (a := 1 / 2) (c := 1 / 3) (by norm_num) (by norm_num),
    sc.2.1.eventually (eventually_ge_atTop 24)] with n hb hge
  obtain ⟨hk, hkc, hR, hB⟩ := seq.1 n
  have hr : 1 ≤ ⌊(1 / 2 : ℝ) * R n⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hle : ⌊(1 / 2 : ℝ) * R n⌋₊ ≤ R n := by
    apply Nat.cast_le (α := ℝ) |>.mp
    exact (Nat.floor_le (by positivity)).trans (by linarith)
  intro x hx
  have hu := annular_upper hk (cmp _ hk hkc) hr hle (grid_inner hge hx)
  have hl := ((lt_div_iff₀ hB).mp hb).trans_le hu
  rw [← norm n] at hl
  have hh := (sc.1 n).2.2.2
  have hp := (pair_bounds hk 0 (grid (R n) x)).1
  apply (le_div_iff₀ hh).mpr
  apply le_of_sq_le_sq _ hp
  have hR' : 0 < (R n : ℝ) := by exact_mod_cast hR
  apply le_of_mul_le_mul_left _ (pow_pos hR' 3)
  linarith

/-- Local eventual equicontinuity, allowing discontinuities at finite mesh.
The radius and threshold can depend on the point and the requested error. -/
def TailEquicontinuous {X : Type} [MetricSpace X] (F : ℕ → X → ℝ) : Prop :=
  ∀ x : X, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ᶠ n in atTop, ∀ y : X, dist y x < δ → dist (F n y) (F n x) < ε

section Extraction
variable {X : Type} [MetricSpace X] {F : ℕ → X → ℝ}

theorem TailEquicontinuous.subsequence (he : TailEquicontinuous F)
    {φ : ℕ → ℕ} (hm : StrictMono φ) : TailEquicontinuous (F ∘ φ) := by
  intro x ε hε
  obtain ⟨δ, hd, he'⟩ := he x ε hε
  exact ⟨δ, hd, hm.tendsto_atTop.eventually he'⟩

private theorem cauchy_dense (he : TailEquicontinuous F)
    {s : Set X} (hd : Dense s)
    (hc : ∀ y ∈ s, CauchySeq (fun n => F n y)) (x : X) :
    CauchySeq (fun n => F n x) := by
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  have third : 0 < ε / 3 := by positivity
  obtain ⟨δ, hδ, he'⟩ := he x _ third
  obtain ⟨y, hy, hxy⟩ := hd.exists_dist_lt x hδ
  rw [dist_comm] at hxy
  obtain ⟨N, hN⟩ := eventually_atTop.1 he'
  obtain ⟨M, hM⟩ := Metric.cauchySeq_iff.mp (hc y hy) _ third
  refine ⟨max N M, ?_⟩
  intro m hm n hn
  obtain ⟨hm1, hm2⟩ := max_le_iff.mp hm
  obtain ⟨hn1, hn2⟩ := max_le_iff.mp hn
  apply lt_of_le_of_lt (dist_triangle4 _ (F m y) (F n y) _)
  rw [dist_comm (F m x)]
  linarith [hN m hm1 y hxy, hN n hn1 y hxy, hM m hm2 n hn2]

private theorem uniform_of_tail (he : TailEquicontinuous F)
    {f : X → ℝ} (ht : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    Continuous f ∧ TendstoLocallyUniformly F f atTop := by
  have hb (x : X) {δ ε : ℝ}
      (he' : ∀ᶠ n in atTop, ∀ y : X, dist y x < δ → dist (F n y) (F n x) < ε)
      (y : X) (hy : dist y x < δ) : dist (f y) (f x) ≤ ε :=
    le_of_tendsto ((ht y).dist (ht x)) (he'.mono fun _ hn => (hn y hy).le)
  constructor
  · apply Metric.continuous_iff.mpr
    intro x ε hε
    obtain ⟨δ,hδ,he'⟩ := he x (ε / 2) (by positivity)
    exact ⟨δ,hδ,fun y hy => lt_of_le_of_lt (hb x he' y hy) (by linarith)⟩
  · apply Metric.tendstoLocallyUniformly_iff.mpr
    intro ε hε x
    have third : 0 < ε / 3 := by positivity
    obtain ⟨δ,hδ,he'⟩ := he x _ third
    refine ⟨Metric.ball x δ, Metric.ball_mem_nhds x hδ, ?_⟩
    filter_upwards [he', Metric.tendsto_nhds.mp (ht x) _ third] with n hn hnx
    intro y hy
    have hy' := Metric.mem_ball.mp hy
    apply lt_of_le_of_lt (dist_triangle4 _ (f x) (F n x) _)
    rw [dist_comm (f x), dist_comm (F n x) (F n y)]
    linarith [hb x he' y hy', hn y hy']

/-- Countable product compactness followed by propagation of the Cauchy
criterion. The hypotheses allow discontinuous, non-interpolated samples. -/
theorem extract_tail [TopologicalSpace.SeparableSpace X]
    (he : TailEquicontinuous F)
    (hn : ∀ n x, 0 ≤ F n x)
    (hb : ∀ x, ∃ M : ℝ, ∀ᶠ n in atTop, F n x ≤ M) :
    ∃ (φ : ℕ → ℕ) (f : X → ℝ), StrictMono φ ∧ Continuous f ∧
      TendstoLocallyUniformly (F ∘ φ) f atTop ∧
      ∀ x, Tendsto (fun n => F (φ n) x) atTop (𝓝 (f x)) := by
  obtain ⟨s,hs,hd⟩ := TopologicalSpace.exists_countable_dense X
  letI : Countable s := hs.to_subtype
  have hM (x : s) : ∃ M : ℝ, ∀ n, F n x.val ≤ M := by
    obtain ⟨M,hu⟩ := hb x.val
    have hu' : IsBoundedUnder (· ≤ ·) atTop (fun n => F n x.val) :=
      isBoundedUnder_of_eventually_le hu
    obtain ⟨A,hA⟩ := hu'.bddAbove_range
    exact ⟨A, fun n => hA (Set.mem_range_self n)⟩
  choose M hM using hM
  let H : ℕ → s → ℝ := fun n x => F n x.val
  have compact : IsCompact (Set.univ.pi (fun x : s => Set.Icc (0 : ℝ) (M x))) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  obtain ⟨g, _, φ, hm, ht⟩ := compact.tendsto_subseq
    (x := H) (fun n x _ => ⟨hn n x.val, hM x n⟩)
  have hc : ∀ y ∈ s, CauchySeq (fun n => (F ∘ φ) n y) := by
    intro y hy
    exact (tendsto_pi_nhds.mp ht ⟨y,hy⟩).cauchySeq
  have he' := he.subsequence hm
  choose f hf using fun x => cauchySeq_tendsto_of_complete (cauchy_dense he' hd hc x)
  obtain ⟨hcont,hu⟩ := uniform_of_tail he' hf
  exact ⟨φ,f,hm,hcont,hu,hf⟩

end Extraction

/-- The selected sequence remains admissible after passage to a subsequence. -/
theorem scales_subseq {K R h : ℕ → ℝ} (seq : BubbleScales bubble Kχ K R h)
    {φ : ℕ → ℕ} (hm : StrictMono φ) :
    BubbleScales bubble Kχ (K ∘ φ) (R ∘ φ) (h ∘ φ) :=
  ⟨fun n => seq.1 (φ n), seq.2.1.comp hm.tendsto_atTop,
    fun a ha y hy => hm.tendsto_atTop.eventually (seq.2.2 a ha y hy)⟩

/-- Conclusions in position space. All convergence statements are on the
same subsequence as the bubble bound. -/
structure SpatialLimit (K R h : ℕ → ℝ) (f : Punctured → ℝ) : Prop where
  scales : BubbleScales bubble Kχ K R h
  continuous : Continuous f
  convergence : TendstoLocallyUniformly (sample K R h) f atTop
  envelope : ∀ x, 0 ≤ f x ∧ f x ≤ 21 / ‖x.val‖

theorem extract_spatial {K R h : ℕ → ℝ} (seq : BubbleScales bubble Kχ K R h)
    (cmp : ∀ k, 0 ≤ k → k < Kχ → Comparison k)
    (he : TailEquicontinuous (sample K R h)) :
    ∃ (φ : ℕ → ℕ) (f : Punctured → ℝ), StrictMono φ ∧
      SpatialLimit (K ∘ φ) (R ∘ φ) (h ∘ φ) f ∧
      ∀ x, Tendsto (fun n => sample K R h (φ n) x) atTop (𝓝 (f x)) := by
  have hn (n : ℕ) (x : Punctured) : 0 ≤ sample K R h n x :=
    div_nonneg (pair_bounds (seq.1 n).1 _ _).1 (seq.1 n).2.2.2.le
  have hu (x : Punctured) : ∀ᶠ n in atTop, sample K R h n x ≤ 21 / ‖x.val‖ :=
    (sample_outer seq cmp (norm_pos_iff.mpr x.property)).mono fun _ h => (h x le_rfl).2
  obtain ⟨φ,f,hm,hc,hconv,ht⟩ := extract_tail he hn (fun x => ⟨_,hu x⟩)
  refine ⟨φ,f,hm,⟨scales_subseq seq hm,hc,hconv,?_⟩,ht⟩
  intro x
  exact ⟨ge_of_tendsto (ht x) (Eventually.of_forall fun _ => hn _ _),
    le_of_tendsto (ht x) (hm.tendsto_atTop.eventually (hu x))⟩

/-- A nonzero, locally uniform spatial limit, conditional only on the spin
comparison and local tail equicontinuity. In fact the limit is bounded below
throughout an explicit punctured cube. -/
theorem extract_nonzero {K : ℕ → ℝ} {R : ℕ → ℕ}
    (seq : BubbleSequence bubble Kχ K R)
    (cmp : ∀ k, 0 ≤ k → k < Kχ → Comparison k)
    (he : ∀ h : ℕ → ℝ, (∀ n, (R n : ℝ) ^ 3 * h n ^ 2 = bubble (K n) (R n)) →
      BubbleScales bubble Kχ K (fun n => R n) h →
      TailEquicontinuous (sample K (fun n => R n) h)) :
    ∃ (h : ℕ → ℝ) (φ : ℕ → ℕ) (f : Punctured → ℝ), StrictMono φ ∧
      (∀ n, (R n : ℝ) ^ 3 * h n ^ 2 = bubble (K n) (R n)) ∧
      SpatialLimit (K ∘ φ) (fun n => R (φ n)) (h ∘ φ) f ∧
      (∀ x : Punctured, ‖x.val‖ ≤ 1 / 12 → 1 / 9 ≤ f x) ∧ f ≠ 0 := by
  obtain ⟨h,hn,hs⟩ := seq.toScales
  obtain ⟨φ,f,hm,hl,ht⟩ := extract_spatial hs cmp (he h hn hs)
  have low (x : Punctured) (hx : ‖x.val‖ ≤ 1 / 12) : 1 / 9 ≤ f x :=
    ge_of_tendsto (ht x) (hm.tendsto_atTop.eventually
      ((sample_inner seq hn hs cmp).mono fun _ hi => hi x hx))
  refine ⟨h,φ,f,hm,hn,hl,low,?_⟩
  let z : Punctured := ⟨fun _ => 1 / 12, by
    intro hz
    have := congrFun hz 0
    norm_num at this⟩
  have hz : ‖z.val‖ ≤ 1 / 12 :=
    (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 12)).mpr
      (by intro i; norm_num [z, Real.norm_eq_abs])
  intro hzero
  have hbad := low z hz
  rw [hzero] at hbad
  norm_num at hbad

/-! ### From one-step estimates to convergence -/

/-- The coordinates of a lattice site lie in a given scaled real box. -/
def InGridBox (lo hi : Fin 3 → ℝ) (z : Site) : Prop :=
  ∀ i, (z i : ℝ) ∈ Set.Icc (lo i) (hi i)

/-- A forward unit step in one coordinate, within a box. -/
def GridStep (F : Site → ℝ) (lo hi : Fin 3 → ℝ) (L : ℝ) : Prop :=
  ∀ (z w : Site), InGridBox lo hi z → InGridBox lo hi w →
    ∀ i, w i = z i + 1 → (∀ j, j ≠ i → z j = w j) → dist (F z) (F w) ≤ L

private theorem segment_ascending {F : ℤ → ℝ} {a b : ℤ} {L : ℝ}
    (hab : a ≤ b) (hs : ∀ k : ℤ, a ≤ k → k + 1 ≤ b → dist (F k) (F (k + 1)) ≤ L) :
    dist (F a) (F b) ≤ ((b : ℝ) - a) * L := by
  induction b, hab using Int.le_induction with
  | base => simp
  | succ k hk ih =>
    have h₁ := ih (fun i hi hj => hs i hi (by omega))
    have h₂ := hs k hk le_rfl
    apply le_trans (dist_triangle _ (F k) _)
    push_cast
    linarith

private theorem segment {F : ℤ → ℝ} {a b : ℤ} {L u v : ℝ}
    (ha : (a : ℝ) ∈ Set.Icc u v) (hb : (b : ℝ) ∈ Set.Icc u v)
    (hs : ∀ k : ℤ, u ≤ k → (k : ℝ) + 1 ≤ v → dist (F k) (F (k + 1)) ≤ L) :
    dist (F a) (F b) ≤ |(b : ℝ) - a| * L := by
  rcases le_total a b with hab | hba
  · rw [abs_of_nonneg (sub_nonneg.mpr (Int.cast_le.mpr hab))]
    apply segment_ascending hab
    intro k h₁ h₂
    exact hs k (ha.1.trans (Int.cast_le.mpr h₁))
      (le_trans (by exact_mod_cast h₂ : (k : ℝ) + 1 ≤ b) hb.2)
  · rw [dist_comm, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Int.cast_le.mpr hba))]
    apply segment_ascending hba
    intro k h₁ h₂
    exact hs k (hb.1.trans (Int.cast_le.mpr h₁))
      (le_trans (by exact_mod_cast h₂ : (k : ℝ) + 1 ≤ a) ha.2)

/-- A path changing one coordinate at a time stays inside the box. -/
theorem GridStep.box {F : Site → ℝ} {lo hi : Fin 3 → ℝ} {L : ℝ}
    (hs : GridStep F lo hi L) (hL : 0 ≤ L)
    {z w : Site} (hz : InGridBox lo hi z) (hw : InGridBox lo hi w)
    {T : ℝ} (ht : ∀ i, |(w i : ℝ) - z i| ≤ T) :
    dist (F z) (F w) ≤ 3 * (T * L) := by
  let p : Finset (Fin 3) → Site := fun s i => if i ∈ s then w i else z i
  have hp (s : Finset (Fin 3)) : InGridBox lo hi (p s) := by
    intro i
    dsimp [p]
    split
    · exact hw i
    · exact hz i
  have hbound (s : Finset (Fin 3)) :
      dist (F z) (F (p s)) ≤ (s.card : ℝ) * (T * L) := by
    induction s using Finset.induction_on with
    | empty =>
      have h : p ∅ = z := by ext i; simp [p]
      simp [h]
    | @insert i s hi' ih =>
      let q (k : ℤ) := Function.update (p s) i k
      have hq (k : ℤ) (hk : (k : ℝ) ∈ Set.Icc (lo i) (hi i)) :
          InGridBox lo hi (q k) := by
        intro j
        by_cases he : j = i
        · subst j
          simpa [q] using hk
        · simpa [q, he] using hp s j
      have h₁ : q (z i) = p s := by
        ext j
        by_cases he : j = i
        · subst j; simp [q,p,hi']
        · simp [q,he]
      have h₂ : q (w i) = p (insert i s) := by
        ext j
        by_cases he : j = i
        · subst j; simp [q,p]
        · simp [q,p,he]
      have he : dist (F (p s)) (F (p (insert i s))) ≤ T * L := by
        rw [← h₁, ← h₂]
        apply le_trans _ (mul_le_mul_of_nonneg_right (ht i) hL)
        apply segment (F := F ∘ q) (hz i) (hw i)
        intro k hk hk'
        have hk₁ : (k : ℝ) ∈ Set.Icc (lo i) (hi i) := ⟨hk, by linarith⟩
        have hk₂ : ((k + 1 : ℤ) : ℝ) ∈ Set.Icc (lo i) (hi i) := by
          push_cast
          exact ⟨by linarith, hk'⟩
        exact hs _ _ (hq _ hk₁) (hq _ hk₂) i (by simp [q]) (by
          intro j hj
          simp [q,hj])
      apply le_trans (dist_triangle _ (F (p s)) _)
      rw [Finset.card_insert_of_notMem hi', Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      exact add_le_add ih he
  have hu : p Finset.univ = w := by ext i; simp [p]
  simpa only [hu, Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat] using hbound Finset.univ

/-- Local unit-step estimate on the normalized lattice field, with no
reference to a limiting function or an interpolated extension. -/
def LocalGridGradient (K R h : ℕ → ℝ) : Prop :=
  ∀ x : Punctured, ∃ d C : ℝ, 0 < d ∧ 0 < C ∧ ∀ᶠ n in atTop,
    GridStep (fun z => pair (K n) 0 z / h n)
      (fun i => R n * x.val i - d * R n) (fun i => R n * x.val i + d * R n) (C / R n)

private theorem grid_distance {R δ : ℝ} (hR : 0 < R) (hδ : 1 ≤ δ * R)
    {x y : Punctured} (hy : dist y x < δ) (i : Fin 3) :
    |(grid R y i : ℝ) - R * x.val i| ≤ 2 * δ * R := by
  have hd : ‖y.val - x.val‖ < δ := by
    change dist y.val x.val < δ at hy
    rwa [dist_eq_norm] at hy
  have hi := (norm_le_pi_norm (y.val - x.val) i).trans_lt hd
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_lt] at hi
  have h₁ := mul_lt_mul_of_pos_left hi.1 hR
  have h₂ := mul_lt_mul_of_pos_left hi.2 hR
  unfold grid
  rw [abs_le]
  constructor
  · linarith [Int.lt_floor_add_one (R * y.val i)]
  · linarith [Int.floor_le (R * y.val i)]

theorem LocalGridGradient.tail {K R h : ℕ → ℝ}
    (gradient : LocalGridGradient K R h) (sc : BubbleScales bubble Kχ K R h) :
    TailEquicontinuous (sample K R h) := by
  intro x ε hε
  obtain ⟨d,C,hd,hC,hs⟩ := gradient x
  let δ := min (d / 2) (ε / (24 * C))
  have hδ : 0 < δ := by unfold δ; positivity
  have h₁ : δ ≤ d / 2 := min_le_left _ _
  have h₂ : δ * (24 * C) ≤ ε :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hs,(sc.2.1.const_mul_atTop hδ).eventually
    (eventually_ge_atTop 1)] with n hstep hmesh
  have hR := (sc.1 n).2.2.1
  have hp (y : Punctured) (hy : dist y x < δ) :
      InGridBox (fun i => R n * x.val i - d * R n)
        (fun i => R n * x.val i + d * R n) (grid (R n) y) := by
    intro i
    have hh := abs_le.mp (grid_distance hR hmesh hy i)
    have hmul := mul_le_mul_of_nonneg_right h₁ hR.le
    exact ⟨by linarith, by linarith⟩
  have hself : dist x x < δ := by simpa using hδ
  intro y hy
  have ht (i : Fin 3) : |(grid (R n) x i : ℝ) - grid (R n) y i| ≤ 4 * δ * R n := by
    have h₃ := abs_le.mp (grid_distance hR hmesh hy i)
    have h₄ := abs_le.mp (grid_distance hR hmesh hself i)
    rw [abs_le]
    constructor <;> linarith
  apply lt_of_le_of_lt (hstep.box (by positivity) (hp y hy) (hp x hself) ht)
  calc
    _ = 12 * δ * C := by field_simp; ring
    _ < ε := by linarith

theorem extract_from_grid {K : ℕ → ℝ} {R : ℕ → ℕ}
    (seq : BubbleSequence bubble Kχ K R)
    (cmp : ∀ k, 0 ≤ k → k < Kχ → Comparison k)
    (gradient : ∀ h : ℕ → ℝ, (∀ n, (R n : ℝ) ^ 3 * h n ^ 2 = bubble (K n) (R n)) →
      BubbleScales bubble Kχ K (fun n => R n) h →
      LocalGridGradient K (fun n => R n) h) :
    ∃ (h : ℕ → ℝ) (φ : ℕ → ℕ) (f : Punctured → ℝ), StrictMono φ ∧
      (∀ n, (R n : ℝ) ^ 3 * h n ^ 2 = bubble (K n) (R n)) ∧
      SpatialLimit (K ∘ φ) (fun n => R (φ n)) (h ∘ φ) f ∧
      (∀ x : Punctured, ‖x.val‖ ≤ 1 / 12 → 1 / 9 ≤ f x) ∧ f ≠ 0 :=
  extract_nonzero seq cmp (fun h hn hs => (gradient h hn hs).tail hs)

/-! ### Compactness of the entire spatial family -/

/-- All locally uniform limits realized by admissible scales. -/
def spatialFamily : Set (ContinuousMap Punctured ℝ) :=
  {f | ∃ K R h, SpatialLimit K R h f}

/-- A spatial analogue of the compactness input. The limit of a converging
subsequence is realized by a single diagonal array of lattice parameters.
No assertion about a Fourier density is included. -/
theorem spatialFamily_compact
    (cmp : ∀ k, 0 ≤ k → k < Kχ → Comparison k)
    (he : ∀ K R h, BubbleScales bubble Kχ K R h → TailEquicontinuous (sample K R h)) :
    IsCompact spatialFamily := by
  haveI : LocallyCompactSpace Punctured :=
    (show IsOpen {x : Fin 3 → ℝ | x ≠ 0} from isOpen_ne_fun continuous_id continuous_const).locallyCompactSpace
  apply IsSeqCompact.isCompact
  intro F hF
  have hlim (n : ℕ) : ∃ K R h, SpatialLimit K R h (F n) := hF n
  choose K R h hl using hlim
  let B := CompactExhaustion.choice Punctured
  let e (n : ℕ) := 1 / ((n : ℝ) + 1)
  have he' : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have htest (n : ℕ) : ∀ᶠ j in atTop, ∀ x ∈ B n,
      dist (F n x) (sample (K n) (R n) (h n) j x) < e n := by
    have hu := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
      (B.isCompact n)).mp (hl n).convergence.tendstoLocallyUniformlyOn
    exact Metric.tendstoUniformlyOn_iff.mp hu (e n) (by unfold e; positivity)
  obtain ⟨d,hgood,hs⟩ := bubbleScales_diagonal
    (fun k _ _ => bubble_mono k) (fun n => (hl n).scales) htest
  obtain ⟨φ,f,hm,hf,_⟩ := extract_spatial hs cmp (he _ _ _ hs)
  refine ⟨⟨f,hf.continuous⟩,⟨_,_,_,hf⟩,φ,hm,?_⟩
  apply ContinuousMap.tendsto_of_tendstoLocallyUniformly
  apply Metric.tendstoLocallyUniformly_iff.mpr
  intro ε hε x
  obtain ⟨U,hU,hu⟩ := Metric.tendstoLocallyUniformly_iff.mp hf.convergence (ε/2)
    (by positivity) x
  obtain ⟨N,hN⟩ := B.exists_mem_nhds x
  refine ⟨U ∩ B N, inter_mem hU hN, ?_⟩
  filter_upwards [hu, hm.tendsto_atTop.eventually (eventually_ge_atTop N),
    hm.tendsto_atTop.eventually (he'.eventually (gt_mem_nhds
      (by positivity : 0 < ε/2)))] with n hn hφ herr
  intro y hy
  have ha := hn y hy.1
  have hb := (hgood (φ n) y (B.subset hφ hy.2)).trans herr
  rw [dist_comm] at hb
  apply lt_of_le_of_lt (dist_triangle _ (sample (K (φ n)) (R (φ n)) (h (φ n)) (d (φ n)) y) _)
  exact (add_lt_add ha hb).trans_le (by linarith)

/-- Positive dilations act on the punctured space. -/
def stretch {t : ℝ} (ht : 0 < t) (x : Punctured) : Punctured :=
  ⟨t • x.val, smul_ne_zero ht.ne' x.property⟩

theorem stretch_continuous {t : ℝ} (ht : 0 < t) : Continuous (stretch ht) :=
  (continuous_const.smul continuous_subtype_val).subtype_mk _

theorem sample_stretch (K R h : ℕ → ℝ) {t : ℝ} (ht : 0 < t)
    (n : ℕ) (x : Punctured) :
    sample K (fun j => t * R j) (fun j => h j / t) n x =
      t * sample K R h n (stretch ht x) := by
  have he : grid (t * R n) x = grid (R n) (stretch ht x) := by
    ext i
    change ⌊t * R n * x.val i⌋ = ⌊R n * (t * x.val i)⌋
    rw [show t * R n * x.val i = R n * (t * x.val i) by ring]
  unfold sample
  rw [he, div_div_eq_mul_div]
  ring

/-- Exact closure under the dilation f(x) ↦ t f(tx), witnessed by
the scaled lattice mesh and reciprocal normalization. -/
theorem SpatialLimit.dilate {K R h : ℕ → ℝ} {f : Punctured → ℝ}
    (hf : SpatialLimit K R h f) {t : ℝ} (ht : 0 < t) :
    SpatialLimit K (fun n => t * R n) (fun n => h n / t)
      (fun x => t * f (stretch ht x)) := by
  refine ⟨hf.scales.dilate ht, continuous_const.mul (hf.continuous.comp
    (stretch_continuous ht)), ?_, ?_⟩
  · have hs := hf.convergence.comp (stretch ht) (stretch_continuous ht)
    apply Metric.tendstoLocallyUniformly_iff.mpr
    intro ε hε x
    obtain ⟨U,hU,hu⟩ := Metric.tendstoLocallyUniformly_iff.mp hs (ε/t)
      (by positivity) x
    refine ⟨U,hU,?_⟩
    filter_upwards [hu] with n hn
    intro y hy
    rw [sample_stretch K R h ht, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos ht]
    have hb := hn y hy
    rw [Real.dist_eq] at hb
    exact (lt_div_iff₀' ht).mp hb
  · intro x
    obtain ⟨hn, hu⟩ := hf.envelope (stretch ht x)
    refine ⟨mul_nonneg ht.le hn, (mul_le_mul_of_nonneg_left hu ht.le).trans ?_⟩
    change t * (21 / ‖t • x.val‖) ≤ 21 / ‖x.val‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    exact le_of_eq (by field_simp)

/-- Position-space conclusion from failure of relative growth. The only
lattice estimates left as hypotheses are comparison and the first difference
bound for all admissible scales. -/
theorem spatial_consequence (hcrit : 0 < Kχ)
    (cmp : ∀ k, 0 ≤ k → k < Kχ → Comparison k)
    (gradient : ∀ K R h, BubbleScales bubble Kχ K R h → LocalGridGradient K R h)
    (bad : ¬ RelativeBubbleBound bubble Kχ) :
    IsCompact spatialFamily ∧ ∃ f ∈ spatialFamily, f ≠ 0 ∧
      ∀ x : Punctured, ‖x.val‖ ≤ 1 / 12 → 1 / 9 ≤ f x := by
  refine ⟨spatialFamily_compact cmp (fun K R h hs => (gradient K R h hs).tail hs), ?_⟩
  obtain ⟨K,R,seq⟩ := select_scales hcrit cmp bad
  obtain ⟨h,φ,f,_,_,hf,hl,hn⟩ :=
    extract_from_grid seq cmp (fun h _ hs => gradient _ _ h hs)
  refine ⟨⟨f,hf.continuous⟩,⟨_,_,_,hf⟩,?_,hl⟩
  intro hzero
  apply hn
  ext x
  exact DFunLike.congr_fun hzero x

/-! ### Exact resampling on compact Euclidean annuli -/

private def spatialRadius (x : Fin 3 → ℝ) : ℝ := Real.sqrt (∑ i, (x i)^2)

private theorem annulus_compact {l L : ℝ} (hl : 0 < l) :
    IsCompact {x : Punctured | spatialRadius x.val ∈ Set.Icc l L} := by
  let S := spatialRadius ⁻¹' Set.Icc l L
  have hc : Continuous spatialRadius := by
    unfold spatialRadius
    exact Real.continuous_sqrt.comp (continuous_finset_sum _ (fun i _ =>
      (continuous_apply i).pow 2))
  have hs : IsClosed S := isClosed_Icc.preimage hc
  have hbox : IsCompact (Set.univ.pi (fun _ : Fin 3 => Set.Icc (-L) L)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hS : IsCompact S := by
    refine hbox.of_isClosed_subset hs ?_
    intro x hx i _
    have hb : (x i)^2 ≤ ∑ j, (x j)^2 :=
      Finset.single_le_sum (f := fun j => (x j)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    have hle : spatialRadius x ≤ L := hx.2
    exact abs_le.mp ((Real.sqrt_sq_eq_abs _).symm.le.trans ((Real.sqrt_le_sqrt hb).trans hle))
  apply Topology.IsInducing.subtypeVal.isCompact_preimage' (K := S) hS
  intro x hx
  have hne : x ≠ 0 := by
    intro he
    have hh : l ≤ spatialRadius x := hx.1
    rw [he] at hh
    simp [spatialRadius] at hh
    exact hl.not_ge hh
  exact ⟨⟨x,hne⟩,rfl⟩

private theorem grid_radius {R : ℝ} (hr : 0 < R) (x y : Site) :
    spatialRadius (fun i => ((y i : ℝ) - x i) / R) = separation x y R := by
  unfold spatialRadius separation
  simp only [div_pow, ← Finset.sum_div]
  rw [Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hr.le]
  congr 2
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- A Coulomb profile for the sampled origin pairs yields the full
two-moving-site estimate on every compact annulus, without changing
the sequence or passing to a further subsequence. -/
theorem SpatialLimit.to_coulomb {K R h : ℕ → ℝ} {f : Punctured → ℝ} {A : ℝ}
    (st : ∀ k : ℝ, 0 ≤ k → ∀ z y, pair k z y = pair k 0 (y-z))
    (hf : SpatialLimit K R h f)
    (he : ∀ x : Punctured, f x = A / Real.sqrt (∑ i, (x.val i)^2)) :
    Coulomb K R h A := by
  intro l L ε hl _ hε
  have hu := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
    (annulus_compact (L := L) hl)).mp hf.convergence.tendstoLocallyUniformlyOn
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu ε hε] with n hn
  intro x y hlow hhigh
  have hr := (hf.scales.1 n).2.2.1
  let v : Fin 3 → ℝ := fun i => ((y i : ℝ) - x i) / R n
  have hv : spatialRadius v = separation x y (R n) := grid_radius hr x y
  have hnz : v ≠ 0 := by
    intro hzero
    have hp := hl.trans_le hlow
    rw [← hv, hzero] at hp
    simp [spatialRadius] at hp
  let p : Punctured := ⟨v,hnz⟩
  have hm : spatialRadius p.val ∈ Set.Icc l L := hv.symm ▸ (show
    separation x y (R n) ∈ Set.Icc l L from ⟨hlow,hhigh⟩)
  have hg : grid (R n) p = y - x := by
    ext i
    change ⌊R n * (((y i : ℝ) - x i) / R n)⌋ = y i - x i
    rw [mul_div_cancel₀ _ hr.ne', ← Int.cast_sub, Int.floor_intCast]
  have hb := hn p hm
  rw [dist_comm, Real.dist_eq, he p] at hb
  change |pair (K n) 0 (grid (R n) p) / h n - A / spatialRadius v| < ε at hb
  rw [hg,hv] at hb
  rwa [st _ (hf.scales.1 n).1 x y]

end StrictIsing.Cubic
