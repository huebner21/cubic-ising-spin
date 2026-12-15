import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Filter
open scoped Topology
noncomputable section
namespace StrictIsing

/-!
## Selecting record scales of the spin bubble

The argument is about a general row of partial square sums. The model enters
through explicit hypotheses: left continuity at the critical parameter,
positivity, subcritical finiteness of the full bubble, and cubic growth.
No regularity of an infinite-volume scaling limit is assumed in this file.
-/

/-- The relative estimate for all nonnegative couplings through criticality. -/
def RelativeBubbleBound (B : ℝ → ℕ → ℝ) (Kc : ℝ) : Prop :=
  ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∀ K : ℝ, 0 ≤ K → K ≤ Kc →
    ∀ r R : ℕ, 1 ≤ r → r ≤ R → B K R ≤ C * ((R : ℝ) / r) ^ (1 - δ) * B K r

/-- Subcritical parameter choices suffice for strict violations. -/
theorem subcriticalViolation {B : ℝ → ℕ → ℝ} {Kc : ℝ}
    (hkc : 0 < Kc)
    (hleft : ∀ n : ℕ, Tendsto (fun K => B K n) (𝓝[<] Kc) (𝓝 (B Kc n)))
    (hbad : ¬ RelativeBubbleBound B Kc)
    {δ C : ℝ} (hd : 0 < δ) (hd' : δ < 1) (hc : 0 < C) :
    ∃ K : ℝ, 0 ≤ K ∧ K < Kc ∧ ∃ r R : ℕ, 1 ≤ r ∧ r ≤ R ∧
      C * ((R : ℝ) / r) ^ (1 - δ) * B K r < B K R := by
  by_contra hp
  apply hbad
  refine ⟨δ,C,hd,hd',hc,?_⟩
  intro K hK hKc r R hr hrR
  by_contra! h
  rcases hKc.eq_or_lt with he | hl
  · subst K
    have h₁ : ∀ᶠ k in 𝓝[<] Kc, 0 < k :=
      (eventually_gt_nhds hkc).filter_mono nhdsWithin_le_nhds
    have h₂ : ∀ᶠ k in 𝓝[<] Kc, k < Kc := self_mem_nhdsWithin
    have h₃ := ((hleft r).const_mul (C * ((R : ℝ) / r) ^ (1 - δ))).eventually_lt (hleft R) h
    obtain ⟨k, hk, hk', hk''⟩ := (h₁.and (h₂.and h₃)).exists
    exact hp ⟨k, hk.le, hk', r, R, hr, hrR, hk''⟩
  · exact hp ⟨K,hK,hl,r,R,hr,hrR,h⟩

/-- A positive bounded bubble row admits a maximizer on every integer tail
after division by any strictly positive power of the radius. -/
theorem bubbleTailMaximum {f : ℕ → ℝ} {r : ℕ} (hr : 1 ≤ r)
    (hfr : 0 < f r) (hfinite : ∃ M : ℝ, ∀ n, f n ≤ M)
    {p : ℝ} (hp : 0 < p) :
    ∃ R : ℕ, r ≤ R ∧ ∀ s : ℕ, r ≤ s → f s / (s : ℝ) ^ p ≤ f R / (R : ℝ) ^ p := by
  obtain ⟨M, hM⟩ := hfinite
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have hlim : Tendsto (fun n : ℕ => M / (n : ℝ) ^ p) atTop (𝓝 0) :=
    ((tendsto_rpow_atTop hp).comp tendsto_natCast_atTop_atTop).const_div_atTop M
  have hpos : 0 < f r / (r : ℝ) ^ p := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hpos))
  have hrmem : r ∈ Finset.Icc r (max r N) := Finset.mem_Icc.mpr ⟨le_rfl, le_max_left _ _⟩
  obtain ⟨R, hR, hmax⟩ := Finset.exists_max_image (Finset.Icc r (max r N))
    (fun n : ℕ => f n / (n : ℝ) ^ p) ⟨r, hrmem⟩
  refine ⟨R, (Finset.mem_Icc.mp hR).1, ?_⟩
  intro s hs
  rcases le_total s (max r N) with h | h
  · exact hmax s (Finset.mem_Icc.mpr ⟨hs,h⟩)
  · exact (div_le_div_of_nonneg_right (hM s) (by positivity)).trans
      ((hN s ((le_max_right r N).trans h)).le.trans (hmax r hrmem))


/-- An amplified violation forces the selected radius beyond a prescribed
multiple of its starting scale. -/
theorem bubbleRecord {B : ℝ → ℕ → ℝ} {Kc : ℝ}
    (hkc : 0 < Kc)
    (hleft : ∀ n : ℕ, Tendsto (fun K => B K n) (𝓝[<] Kc) (𝓝 (B Kc n)))
    (hpos : ∀ K, 0 ≤ K → K < Kc → ∀ r, 1 ≤ r → 0 < B K r)
    (hfinite : ∀ K, 0 ≤ K → K < Kc → ∃ M : ℝ, ∀ n, B K n ≤ M)
    (hgrowth : ∃ A : ℝ, 0 < A ∧ ∀ K, 0 ≤ K → K < Kc → ∀ r R : ℕ, 1 ≤ r → r ≤ R →
      B K R ≤ A * ((R : ℝ) / r) ^ 3 * B K r)
    (hbad : ¬ RelativeBubbleBound B Kc)
    {δ L : ℝ} (hd : 0 < δ) (hd' : δ < 1) (hL : 0 < L) :
    ∃ (K : ℝ) (r R : ℕ), 0 ≤ K ∧ K < Kc ∧ 1 ≤ r ∧ r ≤ R ∧
      L * r < (R : ℝ) ∧ ∀ s : ℕ, r ≤ s →
      B K s / B K R ≤ ((s : ℝ) / R) ^ (1 - δ) := by
  obtain ⟨A,hA,hgrowth⟩ := hgrowth
  let C := A * L ^ 3
  have hc : 0 < C := by dsimp [C]; positivity
  obtain ⟨K,hK,hKc,r,N,hr,hrN,hN⟩ := subcriticalViolation hkc hleft hbad hd hd' hc
  have hp := sub_pos.mpr hd'
  have hb := hpos K hK hKc r hr
  obtain ⟨R,hrR,hmax⟩ := bubbleTailMaximum hr hb (hfinite K hK hKc) hp
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hr.trans hrN
  have hR' : 0 < (R : ℝ) := by exact_mod_cast hr.trans hrR
  have hBR := hpos K hK hKc R (hr.trans hrR)
  refine ⟨K, r, R, hK, hKc, hr, hrR, ?_, ?_⟩
  · have hsmall : C * B K r / (r : ℝ) ^ (1 - δ) < B K N / (N : ℝ) ^ (1 - δ) := by
      rw [lt_div_iff₀ (by positivity)]
      rw [Real.div_rpow hN'.le hr'.le] at hN
      convert hN using 1
      ring
    have hbig := (lt_div_iff₀ (by positivity : 0 < (R : ℝ) ^ (1 - δ))).mp
      (hsmall.trans_le (hmax N hrN))
    have haux : C * B K r < B K R := calc
      _ = C * B K r * 1 := (mul_one _).symm
      _ ≤ C * B K r * ((R : ℝ) / r) ^ (1 - δ) := by
        apply mul_le_mul_of_nonneg_left _ (mul_pos hc hb).le
        exact Real.one_le_rpow ((one_le_div hr').mpr (by exact_mod_cast hrR)) hp.le
      _ = C * B K r / (r : ℝ) ^ (1 - δ) * (R : ℝ) ^ (1 - δ) := by
        rw [Real.div_rpow hR'.le hr'.le]; ring
      _ < B K R := hbig
    by_contra! h
    have hle : (R : ℝ) / r ≤ L := (div_le_iff₀ hr').mpr h
    apply haux.not_ge
    refine (hgrowth K hK hKc r R hr hrR).trans ?_
    dsimp [C]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hle _) hA.le) hb.le
  · intro s hs
    have hs' : 0 < (s : ℝ) := by exact_mod_cast hr.trans hs
    rw [Real.div_rpow hs'.le hR'.le, div_le_div_iff₀ hBR (by positivity)]
    rw [mul_comm _ (B K R)]
    exact (div_le_div_iff₀ (by positivity) (by positivity)).mp (hmax s hs)


/-- The nonvacuous normalization used in Spin §1. The denominator equals
R³h² when h is the positive square root of B_R/R³. -/
def BubbleSequence (B : ℝ → ℕ → ℝ) (Kc : ℝ) (K : ℕ → ℝ) (R : ℕ → ℕ) : Prop :=
  (∀ j, 0 ≤ K j ∧ K j < Kc ∧ 1 ≤ R j ∧ 0 < B (K j) (R j)) ∧
  Tendsto R atTop atTop ∧
  ∀ a : ℝ, 0 < a → ∀ y : ℝ, a < y →
    ∀ᶠ j in atTop, B (K j) ⌊a * R j⌋₊ / B (K j) (R j) < y

/-- Selection yields the full continuum-indexed upper estimate for the
scaled bubbles. All positive real dilation factors use the same sequence. -/
theorem bubbleSequence_of_failure {B : ℝ → ℕ → ℝ} {Kc : ℝ}
    (hkc : 0 < Kc)
    (hleft : ∀ n : ℕ, Tendsto (fun K => B K n) (𝓝[<] Kc) (𝓝 (B Kc n)))
    (hpos : ∀ K, 0 ≤ K → K < Kc → ∀ r, 1 ≤ r → 0 < B K r)
    (hfinite : ∀ K, 0 ≤ K → K < Kc → ∃ M : ℝ, ∀ n, B K n ≤ M)
    (hgrowth : ∃ A : ℝ, 0 < A ∧ ∀ K, 0 ≤ K → K < Kc → ∀ r R : ℕ, 1 ≤ r → r ≤ R →
      B K R ≤ A * ((R : ℝ) / r) ^ 3 * B K r)
    (hbad : ¬ RelativeBubbleBound B Kc) :
    ∃ (K : ℕ → ℝ) (R : ℕ → ℕ), BubbleSequence B Kc K R := by
  let L : ℕ → ℝ := fun n => (n : ℝ) + 2
  have hL : ∀ j, 1 < L j := by intro j; dsimp [L]; linarith [Nat.cast_nonneg (α := ℝ) j]
  have hLpos : ∀ j, 0 < L j := fun j => zero_lt_one.trans (hL j)
  have he : ∀ j, 1 / L j < 1 := fun j => by
    rw [div_lt_iff₀ (hLpos j), one_mul]; exact hL j
  have hrec (j : ℕ) := bubbleRecord hkc hleft hpos hfinite hgrowth hbad
    (div_pos one_pos (hLpos j)) (he j) (hLpos j)
  choose K r R hK hKc hr hrR hsep hm using hrec
  have hR : ∀ j, 1 ≤ R j := fun j => (hr j).trans (hrR j)
  refine ⟨K, R, fun j => ⟨hK j, hKc j, hR j, hpos _ (hK j) (hKc j) _ (hR j)⟩, ?_, ?_⟩
  · apply tendsto_atTop_mono _ tendsto_id
    intro j
    have hr' : 1 ≤ (r j : ℝ) := by exact_mod_cast hr j
    have Hj : (j : ℝ) ≤ R j := calc
      _ ≤ L j := by dsimp [L]; linarith
      _ ≤ L j * r j := le_mul_of_one_le_right (hLpos j).le hr'
      _ ≤ (R j : ℝ) := (hsep j).le
    exact_mod_cast Hj
  · intro a ha y hy
    have hLlim : Tendsto L atTop atTop :=
      tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
    have hp : Tendsto (fun j => 1 - 1 / L j) atTop (𝓝 1) := by
      simpa only [sub_zero] using
        (tendsto_const_nhds (x := (1 : ℝ))).sub (hLlim.const_div_atTop 1)
    have hpow : Tendsto (fun j => a ^ (1 - 1 / L j)) atTop (𝓝 a) := by
      simpa only [Real.rpow_one] using
        (tendsto_const_nhds (x := a)).rpow hp (Or.inl ha.ne')
    filter_upwards [hLlim.eventually (eventually_ge_atTop (1 / a)),
      hpow.eventually (gt_mem_nhds hy)] with j hLa hpowj
    have hr' : 0 < (r j : ℝ) := by exact_mod_cast hr j
    have hR' : 0 < (R j : ℝ) := by exact_mod_cast hR j
    have hs : r j ≤ ⌊a * R j⌋₊ := by
      apply Nat.le_floor
      calc
        _ = 1 * (r j : ℝ) := (one_mul _).symm
        _ ≤ (L j * a) * r j := mul_le_mul_of_nonneg_right
          ((div_le_iff₀ ha).mp hLa) hr'.le
        _ = a * (L j * r j) := by ring
        _ ≤ a * (R j : ℝ) := mul_le_mul_of_nonneg_left (hsep j).le ha.le
    have hu : (⌊a * R j⌋₊ : ℝ) / R j ≤ a :=
      (div_le_iff₀ hR').mpr (Nat.floor_le (by positivity))
    exact (hm j _ hs).trans_lt ((Real.rpow_le_rpow (by positivity) hu
      (sub_pos.mpr (he j)).le).trans_lt hpowj)


/-- Admissibility for the two-point compact family, allowing real scales and
arbitrary positive field normalizations. The eventual formulation avoids any
implicit boundedness convention for a real-valued limsup. -/
def BubbleScales (B : ℝ → ℕ → ℝ) (Kc : ℝ) (K R h : ℕ → ℝ) : Prop :=
  (∀ j, 0 ≤ K j ∧ K j < Kc ∧ 0 < R j ∧ 0 < h j) ∧
  Tendsto R atTop atTop ∧
  ∀ a : ℝ, 0 < a → ∀ y : ℝ, a < y →
    ∀ᶠ j in atTop, B (K j) ⌊a * R j⌋₊ / (R j ^ 3 * h j ^ 2) < y

/-- Dilation of the lattice scales and reciprocal field renormalization keep
the envelope constant exactly unchanged. -/
theorem BubbleScales.dilate {B : ℝ → ℕ → ℝ} {Kc : ℝ}
    {K R h : ℕ → ℝ} (seq : BubbleScales B Kc K R h) {t : ℝ} (ht : 0 < t) :
    BubbleScales B Kc K (fun j => t * R j) (fun j => h j / t) := by
  refine ⟨?_, seq.2.1.const_mul_atTop ht, ?_⟩
  · intro j
    obtain ⟨hk, hkc, hr, hh⟩ := seq.1 j
    exact ⟨hk, hkc, mul_pos ht hr, div_pos hh ht⟩
  · intro a ha y hy
    filter_upwards [seq.2.2 (a * t) (mul_pos ha ht) (y * t)
      (mul_lt_mul_of_pos_right hy ht)] with j hj
    have heq : (t * R j) ^ 3 * (h j / t) ^ 2 = (R j ^ 3 * h j ^ 2) * t := by
      field_simp
    rw [← mul_assoc a t (R j), heq, ← div_div]
    exact (div_lt_iff₀ ht).mpr hj

/-- The selected sequence has a positive normalization with exact unit mass
at scale one. -/
theorem BubbleSequence.toScales {B : ℝ → ℕ → ℝ} {Kc : ℝ}
    {K : ℕ → ℝ} {R : ℕ → ℕ} (seq : BubbleSequence B Kc K R) :
    ∃ h : ℕ → ℝ, (∀ j, (R j : ℝ) ^ 3 * h j ^ 2 = B (K j) (R j)) ∧
      BubbleScales B Kc K (fun j => R j) h := by
  let h (j : ℕ) := Real.sqrt (B (K j) (R j) / (R j : ℝ) ^ 3)
  have heq (j : ℕ) : 0 < h j ∧ (R j : ℝ) ^ 3 * h j ^ 2 = B (K j) (R j) := by
    obtain ⟨_, _, hR, hB⟩ := seq.1 j
    have hR' : 0 < (R j : ℝ) := by exact_mod_cast hR
    have hv := div_pos hB (pow_pos hR' 3)
    exact ⟨Real.sqrt_pos.mpr hv, by
      dsimp [h]
      rw [Real.sq_sqrt hv.le, mul_div_cancel₀ _ (by positivity)]⟩
  refine ⟨h, fun j => (heq j).2, ?_, tendsto_natCast_atTop_atTop.comp seq.2.1, ?_⟩
  · intro j
    obtain ⟨hk, hkc, hr, _⟩ := seq.1 j
    exact ⟨hk, hkc, by dsimp only; exact_mod_cast hr, (heq j).1⟩
  · intro a ha y hy
    filter_upwards [seq.2.2 a ha y hy] with j hj
    rwa [(heq j).2]

/-- The real limsup statement (4) includes both boundedness checks. -/
theorem BubbleScales.limsup_le {B : ℝ → ℕ → ℝ} {Kc : ℝ}
    {K R h : ℕ → ℝ} (seq : BubbleScales B Kc K R h)
    (hpos : ∀ k, 0 ≤ k → k < Kc → ∀ r, 1 ≤ r → 0 < B k r)
    {a : ℝ} (ha : 0 < a) :
    limsup (fun j => B (K j) ⌊a * R j⌋₊ / (R j ^ 3 * h j ^ 2)) atTop ≤ a := by
  have hL : Tendsto (fun j => a * R j) atTop atTop := seq.2.1.const_mul_atTop ha
  have hnonneg : ∀ᶠ j in atTop, 0 ≤ B (K j) ⌊a * R j⌋₊ / (R j ^ 3 * h j ^ 2) := by
    filter_upwards [hL.eventually (eventually_ge_atTop 1)] with j hj
    obtain ⟨hK,hKc,hR,hh⟩ := seq.1 j
    have hfloor : 1 ≤ ⌊a * R j⌋₊ := Nat.le_floor (by simpa using hj)
    exact (div_pos (hpos _ hK hKc _ hfloor) (by positivity)).le
  have hu := (seq.2.2 a ha (a + 1) (by linarith)).mono (fun _ x => x.le)
  exact (limsup_le_iff (isCoboundedUnder_le_of_eventually_le _ hnonneg)
    (isBoundedUnder_of_eventually_le hu)).mpr (seq.2.2 a ha)

/-- For these hypotheses, excluding all record sequences proves the uniform
relative estimate through the endpoint. -/
theorem relativeBubbleBound_of_no_sequence {B : ℝ → ℕ → ℝ} {Kc : ℝ}
    (hkc : 0 < Kc)
    (hleft : ∀ n : ℕ, Tendsto (fun K => B K n) (𝓝[<] Kc) (𝓝 (B Kc n)))
    (hpos : ∀ K, 0 ≤ K → K < Kc → ∀ r, 1 ≤ r → 0 < B K r)
    (hfinite : ∀ K, 0 ≤ K → K < Kc → ∃ M : ℝ, ∀ n, B K n ≤ M)
    (hgrowth : ∃ A : ℝ, 0 < A ∧ ∀ K, 0 ≤ K → K < Kc → ∀ r R : ℕ, 1 ≤ r → r ≤ R →
      B K R ≤ A * ((R : ℝ) / r) ^ 3 * B K r)
    (hexclude : ∀ (K : ℕ → ℝ) (R : ℕ → ℕ), ¬ BubbleSequence B Kc K R) :
    RelativeBubbleBound B Kc := by
  by_contra hbad
  obtain ⟨K,R,h⟩ := bubbleSequence_of_failure hkc hleft hpos hfinite hgrowth hbad
  exact hexclude K R h


/-- Simultaneous diagonalization of the envelope and any prescribed sequence
of eventually true row tests. For example, each row test can require a given
uniform error on a fixed compact annulus. -/
theorem bubbleScales_diagonal {B : ℝ → ℕ → ℝ} {Kc : ℝ}
    (hmono : ∀ k, 0 ≤ k → k < Kc → Monotone (B k))
    {K R h : ℕ → ℕ → ℝ}
    (seq : ∀ n : ℕ, BubbleScales B Kc (K n) (R n) (h n))
    {P : ℕ → ℕ → Prop} (htest : ∀ n, ∀ᶠ j in atTop, P n j) :
    ∃ d : ℕ → ℕ, (∀ n, P n (d n)) ∧
      BubbleScales B Kc (fun n => K n (d n)) (fun n => R n (d n)) (fun n => h n (d n)) := by
  obtain ⟨q,hq⟩ := exists_surjective_nat (ℚ × ℚ)
  let Q : ℕ → ℕ → ℕ → Prop := fun n j i =>
    0 < ((q i).1 : ℝ) → ((q i).1 : ℝ) < ((q i).2 : ℝ) →
    B (K n j) ⌊((q i).1 : ℝ) * R n j⌋₊ / (R n j ^ 3 * h n j ^ 2) < ((q i).2 : ℝ)
  have he (n i : ℕ) : ∀ᶠ j in atTop, Q n j i := by
    by_cases hq₁ : 0 < ((q i).1 : ℝ)
    · by_cases hq₂ : ((q i).1 : ℝ) < ((q i).2 : ℝ)
      · exact ((seq n).2.2 _ hq₁ _ hq₂).mono (fun _ hj _ _ => hj)
      · exact Eventually.of_forall (fun _ _ h' => (hq₂ h').elim)
    · exact Eventually.of_forall (fun _ h' => (hq₁ h').elim)
  have he' (n : ℕ) : ∃ j, P n j ∧ (n : ℝ) ≤ R n j ∧ ∀ i ∈ Finset.range n, Q n j i := by
    have hf : ∀ᶠ j in atTop, ∀ i ∈ Finset.range n, Q n j i :=
      (eventually_all_finset _).mpr (fun i _ => he n i)
    exact ((htest n).and (((seq n).2.1.eventually (eventually_ge_atTop (n : ℝ))).and hf)).exists
  choose d hp hr hd using he'
  refine ⟨d,hp,fun n => (seq n).1 (d n), tendsto_atTop_mono hr tendsto_natCast_atTop_atTop, ?_⟩
  intro a ha y hy
  obtain ⟨b,hb,hby⟩ := exists_rat_btwn hy
  obtain ⟨c,hc,hcy⟩ := exists_rat_btwn hby
  obtain ⟨i,hi⟩ := hq (b,c)
  filter_upwards [eventually_gt_atTop i] with n hn
  obtain ⟨h0,h1,hR,hh⟩ := (seq n).1 (d n)
  have hu := hd n i (Finset.mem_range.mpr hn)
  dsimp only [Q] at hu
  rw [hi] at hu
  refine lt_of_le_of_lt (le_trans ?_ (hu (ha.trans hb) hc).le) hcy
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact hmono _ h0 h1 (Nat.floor_mono (mul_le_mul_of_nonneg_right hb.le hR.le))

/-- Any strictly smaller concentric cube leaves a definite fraction of the
normalized square mass on the intervening annulus. This is the discrete
nonvanishing input to the passage to a locally uniform limit. -/
theorem BubbleSequence.annularMass {B : ℝ → ℕ → ℝ} {Kc : ℝ}
    {K : ℕ → ℝ} {R : ℕ → ℕ} (seq : BubbleSequence B Kc K R)
    {a c : ℝ} (ha : 0 < a) (hc : c < 1 - a) :
    ∀ᶠ j in atTop, c < (B (K j) (R j) - B (K j) ⌊a * R j⌋₊) / B (K j) (R j) := by
  filter_upwards [seq.2.2 a ha (1 - c) (by linarith)] with j hj
  rw [sub_div, div_self (seq.1 j).2.2.2.ne']
  linarith

end StrictIsing
end
