/-
Adapted from Zhongpu Qiu, Universal rotational invariance of two-point functions
in cubic lattice models, rp-rotation-lean, commit 371626b2359e5b23be0e87f1473fa389364db8a7.
CC BY 4.0. See third_party/Qiu/LICENSE and third_party/Qiu/README.md.
Modified for Lean 4.29.0, combined imports, sections and adjusted proofs.
-/
import StrictIsing.QiuTail

/-! Source 48 · MathlibProbe.FourierShellDensity. -/
section
/-! Large spatial annuli of a critical two-point tangent, in mathlib's 2π
Fourier convention. The real-space shell estimates enter as L¹ bounds on
each piece and its fourth translation difference. -/
noncomputable section
open MeasureTheory FourierTransform VectorFourier Real Filter Finset Set
open scoped Real FourierTransform Topology SchwartzMap
namespace IsingRotation.FourierShell
abbrev V := Space3

theorem norm_fourier_le_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : V → E) (p : V) : ‖𝓕 f p‖ ≤ ∫ x, ‖f x‖ :=
  VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _

/-- Fourth-order integration by parts along p. Lower derivatives need only
be integrable, so their potentially large L¹ norms do not enter the estimate. -/
theorem fourth_decay (f : V → ℂ) (hf : ContDiff ℝ 4 f)
    (hi : ∀ k : ℕ, k ≤ 4 → Integrable (iteratedFDeriv ℝ k f))
    (p : V) : ‖p‖^4 * ‖𝓕 f p‖ ≤ ∫ x, ‖iteratedFDeriv ℝ 4 f x‖ := by
  by_cases hp : p=0
  · simpa [hp] using (integral_nonneg (fun x : V => norm_nonneg (iteratedFDeriv ℝ 4 f x)))
  have hh := congrFun (Real.fourier_iteratedFDeriv (N:=4) hf
    (fun k hk => hi k (by exact_mod_cast hk)) (n:=4) (by norm_num)) p
  let m (_ : Fin 4) := p
  have he := ((𝓕 (iteratedFDeriv ℝ 4 f)) p).le_opNorm m
  have hb := norm_fourier_le_integral (iteratedFDeriv ℝ 4 f) p
  rw [hh] at he
  have hnorm : ‖fourierPowSMulRight (-innerSL ℝ) (𝓕 f) p 4 m‖ =
      (2*π)^4 * ((‖p‖^2)^4 * ‖𝓕 f p‖) := by
    have hv : ((innerSL ℝ) p) p = ‖p‖^2 := real_inner_self_eq_norm_sq p
    simp [fourierPowSMulRight_apply, m, abs_of_nonneg Real.pi_nonneg]
    erw [norm_smul, Real.norm_eq_abs]
    change |(-(((innerSL ℝ) p) p))^4| * ‖𝓕 f p‖ = _
    rw [hv, abs_of_nonneg (by positivity)]
    ring
  rw [hnorm, ← hh] at he
  simp only [m, prod_const, card_univ, Fintype.card_fin] at he
  have hp4 : 0 < ‖p‖^4 := pow_pos (norm_pos_iff.mpr hp) _
  have hpow : 1 ≤ (2*π)^4 := one_le_pow₀ (by linarith [Real.pi_gt_three])
  apply (le_of_mul_le_mul_right _ hp4 : _)
  calc (‖p‖^4 * ‖𝓕 f p‖)*‖p‖^4 = (‖p‖^2)^4 * ‖𝓕 f p‖ := by ring
    _ ≤ (2*π)^4 * ((‖p‖^2)^4 * ‖𝓕 f p‖) := le_mul_of_one_le_left (by positivity) hpow
    _ ≤ _ := he.trans (mul_le_mul_of_nonneg_right hb hp4.le)

def translateDifference (h : V) (f : V → ℂ) (x : V) : ℂ := f x - f (x+h)

theorem translateDifference_integrable (h : V) {f : V → ℂ} (hi : Integrable f)
    (k : ℕ) : Integrable ((translateDifference h)^[k] f) := by
  induction k with
  | zero => exact hi
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.sub (ih.comp_add_right h)

private def halfPeriod (p : V) : V := (1 / (2*‖p‖^2) : ℝ) • p

private theorem fourier_halfPeriod (f : V → ℂ) (hi : Integrable f) {p : V} (hp : p≠0)
    (k : ℕ) : ‖𝓕 f p‖ = (1/2:ℝ)^k * ‖𝓕 ((translateDifference (halfPeriod p))^[k] f) p‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    let F := (translateDifference (halfPeriod p))^[k] f
    have hf := translateDifference_integrable (halfPeriod p) hi k
    have hid : 𝓕 F p = (1/2:ℂ) • 𝓕 (translateDifference (halfPeriod p) F) p :=
      fourierIntegral_eq_half_sub_half_period_translate hp hf
    have hid' : ‖𝓕 F p‖ = (1/2:ℝ)*‖𝓕 (translateDifference (halfPeriod p) F) p‖ := by
      rw [hid, norm_smul]; norm_num
    rw [Function.iterate_succ_apply', pow_succ, ih, mul_assoc]
    exact congrArg ((1/2:ℝ)^k * ·) hid'

private theorem halfPeriod_norm {p : V} (hp : p≠0) : ‖halfPeriod p‖ = 1/(2*‖p‖) := by
  rw [halfPeriod, norm_smul, Real.norm_of_nonneg (by positivity)]
  field_simp [norm_ne_zero_iff.mpr hp]

/-- An L¹ estimate on actual fourth translations yields Fourier decay
even when fourth classical derivatives are unavailable. -/
theorem fourth_difference_decay (f : V → ℂ) (hi : Integrable f) {B : ℝ} (hB : 0 ≤ B)
    (hd : ∀ h : V, (∫ x, ‖((translateDifference h)^[4] f) x‖) ≤ B*‖h‖^4)
    {p : V} (hp : p≠0) : ‖p‖^4 * ‖𝓕 f p‖ ≤ B := by
  have h := (norm_fourier_le_integral _ p).trans (hd (halfPeriod p))
  rw [halfPeriod_norm hp] at h
  rw [fourier_halfPeriod f hi hp 4]
  calc _ ≤ ‖p‖^4 * ((1/2:ℝ)^4 * (B*(1/(2*‖p‖))^4)) := by gcongr
       _ = B / 256 := by field_simp [norm_ne_zero_iff.mpr hp]; ring
       _ ≤ B := by linarith

structure SpatialShells (f : ℕ → V → ℂ) (A : ℝ) : Prop where
  nonneg : 0 ≤ A
  integrable (j : ℕ) : Integrable (f j)
  mass (j : ℕ) : (∫ x, ‖f j x‖) ≤ A * (4:ℝ)^j
  fourth (j : ℕ) (h : V) :
    (∫ x, ‖((translateDifference h)^[4] (f j)) x‖) ≤ (A * (1/4:ℝ)^j)*‖h‖^4

private theorem integral_norm_iterated_difference (h : V) {f : V → ℂ} (hi : Integrable f)
    (k : ℕ) : (∫ x, ‖((translateDifference h)^[k] f) x‖) ≤
      2^k * ∫ x, ‖f x‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    let F := (translateDifference h)^[k] f
    have hiF : Integrable F := translateDifference_integrable h hi k
    rw [Function.iterate_succ_apply', pow_succ]
    calc
      _ ≤ ∫ x, ‖F x‖ + ‖F (x+h)‖ :=
        integral_mono (hiF.sub (hiF.comp_add_right h)).norm
          (hiF.norm.add (hiF.comp_add_right h).norm) (fun x => norm_sub_le ..)
      _ = 2 * (∫ x, ‖F x‖) := by
        rw [integral_add hiF.norm (hiF.comp_add_right h).norm,
          integral_add_right_eq_self (fun x => ‖F x‖) h]
        ring
      _ ≤ 2^k * 2 * (∫ x, ‖f x‖) := by dsimp [F]; linarith

/-- Only sub-shell-length increments need a fourth-difference estimate.
The elementary L¹ translation bound handles every longer step. -/
theorem spatialShells_of_short {f : ℕ → V → ℂ} {A : ℝ} (hA : 0 ≤ A)
    (hi : ∀ j, Integrable (f j)) (hm : ∀ j, (∫ x, ‖f j x‖) ≤ A * (4:ℝ)^j)
    (hd : ∀ j h, ‖h‖ ≤ (2:ℝ)^j →
      (∫ x, ‖((translateDifference h)^[4] (f j)) x‖) ≤ (A * (1/4:ℝ)^j)*‖h‖^4) :
    SpatialShells f (16*A) := by
  refine ⟨by positivity, hi, fun j => (hm j).trans (by gcongr; linarith), ?_⟩
  intro j h
  by_cases hsmall : ‖h‖ ≤ (2:ℝ)^j
  · apply (hd j h hsmall).trans
    gcongr; linarith
  · have hv : (2:ℝ)^j ≤ ‖h‖ := le_of_not_ge hsmall
    have hz : (4:ℝ)^j * (4:ℝ)^j = ((2:ℝ)^j)^4 := by
      calc (4:ℝ)^j * 4^j = (4*4:ℝ)^j := (mul_pow ..).symm
           _ = ((2:ℝ)^4)^j := by norm_num
           _ = _ := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    have hpower : (4:ℝ)^j ≤ (1/4:ℝ)^j * ‖h‖^4 := by
      rw [one_div, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity), hz]
      exact pow_le_pow_left₀ (by positivity) hv 4
    calc _ ≤ 2^4 * (∫ x, ‖f j x‖) := integral_norm_iterated_difference h (hi j) 4
         _ ≤ (16*A) * 4^j := by nlinarith [hm j]
         _ ≤ _ := by rw [mul_assoc (16*A)]; exact mul_le_mul_of_nonneg_left hpower (by positivity)

private theorem difference_outside {f : V → ℂ} {r : ℝ}
    (hs : ∀ x, r ≤ ‖x‖ → f x = 0) (h : V) (k : ℕ) :
    ∀ x, r + k*‖h‖ ≤ ‖x‖ → ((translateDifference h)^[k] f) x = 0 := by
  induction k with
  | zero => simpa using hs
  | succ k ih =>
    intro x hx
    have hnorm : ‖x‖ ≤ ‖x+h‖ + ‖h‖ := by simpa using norm_sub_le (x+h) h
    push_cast at hx
    have hx' : r+k*‖h‖ ≤ ‖x‖ := by nlinarith [norm_nonneg h]
    have hxh : r+k*‖h‖ ≤ ‖x+h‖ := by nlinarith
    rw [Function.iterate_succ_apply']
    exact sub_eq_zero.mpr ((ih x hx').trans (ih (x+h) hxh).symm)

theorem norm_integral_from_ball {u : V → ℂ} {D r : ℝ} (hr : 0<r)
    (hi : Integrable u) (hs : ∀ x, r ≤ ‖x‖ → u x=0) (hm : ∀ x, ‖u x‖ ≤ D) :
    (∫ x, ‖u x‖) ≤ volume.real (Metric.ball (0:V) 1) * r^3 * D := by
  have hvol : volume.real (Metric.ball (0:V) r) = r^3 * volume.real (Metric.ball (0:V) 1) := by
    rw [measureReal_def, volume.addHaar_ball_of_pos (0:V) hr, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
    simp [V, Space3, measureReal_def]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s:=Metric.ball (0:V) r)
    (fun x hx => by rw [hs x (by simpa using hx), norm_zero])]
  calc _ ≤ ∫ x in Metric.ball (0:V) r, D :=
          setIntegral_mono_on hi.norm.integrableOn (integrableOn_const measure_ball_lt_top.ne)
            Metric.isOpen_ball.measurableSet (fun x _ => hm x)
       _ = _ := by rw [setIntegral_const, smul_eq_mul, hvol]; ring

/-- For dyadic annuli of spatial scale L=2^j, pointwise size O(L⁻¹)
and fourth increments O(|h|⁴L⁻⁵) at |h|≤L suffice for all shell estimates.
A ball of radius 4L covers the initial spatial support. No classical
fourth derivative of the profile is required. -/
theorem spatialShells_of_pointwise {f : ℕ → V → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hi : ∀ j, Integrable (f j))
    (hs : ∀ j x, 4*(2:ℝ)^j ≤ ‖x‖ → f j x = 0)
    (hm : ∀ j x, ‖f j x‖ ≤ C/(2:ℝ)^j)
    (hd : ∀ j h x, ‖h‖ ≤ (2:ℝ)^j →
      ‖((translateDifference h)^[4] (f j)) x‖ ≤ C*‖h‖^4/((2:ℝ)^j)^5) :
    ∃ A, SpatialShells f A := by
  let v : ℝ := volume.real (Metric.ball (0:V) 1)
  have hv : 0 ≤ v := ENNReal.toReal_nonneg
  refine ⟨16*(v*8^3*C), spatialShells_of_short (by positivity) hi ?_ ?_⟩
  · intro j
    let L : ℝ := 2^j
    have hL : 0 < L := by dsimp [L]; positivity
    have h4 : (4:ℝ)^j = L^2 := by
      dsimp [L]; rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
    have hx := norm_integral_from_ball (r:=8*L) (by positivity) (hi j)
      (fun x hx => hs j x (by change 4*L ≤ ‖x‖; linarith)) (hm j)
    calc _ ≤ v*(8*L)^3*(C/L) := hx
         _ = _ := by rw [h4]; field_simp
  · intro j h hh
    let L : ℝ := 2^j
    have hL : 0 < L := by dsimp [L]; positivity
    have h4 : (4:ℝ)^j = L^2 := by
      dsimp [L]; rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
    have hx := norm_integral_from_ball (r:=8*L) (by positivity)
      (translateDifference_integrable h (hi j) 4)
      (fun x hx => difference_outside (hs j) h 4 x (by change 4*L+4*‖h‖ ≤ ‖x‖; change ‖h‖ ≤ L at hh; linarith)) (fun x => hd j h x hh)
    calc _ ≤ v*(8*L)^3*(C*‖h‖^4/L^5) := hx
         _ = _ := by rw [one_div, inv_pow, h4]; field_simp

theorem SpatialShells.low {f A} (h : SpatialShells f A) (j : ℕ) (p : V) :
    ‖𝓕 (f j) p‖ ≤ A*(4:ℝ)^j := (norm_fourier_le_integral _ _).trans (h.mass j)

theorem SpatialShells.high {f A} (h : SpatialShells f A) (j : ℕ) {p : V} (hp : p ≠ 0) :
    ‖𝓕 (f j) p‖ ≤ (A/‖p‖^4)*(1/4:ℝ)^j := by
  have hx := fourth_difference_decay _ (h.integrable j)
    (mul_nonneg h.nonneg (by positivity)) (h.fourth j) hp
  have ht : 0 < ‖p‖^4 := pow_pos (norm_pos_iff.mpr hp) _
  rw [div_mul_eq_mul_div, le_div_iff₀ ht, mul_comm]
  exact hx

private lemma shell_geom : Summable (fun j : ℕ => (1/4:ℝ)^j) :=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)

private lemma prefix_geom (k : ℕ) : ∑ j ∈ Finset.range k, (4:ℝ)^j ≤ 4^k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    linarith [show (0:ℝ) ≤ 4^k by positivity]

/-- The two parts of the series are split at the individual frequency.
This is the step that improves the crude |p|⁻⁴ sum to |p|⁻². -/
private lemma dyadic_bound (a : ℕ → ℝ) (ha : ∀ j, 0 ≤ a j) {A u : ℝ}
    (hA : 0 ≤ A) (hu : 0 < u) (low : ∀ j, a j ≤ A*4^j)
    (high : ∀ j, a j ≤ (A*u^2)*(1/4:ℝ)^j) :
    ∑' j, a j ≤ 6*A*u := by
  obtain ⟨k,huk,hku⟩ : ∃ k : ℕ, u ≤ (4:ℝ)^k ∧ (k=0 ∨ (4:ℝ)^k ≤ 4*u) := by
    by_cases h : 1 ≤ u
    · obtain ⟨k, hk, hk'⟩ := exists_nat_pow_near h (show (1:ℝ) < 4 by norm_num)
      refine ⟨k+1,hk'.le,Or.inr ?_⟩
      rw [pow_succ]; linarith
    · exact ⟨0,by simpa using (le_of_not_ge h), Or.inl rfl⟩
  have hs : Summable a :=
    Summable.of_nonneg_of_le ha high (shell_geom.mul_left _)
  have hlo : ∑ j ∈ Finset.range k, a j ≤ (4*A)*u := by
    rcases hku with rfl|hk
    · simp [mul_nonneg (by positivity : 0 ≤ 4*A) hu.le]
    · calc _ ≤ ∑ j ∈ Finset.range k, A*4^j := Finset.sum_le_sum fun j _ => low j
           _ ≤ A * 4^k := by rw [← Finset.mul_sum]; gcongr; exact prefix_geom k
           _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hk hA]
  have hpart (j : ℕ) : a (j+k) ≤ (A*u)*(1/4:ℝ)^j := by
    have hk : u*(1/4:ℝ)^k ≤ 1 := by
      rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_one (by positivity)]; exact huk
    calc _ ≤ (A*u^2) * ((1/4:ℝ)^j*(1/4:ℝ)^k) := by simpa only [pow_add] using high (j+k)
         _ = ((A*u)*(1/4:ℝ)^j)*(u*(1/4:ℝ)^k) := by ring
         _ ≤ _ := mul_le_of_le_one_right (by positivity) hk
  have ht : ∑' j, a (j+k) ≤ (A*u)*2 := by
    calc
      _ ≤ ∑' j : ℕ, (A*u)*(1/4:ℝ)^j :=
        ((summable_nat_add_iff k).mpr hs).tsum_le_tsum hpart (shell_geom.mul_left _)
      _ ≤ _ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)]
        gcongr; norm_num
  rw [← hs.sum_add_tsum_nat_add k]
  linarith

def shellDensity (f : ℕ → V → ℂ) (p : V) : ℂ := ∑' j, 𝓕 (f j) p

theorem SpatialShells.summable_norm {f A} (h : SpatialShells f A) {p : V} (hp : p ≠ 0) :
    Summable (fun j => ‖𝓕 (f j) p‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => h.high _ hp)
    (shell_geom.mul_left _)

theorem SpatialShells.absolute_density_bound {f A} (h : SpatialShells f A) {p : V} (hp : p ≠ 0) :
    ∑' j, ‖𝓕 (f j) p‖ ≤ (6*A)/‖p‖^2 := by
  rw [div_eq_mul_inv]
  apply dyadic_bound _ (fun _ => norm_nonneg _) h.nonneg (by positivity) (fun j => h.low j p)
  intro j
  convert h.high j hp using 1
  ring

theorem SpatialShells.continuousOn_density {f A} (h : SpatialShells f A) :
    ContinuousOn (shellDensity f) {0}ᶜ := by
  intro p hp
  have hp' : p ≠ 0 := hp
  let r := ‖p‖/2
  have hr : 0 < r := half_pos (norm_pos_iff.mpr hp')
  let U := {q : V | r < ‖q‖}
  have hopen : IsOpen U := isOpen_lt continuous_const continuous_norm
  have hmem : p ∈ U := by change ‖p‖/2 < ‖p‖; linarith [norm_pos_iff.mpr hp']
  have cont : ContinuousOn (shellDensity f) U := by
    refine continuousOn_tsum ?_ (shell_geom.mul_left (A/r^4)) ?_
    · intro j
      exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (innerSL ℝ (E:=V)).continuous₂ (h.integrable j)).continuousOn
    · intro j q hq
      change r < ‖q‖ at hq
      apply (h.high j (norm_pos_iff.mp (hr.trans hq))).trans
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left h.nonneg (pow_pos hr _)
        (pow_le_pow_left₀ hr.le hq.le 4)) (by positivity)
  exact (cont.continuousAt (hopen.mem_nhds hmem)).continuousWithinAt

theorem SpatialShells.density_bound {f A} (h : SpatialShells f A) {p : V} (hp : p ≠ 0) :
    ‖shellDensity f p‖ ≤ (6*A)/‖p‖^2 :=
  (norm_tsum_le_tsum_norm (h.summable_norm hp)).trans (h.absolute_density_bound hp)

/- Lean 4.29 compatibility. In dimension three the radial Jacobian exactly
cancels the inverse-square singularity, leaving an integrable constant
on each finite interval. -/
private theorem inverse_square_ball (C r : ℝ) :
    IntegrableOn (fun p : V => C / ‖p‖^2) (Metric.ball 0 r) := by
  let w (t : ℝ) := if t < r then C / t^2 else 0
  have hw : Integrable (fun p : V => w ‖p‖) := by
    apply (integrable_fun_norm_addHaar (volume : Measure V) (f := w)).mpr
    have hc : IntegrableOn (fun _ : ℝ => C) (Ioo 0 r) := integrableOn_const measure_Ioo_lt_top.ne
    refine (hc.integrable_indicator measurableSet_Ioo).integrableOn.congr_fun ?_ measurableSet_Ioi
    intro t ht
    have hp : 0 < t := ht
    by_cases hr : t < r
    · rw [indicator_of_mem (show t ∈ Ioo (0:ℝ) r from ⟨hp,hr⟩)]
      norm_num [w, hr, V, Space3, smul_eq_mul]
      field_simp
    · rw [indicator_of_notMem (show t ∉ Ioo (0:ℝ) r from fun h => hr h.2)]
      simp [w,hr]
  refine hw.integrableOn.congr_fun ?_ Metric.isOpen_ball.measurableSet
  intro p hp
  have h : ‖p‖ < r := by simpa [Metric.mem_ball] using hp
  simp [w,h]

/-- The |p|⁻² majorant is locally integrable in dimension three.
The value assigned to the density at the single point p=0 is immaterial. -/
theorem SpatialShells.density_locallyIntegrable {f A} (h : SpatialShells f A) :
    LocallyIntegrable (shellDensity f) volume := by
  intro x
  have hx : x ∈ Metric.ball (0:V) (‖x‖+1) := by simp [Metric.mem_ball]
  refine ⟨_, Metric.isOpen_ball.mem_nhds hx, ?_⟩
  apply (inverse_square_ball (6*A) (‖x‖+1)).integrable.mono'
    (measurable_of_continuousOn_compl_singleton 0 h.continuousOn_density).aestronglyMeasurable.restrict
  filter_upwards [ae_restrict_of_ae (volume.ae_ne (0:V))] with p hp
  exact h.density_bound hp

theorem fourier_pair_integral {u : V → ℂ} (hu : Integrable u) (φ : 𝓢(V,ℂ)) :
    ∫ p, 𝓕 u p * φ p = ∫ x, u x * (𝓕 φ) x := by
  simpa using (VectorFourier.integral_fourierIntegral_smul_eq_flip
    (L:=innerₗ V) Real.continuous_fourierChar continuous_inner hu φ.integrable)

private theorem weightedTest_integrable (A : ℝ) (hA : 0 ≤ A) (φ : 𝓢(V,ℂ)) :
    Integrable (fun p : V => (A/‖p‖^2)*‖φ p‖) := by
  let B := Metric.ball (0:V) 1
  let b (p : V) := (A/‖p‖^2)*‖φ p‖
  have hm : Measurable b := by dsimp [b]; fun_prop
  have hpos (p : V) : 0 ≤ b p := by dsimp [b]; positivity
  have hnear : IntegrableOn b B := by
    apply (inverse_square_ball (A * SchwartzMap.seminorm ℝ 0 0 φ) 1).integrable.mono'
      hm.aestronglyMeasurable.restrict
    apply Filter.Eventually.of_forall
    intro p
    rw [Real.norm_of_nonneg (hpos p)]
    calc b p ≤ (A/‖p‖^2)*(SchwartzMap.seminorm ℝ 0 0 φ) := by
           dsimp [b]; gcongr; exact SchwartzMap.norm_le_seminorm ℝ φ p
         _ = _ := by ring
  have hfar : IntegrableOn b Bᶜ := by
    apply ((φ.integrable.norm.const_mul A).integrableOn (s:=Bᶜ)).mono' hm.aestronglyMeasurable.restrict
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet.compl] with p hp
    have hv : 1 ≤ ‖p‖ := by simpa [B, Metric.mem_ball, dist_zero_right] using hp
    rw [Real.norm_of_nonneg (hpos p)]
    dsimp [b]
    exact mul_le_mul_of_nonneg_right (div_le_self hA (one_le_pow₀ hv)) (norm_nonneg _)
  simpa only [B, Set.union_compl_self, integrableOn_univ] using hnear.union hfar

/-- The real-space dyadic decomposition computes the Fourier density on every
Schwartz test, including tests meeting zero frequency. -/
theorem SpatialShells.tested_density {f A} (h : SpatialShells f A) (φ : 𝓢(V,ℂ)) :
    Tendsto (fun N => ∑ j ∈ Finset.range N, ∫ x, (f j x) * (𝓕 φ) x)
      atTop (𝓝 (∫ p, shellDensity f p * φ p)) := by
  have hcont (j : ℕ) : Continuous (𝓕 (f j)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ (E:=V)).continuous₂ (h.integrable j)
  let S (N : ℕ) (p : V) := ∑ j ∈ Finset.range N, 𝓕 (f j) p * φ p
  have hS (N) : Continuous (S N) := continuous_finset_sum _ fun j _ =>
    (hcont j).mul φ.continuous
  have hconv : Tendsto (fun N => ∫ p, S N p) atTop
      (𝓝 (∫ p, shellDensity f p * φ p)) := by
    apply tendsto_integral_of_dominated_convergence (fun p : V => (6*A/‖p‖^2)*‖φ p‖)
      (fun n => (hS n).aestronglyMeasurable) (weightedTest_integrable _ (mul_nonneg (by norm_num) h.nonneg) φ)
    · intro N
      filter_upwards [volume.ae_ne (0:V)] with p hp
      have hsum := (h.summable_norm hp).sum_le_tsum (Finset.range N) (fun i _ => norm_nonneg _)
      calc ‖S N p‖ ≤ ∑ j ∈ Finset.range N, ‖𝓕 (f j) p * φ p‖ := norm_sum_le _ _
           _ = (∑ j ∈ Finset.range N, ‖𝓕 (f j) p‖)*‖φ p‖ := by simp [Finset.sum_mul]
           _ ≤ _ := mul_le_mul_of_nonneg_right (hsum.trans (h.absolute_density_bound hp)) (norm_nonneg _)
    · filter_upwards [volume.ae_ne (0:V)] with p hp
      exact (((h.summable_norm hp).of_norm.hasSum).mul_right (φ p)).tendsto_sum_nat
  convert hconv using 1
  funext N
  rw [show (∫ p, S N p) = ∑ j ∈ Finset.range N, ∫ p, 𝓕 (f j) p * φ p from
    integral_finset_sum _ (fun j _ => φ.integrable.bdd_mul (hcont j).aestronglyMeasurable
      (Filter.Eventually.of_forall (norm_fourier_le_integral (f j))))]
  exact Finset.sum_congr rfl fun j _ => (fourier_pair_integral (h.integrable j) φ).symm

theorem bounded_inner_and_contact (c : ℂ) (u : V → ℂ)
    {f A} (h : SpatialShells f A) {p : V} (hp : p ≠ 0) :
    ‖c + 𝓕 u p + shellDensity f p‖ ≤ ‖c‖ + (∫ x, ‖u x‖) + (6*A)/‖p‖^2 := by
  exact (norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans
    (add_le_add (le_refl _) (norm_fourier_le_integral u p))) (h.density_bound hp))

/-- A spatial contact contributes the constant high-frequency limit. -/
theorem tendsto_contact (c : ℂ) (u : V → ℂ) {f A} (h : SpatialShells f A) :
    Tendsto (fun p => c + 𝓕 u p + shellDensity f p) (cocompact V) (𝓝 c) := by
  have ht : Tendsto (fun p : V => ‖p‖) (cocompact V) atTop := tendsto_norm_cocompact_atTop
  have hb : Tendsto (fun p : V => (6*A)/‖p‖^2) (cocompact V) (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      ((ht.inv_tendsto_atTop.pow 2).const_mul (6*A))
  have hzero : Tendsto (shellDensity f) (cocompact V) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero' (.of_forall fun _ => norm_nonneg _)
      ((ht.eventually_gt_atTop 0).mono fun _ hp => h.density_bound (norm_pos_iff.mp hp)) hb
  have hu : Tendsto (𝓕 u) (cocompact V) (𝓝 0) := tendsto_integral_exp_inner_smul_cocompact u
  simpa using (tendsto_const_nhds (x:=c)).add hu |>.add hzero

/-- An even real spatial density has a real Fourier transform, without an
integrability assumption besides Bochner's usual convention at undefined integrals. -/
theorem conj_fourier_real_even (u : V → ℝ) (he : ∀ x, u (-x) = u x) (p : V) :
    starRingEnd ℂ (𝓕 (fun x => (u x:ℂ)) p) = 𝓕 (fun x => (u x:ℂ)) p := by
  rw [Real.fourier_eq']
  erw [← integral_conj]
  nth_rw 2 [← integral_neg_eq_self]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  simp [smul_eq_mul, ← Complex.exp_conj, he, map_ofNat]

/-- Assemble one Fourier test from a real, even spatial partition and
its integrable frequency sum. This also applies to a test vanishing at zero. -/
theorem fourier_test_of_even_partition (μ : Measure V) (c : ℝ) (u : V → ℝ)
    (sh : ℕ → V → ℝ) (hi : Integrable (fun x => (u x:ℂ))) (he : ∀ x, u (-x) = u x)
    (hse : ∀ j x, sh j (-x) = sh j x)
    (hμ : ∀ ψ : 𝓢(V,ℂ), Tendsto (fun N => (c:ℂ)*ψ 0 + (∫ x, (u x:ℂ)*ψ x) +
        ∑ j ∈ Finset.range N, ∫ x, (sh j x:ℂ)*ψ x)
      atTop (𝓝 (∫ x, ψ x ∂μ)))
    (φ : 𝓢(V,ℂ)) (hsint : Integrable (fun p => shellDensity (fun j x => (sh j x:ℂ)) p*φ p))
    (ht : Tendsto (fun N => ∑ j ∈ Finset.range N, ∫ x, (sh j x:ℂ)*(𝓕 φ) x) atTop
      (𝓝 (∫ p, shellDensity (fun j x => (sh j x:ℂ)) p*φ p))) :
    (∫ x, (𝓕 φ) x ∂μ) = ∫ p, ((((c:ℂ) + 𝓕 (fun x => (u x:ℂ)) p +
      shellDensity (fun j x => (sh j x:ℂ)) p).re : ℂ) * φ p) := by
  let U : V → ℂ := fun x => u x
  let f : ℕ → V → ℂ := fun j x => sh j x
  let D (p : V) := (c:ℂ) + 𝓕 U p + shellDensity f p
  change (∫ x, (𝓕 φ) x ∂μ) = ∫ p, ((D p).re:ℂ)*φ p
  have hreal (p : V) : ((D p).re:ℂ)=D p := by
    apply Complex.conj_eq_iff_re.mp
    simp only [D, shellDensity, map_add, Complex.conj_ofReal, Complex.conj_tsum,
      U, conj_fourier_real_even u he p, f, fun j => conj_fourier_real_even (sh j) (hse j) p]
  have huC : Continuous (𝓕 U) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ (E:=V)).continuous₂ hi
  have hcint : Integrable (fun p => (c:ℂ)*φ p) := φ.integrable.const_mul _
  have huint : Integrable (fun p => 𝓕 U p*φ p) := φ.integrable.bdd_mul huC.aestronglyMeasurable
    (.of_forall (norm_fourier_le_integral U))
  have h0 : (𝓕 φ) 0 = ∫ p, φ p := by
    change 𝓕 (φ : V → ℂ) 0 = _
    simp [Real.fourier_eq]
  have heq :
      (c:ℂ)*(𝓕 φ) 0 + (∫ x, U x*(𝓕 φ) x) + (∫ p, shellDensity f p*φ p) =
        ∫ p, D p*φ p := by
    simp only [D, add_mul]
    have hcu : Integrable (fun p => (c:ℂ)*φ p + 𝓕 U p*φ p) := hcint.add huint
    erw [integral_add hcu hsint, integral_add hcint huint, h0,
      integral_const_mul, fourier_pair_integral hi φ]
    rfl
  have hseq : Tendsto (fun N => (c:ℂ)*(𝓕 φ) 0 + (∫ x, U x*(𝓕 φ) x) +
      ∑ j ∈ Finset.range N, ∫ x, f j x*(𝓕 φ) x) atTop
      (𝓝 ((c:ℂ)*(𝓕 φ) 0 + (∫ x, U x*(𝓕 φ) x) + ∫ p, shellDensity f p*φ p)) :=
    tendsto_const_nhds.add ht
  calc (∫ x, (𝓕 φ) x ∂μ) =
        (c:ℂ)*(𝓕 φ) 0 + (∫ x, U x*(𝓕 φ) x) + (∫ p, shellDensity f p*φ p) :=
      tendsto_nhds_unique (hμ (𝓕 φ)) hseq
    _ = ∫ p, D p*φ p := heq
    _ = _ := integral_congr_ae (.of_forall fun p => congrArg (·*φ p) (hreal p).symm)

set_option maxHeartbeats 2500000 in
/-- Spatial dyadic approximation of μ on Schwartz tests, with its contact
at zero isolated, gives the real Fourier density used by the rotation theorem. -/
theorem hasTwoPointFourierDensity_of_spatialShells
    (μ : Measure V) (c : ℝ) (u : V → ℝ) (sh : ℕ → V → ℝ) (A : ℝ)
    (hi : Integrable (fun x => (u x:ℂ))) (he : ∀ x, u (-x) = u x)
    (hs : SpatialShells (fun j x => (sh j x:ℂ)) A)
    (hse : ∀ j x, sh j (-x) = sh j x)
    (hμ : ∀ ψ : 𝓢(V,ℂ), Tendsto (fun N => (c:ℂ)*ψ 0 + (∫ x, (u x:ℂ)*ψ x) +
        ∑ j ∈ Finset.range N, ∫ x, (sh j x:ℂ)*ψ x)
      atTop (𝓝 (∫ x, ψ x ∂μ))) :
    HasTwoPointFourierDensity μ (fun p =>
      ((c:ℂ) + 𝓕 (fun x => (u x:ℂ)) p + shellDensity (fun j x => (sh j x:ℂ)) p).re) := by
  intro φ
  apply fourier_test_of_even_partition μ c u sh hi he hse hμ φ _ (hs.tested_density φ)
  apply (weightedTest_integrable (6*A) (mul_nonneg (by norm_num) hs.nonneg) φ).mono'
    ((measurable_of_continuousOn_compl_singleton 0 hs.continuousOn_density).aestronglyMeasurable.mul
      φ.continuous.aestronglyMeasurable)
  filter_upwards [volume.ae_ne (0:V)] with x hx
  change ‖shellDensity (fun j z => (sh j z:ℂ)) x * φ x‖ ≤ _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hs.density_bound hx) (norm_nonneg _)

end IsingRotation.FourierShell
end
end

/-! Source 49 · MathlibProbe.IsingOffOriginBounds. -/
section
/-! Pointwise size of an off-origin spatial two-point limit. The lattice
estimate is the susceptibility-normalized reflected packet bound. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace IsingScaling.Packet
open IsingRotation

theorem OffOriginLimit.nonneg_of_free {β : ℝ} {g : Site → ℝ} (hg : IsFreeTwoPoint β g)
    (hβ : 0 ≤ β) {R : ℕ → ℕ} (hR : Tendsto R atTop atTop) {f : Space → ℝ}
    (hsp : OffOriginLimit g R f) (x : Space) (hx : x ≠ 0) : 0 ≤ f x := by
  obtain ⟨hn, hχ⟩ := hg.positive_cube_mass hβ
  apply ge_of_tendsto (hsp x hx _ (gridIndex_scaled_tendsto (v := fun _ => x) hR tendsto_const_nhds))
  exact Eventually.of_forall fun n => mul_nonneg (div_nonneg (by positivity) (hχ _).le) (hn _)

theorem site_coordinate_density {β : ℝ} {g : Site → ℝ}
    (hg : IsFreeTwoPoint β g) (hβ : 0 ≤ β) (a : Site) (i : Fin 3) (r : ℕ)
    (hi : 2 ≤ (a i).natAbs) (hr : 0 < r) :
    ((min (a i).natAbs r : ℕ):ℝ)^3 * g a ≤ 1728*susceptibility g r := by
  let p := Equiv.swap 0 i
  let s : Fin 3 → Bool := fun _ => decide (a i < 0)
  let b := signedPerm p s a
  have h0 : b 0 = ((a i).natAbs : ℤ) := by
    change (if decide (a i < 0) then -(a (p 0)) else a (p 0)) = _
    rw [show p 0 = i from Equiv.swap_apply_left _ _, Int.natCast_natAbs]
    by_cases h : a i < 0
    · simp [h,abs_of_neg h]
    · simp [h,abs_of_nonneg (le_of_not_gt h)]
  have hb : ![((a i).natAbs : ℤ), b 1,b 2] = b := by
    funext j; fin_cases j
    · exact h0.symm
    · rfl
    · rfl
  have H := hg.site_susceptibility_density hβ (a i).natAbs r hi hr (b 1) (b 2)
    (Equiv.refl _) (fun _ => false)
  rw [freeLimit_signedPerm hg, hb, show g b = g a from freeLimit_signedPerm hg p s a] at H
  exact H

/-- The actual coordinate bound keeps its lattice constant after passing to
the moving grid of any thermodynamic two-point limit. -/
theorem OffOriginLimit.coordinate_density {β : ℝ} {g : Site → ℝ} (hg : IsFreeTwoPoint β g)
    (hβ : 0 ≤ β) {R : ℕ → ℕ} (hR : Tendsto R atTop atTop) {f : Space → ℝ}
    (hsp : OffOriginLimit g R f) (x : Space) (hx : x ≠ 0) (i : Fin 3) :
    (min |x i| 1)^3 * f x ≤ 1728 := by
  by_cases hxi : x i = 0
  · simp [hxi]
  let q (n : ℕ) := gridIndex (R n) x
  let k (n : ℕ) := (q n i).natAbs
  have ht := gridIndex_scaled_tendsto (v := fun _ => x) hR tendsto_const_nhds
  have hcoord := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousAt.tendsto.comp ht
  have ha : Tendsto (fun n => (k n:ℝ)/(R n:ℝ)) atTop (𝓝 |x i|) := by
    have he (n : ℕ) : (k n:ℝ)/(R n:ℝ) = |(scaledSite (R n) (q n)) i| := by
      change (((q n i).natAbs:ℝ) / (R n:ℝ)) = |(q n i:ℝ)/(R n:ℝ)|
      simp only [Nat.cast_natAbs, Int.cast_abs, abs_div, abs_of_nonneg (Nat.cast_nonneg (R n) : (0:ℝ) ≤ R n)]
    simp_rw [he]
    exact hcoord.abs
  have hone : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hlim := ((ha.min hone).pow 3).mul (hsp x hx q ht)
  apply le_of_tendsto hlim
  have hab := abs_pos.mpr hxi
  have h2 : 0 < |x i|/2 := half_pos hab
  have hRR : Tendsto (fun n => (R n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hR
  filter_upwards [ha.eventually_const_lt (half_lt_self hab),
    hRR.eventually_ge_atTop (2/(|x i|/2)),hR.eventually_ge_atTop 1] with n hnear hlarge hpos
  have hr : 0 < (R n:ℝ) := by exact_mod_cast (show 0 < R n by omega)
  have hk : 2 ≤ k n := by
    have h₁ := (lt_div_iff₀ hr).mp hnear
    have h₂ := (div_le_iff₀ h2).mp hlarge
    exact_mod_cast (show (2:ℝ) ≤ (k n:ℝ) by nlinarith only [h₁,h₂])
  have hχ := (hg.positive_cube_mass hβ).2 (R n)
  have hh := site_coordinate_density hg hβ (q n) i (R n) hk (by omega)
  change min ((k n:ℝ)/(R n:ℝ)) 1 ^ 3 * (normalization g (R n)*g (q n)) ≤ _
  have htmin : min ((k n:ℝ)/(R n:ℝ)) 1 = ((min (k n) (R n):ℕ):ℝ)/(R n:ℝ) := by
    simpa only [div_self hr.ne',Nat.cast_min] using min_div_div_right hr.le (k n:ℝ) (R n:ℝ)
  rw [htmin]
  calc _ = ((min (k n) (R n):ℕ):ℝ)^3 * g (q n) / susceptibility g (R n) := by
            unfold normalization; field_simp
       _ ≤ _ := (div_le_iff₀ hχ).2 hh

theorem OffOriginLimit.boundedAwayFromOrigin_of_free {β : ℝ} {g : Site → ℝ}
    (hg : IsFreeTwoPoint β g) (hβ : 0 ≤ β) {R : ℕ → ℕ} (hR : Tendsto R atTop atTop)
    {f : Space → ℝ} (hsp : OffOriginLimit g R f) : BoundedAwayFromOrigin f := by
  intro ε hε
  let δ := min (ε/3) 1
  have hδ : 0 < δ := lt_min (by positivity) zero_lt_one
  refine ⟨1728/δ^3, fun x hx => ?_⟩
  have hn : x ≠ 0 := norm_pos_iff.mp (hε.trans_le hx)
  have hi : ∃ i, ε/3 ≤ |x i| := by
    by_contra! hh
    have hsq (i : Fin 3) : (x i)^2 < (ε/3)^2 := sq_lt_sq.mpr
      (by simpa only [abs_of_pos (by positivity : 0<ε/3)] using hh i)
    have hnorm := EuclideanSpace.real_norm_sq_eq x
    rw [Fin.sum_univ_three] at hnorm
    have he := pow_le_pow_left₀ hε.le hx 2
    nlinarith only [he,hnorm,hsq 0,hsq 1,hsq 2,sq_pos_of_pos hε]
  obtain ⟨i, hi⟩ := hi
  have hfx := hsp.nonneg_of_free hg hβ hR x hn
  rw [Real.norm_eq_abs, abs_of_nonneg hfx,le_div_iff₀ (pow_pos hδ 3),mul_comm]
  exact (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hδ.le (min_le_min_right 1 hi) 3) hfx).trans
    (hsp.coordinate_density hg hβ hR x hn i)

end IsingScaling.Packet
end
end

/-! Source 50 · MathlibProbe.IsingTangentAperture. -/
section
/-! Compact off-origin bounds and exact testing of lattice cell densities. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology CompactlySupported
namespace IsingScaling.Packet

/-- The sequential spatial convergence hypothesis also applies on every
strictly increasing subsequence, filling skipped indices with genuine
rounded sites converging to the *same* test point. -/
theorem OffOriginLimit.subseq {g : Site → ℝ} {R : ℕ → ℕ} {f : Space → ℝ}
    (hsp : OffOriginLimit g R f) (hR : Tendsto R atTop atTop)
    {u : ℕ → ℕ} (hu : StrictMono u) : OffOriginLimit g (R ∘ u) f := by
  classical
  intro v hv q hq
  let Q (j : ℕ) := if j ∈ range u then q (Function.invFun u j) else gridIndex (R j) v
  have hQ (n : ℕ) : Q (u n) = q n := by
    simp [Q,Function.leftInverse_invFun hu.injective n]
  have hr := gridIndex_scaled_tendsto (v := fun _ => v) hR tendsto_const_nhds
  have hfull : Tendsto (fun j => scaledSite (R j) (Q j)) atTop (𝓝 v) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨n₁,hn₁⟩ := Metric.tendsto_atTop.1 hq ε hε
    obtain ⟨n₂,hn₂⟩ := Metric.tendsto_atTop.1 hr ε hε
    refine ⟨max (u n₁) n₂,fun j hj => ?_⟩
    by_cases hm : j ∈ range u
    · obtain ⟨m,rfl⟩ := hm
      rw [hQ]
      exact hn₁ m (hu.le_iff_le.mp (le_of_max_le_left hj))
    · rw [show Q j = gridIndex (R j) v by simp only [Q,if_neg hm]]
      exact hn₂ j (le_of_max_le_right hj)
  have hh := (hsp v hv Q hfull).comp hu.tendsto_atTop
  simpa only [Function.comp_def,hQ] using hh

/-- On every compact set disjoint from the contact point the normalized
lattice correlations have an eventual uniform bound. -/
theorem OffOriginLimit.eventually_bounded {g : Site → ℝ} {R : ℕ → ℕ} {f : Space → ℝ}
    (hsp : OffOriginLimit g R f) (hR : Tendsto R atTop atTop)
    (hf : ContinuousOn f {0}ᶜ) {K : Set Space} (hK : IsCompact K) (h0 : 0 ∉ K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, ∀ k : Site, scaledSite (R n) k ∈ K →
      ‖normalization g (R n)*g k‖ ≤ B := by
  have hsub : K ⊆ {0}ᶜ := fun _ hv h => h0 (Set.mem_singleton_iff.mp h ▸ hv)
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn (hf.mono hsub)
  refine ⟨max C 0+1,by positivity,?_⟩
  by_contra hn
  have hh : ∃ᶠ n in atTop, ∃ k, scaledSite (R n) k ∈ K ∧ max C 0+1 < ‖normalization g (R n)*g k‖ := by
    simpa only [Filter.Frequently,not_exists,not_and,not_lt] using hn
  obtain ⟨u,hu,hh⟩ := extraction_of_frequently_atTop hh
  choose q hq hbig using hh
  obtain ⟨a,ha,v,hv,hlim⟩ := hK.tendsto_subseq hq
  have hne : a≠0 := fun h => h0 (h ▸ ha)
  have hphys := (hsp.subseq hR (hu.comp hv)) a hne (q ∘ v) hlim
  have hlimbound : ‖f a‖ ≤ C := hC a ha
  obtain ⟨n,hn⟩ := (hphys.norm.eventually_lt_const
    (show ‖f a‖ < max C 0+1 by linarith [le_max_left C 0])).exists
  exact (not_lt_of_ge (hbig (v n)).le) hn

/-- Smearing each point mass uniformly over its half-open cell and
returning that cell to its lattice corner recovers the original measure
exactly, at each positive grid scale. -/
theorem map_stepDensity (g : Site → ℝ) {r : ℕ} (hr : 0<r) :
    (volume.withDensity (fun v => ENNReal.ofReal (normalization g r*g (gridIndex r v)))).map
      (fun v => scaledSite r (gridIndex r v)) = twoPointMeasure g r := by
  ext s hs
  have hm : Measurable (fun v => scaledSite r (gridIndex r v)) :=
    (measurable_of_countable (f := scaledSite r)).comp (measurable_gridIndex r)
  rw [Measure.map_apply hm hs, withDensity_apply _ (hm hs),
    ←lintegral_indicator (hm hs)]
  let A := (scaledSite r ⁻¹' s).indicator (fun k => ENNReal.ofReal (normalization g r*g k))
  change (∫⁻ v, A (gridIndex r v)) = _
  rw [(gridIndex_volume r hr).lintegral_comp (measurable_of_countable (f := A)),
    lintegral_smul_measure, smul_eq_mul, lintegral_count, ← ENNReal.tsum_mul_left,
    twoPointMeasure, Measure.sum_apply _ hs]
  apply tsum_congr
  intro k
  rw [Measure.smul_apply, Measure.dirac_apply' _ hs,smul_eq_mul]
  by_cases h : scaledSite r k ∈ s
  · have hm : k ∈ scaledSite r ⁻¹' s := h
    simp only [A,indicator_of_mem hm,indicator_of_mem h,Pi.one_apply,mul_one]
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    unfold normalization
    field_simp [show (r:ℝ)≠0 by positivity]
  · have hm : k ∉ scaledSite r ⁻¹' s := h
    simp [A,hm,h]

/-- Exact Bochner test formula. It preserves the complete grid weights
before taking the continuum limit. -/
theorem twoPointMeasure_test_step {g : Site → ℝ} (hg : ∀ k, 0 ≤ g k) {r : ℕ}
    (hr : 0<r) (hχ : 0<susceptibility g r) (φ : Space → ℝ) (hm : Measurable φ) :
    (∫ v, φ v ∂twoPointMeasure g r) =
    ∫ v, normalization g r*g (gridIndex r v)*φ (scaledSite r (gridIndex r v)) := by
  have hA : Measurable (fun v => ENNReal.ofReal (normalization g r*g (gridIndex r v))) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul
      ((measurable_of_countable (f := g)).comp (measurable_gridIndex r)))
  have hN : 0≤normalization g r := div_nonneg (by positivity) hχ.le
  have hm' : Measurable (fun v => scaledSite r (gridIndex r v)) :=
    (measurable_of_countable (f := scaledSite r)).comp (measurable_gridIndex r)
  rw [←map_stepDensity g hr,integral_map hm'.aemeasurable
    hm.aestronglyMeasurable,integral_withDensity_eq_integral_toReal_smul hA
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (mul_nonneg hN (hg _)), smul_eq_mul]

private theorem grid_displacement_le {r : ℕ} (hr : 0<r) (v : Space) :
    ‖v-scaledSite r (gridIndex r v)‖ ≤ 2 := by
  have hp : 0 < (r:ℝ) := by exact_mod_cast hr
  have h₁ : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  let k := scaledSite r (gridIndex r v)
  have h (i : Fin 3) : 0 ≤ v i-k i ∧ v i-k i ≤ 1 := by
    change 0 ≤ v i-(⌊(r:ℝ)*v i⌋:ℝ)/(r:ℝ) ∧ v i-(⌊(r:ℝ)*v i⌋:ℝ)/(r:ℝ) ≤ 1
    have hlo := Int.floor_le ((r:ℝ)*v i)
    have hhi := Int.lt_floor_add_one ((r:ℝ)*v i)
    constructor
    · rw [sub_nonneg, div_le_iff₀ hp]
      linarith [mul_comm (v i) (r:ℝ)]
    · apply sub_le_comm.mp
      rw [le_div_iff₀ hp,sub_mul]
      linarith [mul_comm (v i) (r:ℝ)]
  have hh (i : Fin 3) : ((v-k) i)^2 ≤ 1 := by
    change (v i-k i)^2 ≤ 1
    nlinarith [sq_nonneg (v i-k i), (h i).2, mul_nonneg (h i).1 (sub_nonneg.mpr (h i).2)]
  have hall : ‖v-k‖^2 ≤ 3 := by
    rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
    linarith [hh 0,hh 1,hh 2]
  nlinarith [norm_nonneg (v-k)]

/-- On a compact annulus, a locally uniform lattice profile gives the
actual vague test integral of the original point masses. -/
theorem offOrigin_test_tendsto {g : Site → ℝ} (hg : ∀ k, 0≤g k)
    {R : ℕ → ℕ} (hR : Tendsto R atTop atTop) (hχ : ∀ n, 0<susceptibility g (R n))
    {f : Space → ℝ} (hf : ContinuousOn f {0}ᶜ) (hsp : OffOriginLimit g R f)
    (φ : C_c(Space,ℝ)) (h0 : 0 ∉ tsupport φ) :
    Tendsto (fun n => ∫ v, φ v ∂twoPointMeasure g (R n)) atTop (𝓝 (∫ v, f v*φ v)) := by
  have hK : IsCompact (tsupport φ) := φ.hasCompactSupport
  obtain ⟨B,hB,hN⟩ := hsp.eventually_bounded hR hf hK h0
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn φ.continuous.continuousOn
  obtain ⟨D,hD⟩ := hK.exists_bound_of_continuousOn (f := id) continuous_id.continuousOn
  let K := Metric.closedBall (0:Space) (D+2)
  have hCK : IsCompact K := isCompact_closedBall _ _
  let bnd := K.indicator (fun _ => B * max C 0)
  let L (n : ℕ) (v : Space) := normalization g (R n)*g (gridIndex (R n) v)*
      φ (scaledSite (R n) (gridIndex (R n) v))
  have hL (n : ℕ) : Measurable (L n) :=
    (measurable_of_countable (f := fun k => normalization g (R n)*g k*φ (scaledSite (R n) k))).comp
      (measurable_gridIndex _)
  apply Tendsto.congr' (f₁ := fun n => ∫ v, L n v)
  · filter_upwards [hR.eventually_ge_atTop 1] with n hn
    exact (twoPointMeasure_test_step hg (by omega) (hχ n) _ φ.continuous.measurable).symm
  apply tendsto_integral_filter_of_dominated_convergence bnd
    (Eventually.of_forall fun n => (hL n).aestronglyMeasurable)
  · filter_upwards [hR.eventually_ge_atTop 1,hN] with n hn hB'
    apply ae_of_all
    intro v
    let w := scaledSite (R n) (gridIndex (R n) v)
    by_cases hw : w ∈ tsupport φ
    · have hv : v ∈ K := by
        change dist v 0 ≤ D+2
        rw [dist_zero_right]
        have hd : ‖w‖ ≤ D := hD w hw
        have hw' : ‖v-w‖ ≤ 2 := grid_displacement_le (by omega : 0<R n) v
        calc
          ‖v‖ = ‖(v-w)+w‖ := by rw [sub_add_cancel]
          _ ≤ ‖v-w‖+‖w‖ := norm_add_le _ _
          _ ≤ D+2 := by linarith
      change ‖normalization g (R n)*g (gridIndex (R n) v)*φ w‖ ≤ bnd v
      rw [norm_mul,show bnd v = B*max C 0 from indicator_of_mem hv _]
      exact mul_le_mul (hB' _ hw) ((hC w hw).trans (le_max_left C 0)) (norm_nonneg _) hB
    · have hh := image_eq_zero_of_notMem_tsupport hw
      change ‖_*φ w‖ ≤ K.indicator (fun _ => B*max C 0) v
      rw [hh,mul_zero,norm_zero]
      exact indicator_nonneg (fun _ _ => mul_nonneg hB (le_max_right _ _)) _
  · exact (integrable_indicator_iff hCK.measurableSet).2 (integrableOn_const hCK.measure_lt_top.ne)
  · have hne : ∀ᵐ v : Space ∂volume, v≠0 := by simp [ae_iff]
    filter_upwards [hne] with v hv
    have hq := gridIndex_scaled_tendsto (v := fun _ => v) hR tendsto_const_nhds
    exact (hsp v hv _ hq).mul (φ.continuous.continuousAt.tendsto.comp hq)

end IsingScaling.Packet
end
end

/-! Source 51 · MathlibProbe.IsingTangentContact. -/
section
/-! Contact and absolutely continuous parts for the same physical
realizing scale sequence. -/
noncomputable section
open MeasureTheory Set Filter
open scoped CompactlySupported Topology ENNReal
namespace IsingScaling.Packet

/-- Joint convergence against all moving lattice sites already implies
continuity of the limiting density off zero. This diagonal choice of
actual sites requires no spatial derivative bound on the limit. -/
theorem OffOriginLimit.continuousOn {g : Site → ℝ} {R : ℕ → ℕ} {f : Space → ℝ}
    (hsp : OffOriginLimit g R f) (hR : Tendsto R atTop atTop) : ContinuousOn f {0}ᶜ := by
  rw [continuousOn_iff_continuous_restrict,continuous_iff_continuousAt]
  intro a
  apply tendsto_of_seq_tendsto
  intro v hv
  let δ (m : ℕ) := 1/((m:ℝ)+1)
  have hδ (m) : 0<δ m := by unfold δ; positivity
  let q (m j : ℕ) := gridIndex (R j) (v m).val
  have hgrid (m) : Tendsto (fun j => scaledSite (R j) (q m j)) atTop (𝓝 (v m).val) :=
    gridIndex_scaled_tendsto hR tendsto_const_nhds
  have H (m : ℕ) : ∃ N : ℕ, ∀ j ≥ N,
      dist (scaledSite (R j) (q m j)) (v m).val < δ m ∧
      dist (normalization g (R j)*g (q m j)) (f (v m).val) < δ m := by
    have l := Metric.tendsto_nhds.1 (hgrid m) _ (hδ m)
    have r := Metric.tendsto_nhds.1 (hsp (v m).val (v m).2 (q m) (hgrid m)) _ (hδ m)
    exact eventually_atTop.1 (l.and r)
  choose N hN using H
  let u (m : ℕ) := m + ∑ i ∈ Finset.range (m+1), N i
  have hu : StrictMono u := strictMono_nat_of_lt_succ (fun m => by
    change m+_ < (m+1)+∑ i ∈ Finset.range ((m+1)+1), N i
    rw [Finset.sum_range_succ (n:=m+1)]
    omega)
  have hle (m : ℕ) : N m ≤ u m := by
    unfold u
    rw [Finset.sum_range_succ]
    omega
  have hδlim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hga := (continuous_subtype_val.continuousAt.tendsto.comp hv).congr_dist
    (f₂ := fun m => scaledSite (R (u m)) (q m (u m)))
    (squeeze_zero (fun _ => dist_nonneg) (fun m => by
      simpa only [Function.comp_apply,dist_comm (v m).val] using (hN m (u m) (hle m)).1.le) hδlim)
  apply ((hsp.subseq hR hu) a.val a.2 (fun m => q m (u m)) hga).congr_dist
  exact squeeze_zero (fun _ => dist_nonneg) (fun m => (hN m (u m) (hle m)).2.le) hδlim

private def contactCut (n : ℕ) (v : Space) := max 0 (min 1 ((n:ℝ)*‖v‖-1))

private theorem contactCut_range (n : ℕ) (v : Space) : contactCut n v ∈ Icc 0 1 :=
  ⟨le_max_left ..,max_le zero_le_one (min_le_left ..)⟩

private def annularTest (φ : C_c(Space,ℝ)) (n : ℕ) : C_c(Space,ℝ) :=
  ⟨⟨fun v => (φ v)*contactCut n v,by unfold contactCut; fun_prop⟩,φ.hasCompactSupport.mul_right⟩

private theorem annularTest_zero (φ : C_c(Space,ℝ)) (n : ℕ) : 0 ∉ tsupport (annularTest φ n) := by
  rw [notMem_tsupport_iff_eventuallyEq]
  have h : Tendsto (fun v : Space => (n:ℝ)*‖v‖) (𝓝 0) (𝓝 0) := by
    simpa using ((continuous_norm (E := Space)).continuousAt (x:=0)).tendsto.const_mul (n:ℝ)
  filter_upwards [h.eventually_lt_const zero_lt_one] with v hv
  change φ v * max 0 (min 1 ((n:ℝ)*‖v‖-1)) = 0
  rw [max_eq_left ((min_le_right ..).trans (sub_nonpos.mpr hv.le)),mul_zero]

private theorem annularTest_measure (μ : Measure Space) [IsFiniteMeasureOnCompacts μ]
    (φ : C_c(Space,ℝ)) :
    Tendsto (fun n => ∫ v, annularTest φ n v ∂μ) atTop (𝓝 (∫ v in ({0}ᶜ : Set Space), φ v ∂μ)) := by
  rw [←integral_indicator (measurableSet_singleton (0:Space)).compl]
  apply tendsto_integral_of_dominated_convergence (fun v => ‖φ v‖)
    (fun n => (annularTest φ n).continuous.aestronglyMeasurable) φ.integrable.norm
  · intro n
    apply ae_of_all
    intro v
    change ‖φ v * contactCut n v‖ ≤ ‖φ v‖
    rw [norm_mul,show ‖contactCut n v‖=contactCut n v from abs_of_nonneg (contactCut_range n v).1]
    exact mul_le_of_le_one_right (norm_nonneg _) (contactCut_range n v).2
  · apply ae_of_all
    intro v
    by_cases hv : v=0
    · subst v
      have hv0 (n : ℕ) : annularTest φ n (0:Space) = 0 := by
        change φ 0 * max 0 (min 1 ((n:ℝ)*‖(0:Space)‖-1)) = 0
        simp
      change Tendsto (fun n : ℕ => annularTest φ n (0:Space)) atTop
        (𝓝 (({0}ᶜ : Set Space).indicator (fun x => φ x) 0))
      simp only [hv0,indicator_of_notMem (show (0:Space) ∉ ({0}ᶜ : Set Space) by simp)]
      exact tendsto_const_nhds
    · have hv' : v ∈ ({0}ᶜ : Set Space) := hv
      rw [indicator_of_mem hv']
      apply Tendsto.congr' (f₁ := fun _ => φ v) _ tendsto_const_nhds
      have h := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const (norm_pos_iff.mpr hv)
      filter_upwards [h.eventually_ge_atTop 2] with n hn
      change φ v = φ v * max 0 (min 1 ((n:ℝ)*‖v‖-1))
      rw [min_eq_left (by linarith),max_eq_right zero_le_one,mul_one]

/-- Decompose the actual vague covariance on the given common sequence.
The value assigned to f at the origin is immaterial. -/
theorem tangent_eq_contact_add_density {g : Site → ℝ} (hg : ∀ k, 0≤g k)
    {R : ℕ → ℕ} (hR : Tendsto R atTop atTop) (hχ : ∀ n, 0<susceptibility g (R n))
    {f : Space → ℝ} (hsp : OffOriginLimit g R f)
    {μ : Measure Space} [μ.Regular] (hlim : ∀ φ : C_c(Space,ℝ),
      Tendsto (fun n => ∫ v, φ v ∂twoPointMeasure g (R n)) atTop (𝓝 (∫ v, φ v ∂μ))) :
    μ = μ {0} • Measure.dirac 0 + volume.withDensity (fun v => ENNReal.ofReal (f v)) := by
  let ν := volume.withDensity (fun v => ENNReal.ofReal (f v))
  have hf := hsp.continuousOn hR
  have hL := offOrigin_locallyIntegrable hg hR hχ hf hsp
  let : IsFiniteMeasureOnCompacts ν := ⟨fun K hK => by
    change volume.withDensity (fun v => ENNReal.ofReal (f v)) K < ∞
    rw [withDensity_apply _ hK.measurableSet]
    exact (lintegral_mono fun v => Real.ofReal_le_enorm (f v)).trans_lt
      (hL.integrableOn_isCompact hK).hasFiniteIntegral⟩
  have hnn (v : Space) (hv : v ≠ 0) : 0≤f v := by
    have hq := hsp v hv _ (gridIndex_scaled_tendsto (v := fun _ => v) hR tendsto_const_nhds)
    apply ge_of_tendsto' hq
    intro n
    exact mul_nonneg (div_nonneg (by positivity) (hχ n).le) (hg _)
  have hInt (φ : C_c(Space,ℝ)) (h0 : 0 ∉ tsupport φ) : (∫ v, φ v ∂μ) = ∫ v, φ v ∂ν := by
    change _ = ∫ v, φ v ∂volume.withDensity (fun v => ENNReal.ofReal (f v))
    have hm : AEMeasurable (fun v => ENNReal.ofReal (f v)) volume :=
      ENNReal.measurable_ofReal.comp_aemeasurable hL.aestronglyMeasurable.aemeasurable
    rw [integral_withDensity_eq_integral_toReal_smul₀ hm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    apply (tendsto_nhds_unique (hlim φ) (offOrigin_test_tendsto hg hR hχ hf hsp φ h0)).trans
    apply integral_congr_ae
    have hn : ∀ᵐ v : Space ∂volume, v ≠ 0 := by simp [ae_iff]
    filter_upwards [hn] with v hv
    simp [ENNReal.toReal_ofReal (hnn v hv)]
  have hrest : μ.restrict ({0}ᶜ : Set Space) = ν.restrict {0}ᶜ := by
    apply Measure.ext_of_integral_eq_on_compactlySupported
    intro φ
    apply tendsto_nhds_unique (annularTest_measure μ φ)
    exact (annularTest_measure ν φ).congr'
      (Eventually.of_forall fun n => (hInt _ (annularTest_zero φ n)).symm)
  have hn : ν {0} = 0 := withDensity_absolutelyContinuous _ _ (measure_singleton _)
  have hsv : ν.restrict ({0}ᶜ : Set Space) = ν := by
    simpa only [Measure.restrict_singleton,hn,zero_smul,zero_add] using
      ν.restrict_add_restrict_compl (measurableSet_singleton (0:Space))
  calc
    μ = μ.restrict {0} + μ.restrict {0}ᶜ :=
      (μ.restrict_add_restrict_compl (measurableSet_singleton (0:Space))).symm
    _ = _ := by rw [Measure.restrict_singleton,hrest,hsv]


end IsingScaling.Packet
end
end

/-! Source 52 · MathlibProbe.PuncturedFourierRotation. -/
section
/-! Orthogonal invariance with the zero value of the frequency test removed.
No local integrability of the spectral density at the frequency origin is used. -/
noncomputable section
open MeasureTheory Filter Set
open scoped FourierTransform SchwartzMap Topology ContDiff ENNReal Real
namespace IsingRotation

def HasPuncturedFourierDensity (μ : Measure Space3) (C : Space3 → ℝ) : Prop :=
  ∀ ψ : 𝓢(Space3,ℂ), ψ 0 = 0 → (∫ x, (𝓕 ψ) x ∂μ) = ∫ p, (C p:ℂ) * ψ p

private theorem integrable_off_test (C g : Space3 → ℝ) (hC : ContinuousOn C {0}ᶜ)
    (hg : Continuous g) (hk : HasCompactSupport g) (hs : tsupport g ⊆ {0}ᶜ) :
    Integrable (fun p => g p * C p) := by
  apply (ContinuousOn.integrableOn_compact hk
    (hg.continuousOn.mul (hC.mono hs))).integrable_of_forall_notMem_eq_zero
  intro x hx
  have h0 : g x = 0 := by
    by_contra hn
    exact hx (subset_tsupport g hn)
  simp [h0]

theorem puncturedDensity_invariant_of_map_eq {μ : Measure Space3} {C : Space3 → ℝ}
    (hF : HasPuncturedFourierDensity μ C) (hC : ContinuousOn C {0}ᶜ)
    (O : Space3 ≃ₗᵢ[ℝ] Space3) (hO : μ.map O = μ) (p : Space3) : C (O p) = C p := by
  have hvol (φ : 𝓢(Space3,ℂ)) (h0 : φ 0 = 0) :
      (∫ p, (C (O.symm p):ℂ) * φ p) = ∫ p, (C p:ℂ) * φ p := by
    let ψ := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ O.toContinuousLinearEquiv φ
    have hψ0 : ψ 0 = 0 := by change φ (O 0) = 0; rw [O.map_zero,h0]
    have hcomp (x : Space3) : (𝓕 ψ) x = (𝓕 φ) (O x) :=
      Real.fourier_comp_linearIsometry O (φ : Space3 → ℂ) x
    calc
      _ = ∫ p, (C (O.symm (O p)):ℂ) * φ (O p) :=
        (O.measurePreserving.integral_comp O.toHomeomorph.measurableEmbedding
          (fun v : Space3 => (C (O.symm v):ℂ)*φ v)).symm
      _ = ∫ p, (C p:ℂ)*ψ p := by simp [ψ]
      _ = ∫ x, (𝓕 ψ) x ∂μ := (hF ψ hψ0).symm
      _ = ∫ x, (𝓕 φ) x ∂μ.map O := by
        simp only [hcomp]
        exact (integral_map O.continuous.measurable.aemeasurable
          (𝓕 φ).continuous.aestronglyMeasurable).symm
      _ = _ := by rw [hO,hF φ h0]
  let U : Set Space3 := {0}ᶜ
  have hU : IsOpen U := isOpen_compl_singleton
  have hcomp : ContinuousOn (C ∘ O.symm) U :=
    hC.comp O.symm.continuous.continuousOn (fun x hx he => hx
      (O.symm.injective (he.trans O.symm.map_zero.symm)))
  have hd := hcomp.sub hC
  have he := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume)
    (hd.locallyIntegrableOn hU.measurableSet)
  have hae := he (by
    intro g hg hk hs
    have hg0 : g 0 = 0 := by
      by_contra hn
      exact (hs (subset_tsupport g hn)) rfl
    have hkc : HasCompactSupport (Complex.ofRealCLM ∘ g) := hk.comp_left rfl
    have hgc : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := Complex.ofRealCLM.contDiff.comp hg
    let φ := hkc.toSchwartzMap hgc
    have h0 : φ 0 = 0 := by change ((g 0:ℝ):ℂ) = 0; simp [hg0]
    have hv := hvol φ h0
    change (∫ p, (C (O.symm p):ℂ)*(g p:ℂ)) = ∫ p, (C p:ℂ)*(g p:ℂ) at hv
    have hreal : (∫ p, g p*(C ∘ O.symm) p) = ∫ p, g p*C p := by
      apply Complex.ofReal_injective
      simpa only [Function.comp_apply, mul_comm (g _), ← Complex.ofReal_mul,
        integral_complex_ofReal] using hv
    change (∫ p, g p * ((C ∘ O.symm) p - C p)) = 0
    simp_rw [mul_sub]
    rw [integral_sub (integrable_off_test _ g hcomp hg.continuous hk hs)
      (integrable_off_test _ g hC hg.continuous hk hs),hreal,sub_self])
  have hAE : (C ∘ O.symm) =ᵐ[volume.restrict U] C := (ae_restrict_iff' hU.measurableSet).mpr
    (hae.mono fun x h hx => sub_eq_zero.mp (h hx))
  by_cases hp : p = 0
  · simp [hp]
  · have hn : O p ∈ U := fun h => hp (O.injective (h.trans O.map_zero.symm))
    simpa using ((Measure.eqOn_open_of_ae_eq hAE hU hcomp hC) hn).symm

private theorem exists_radial_reference :
    ∃ b : 𝓢(Space3,ℂ), b 0 = 1 ∧ ∀ (O : Space3 ≃ₗᵢ[ℝ] Space3) x, b (O x) = b x := by
  let b : ContDiffBump (0:ℝ) := ⟨1,2,by norm_num,by norm_num⟩
  let f (x : Space3) : ℂ := (b (‖x‖^2):ℝ)
  have hf : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp
    (b.contDiff.comp (contDiff_norm_sq ℝ))
  have hk : HasCompactSupport f := by
    apply HasCompactSupport.intro' (isCompact_closedBall (0:Space3) 2) Metric.isClosed_closedBall
    intro x hx
    have hh : 2 < ‖x‖ := by simpa [Metric.mem_closedBall,dist_zero_right] using hx
    have hn : ‖x‖^2 ∉ Function.support b := by
      rw [b.support_eq, Metric.mem_ball,dist_zero_right, Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      change ¬ ‖x‖^2 < 2
      nlinarith [sq_nonneg (‖x‖-2)]
    change ((b (‖x‖^2):ℝ):ℂ) = 0
    simp [Function.notMem_support.mp hn]
  refine ⟨hk.toSchwartzMap hf, ?_, ?_⟩
  · change ((b (‖(0:Space3)‖^2):ℝ):ℂ) = 1
    simp [b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)]
  · intro O x
    change ((b (‖O x‖^2):ℝ):ℂ) = _
    rw [O.norm_map]
    rfl

/-- The radial reference subtracts the common test value at zero before
the Fourier equation is applied. Physical Schwartz integrability is used
only to cancel the ordinary spatial integrals of that reference. -/
theorem schwartz_integral_rotation_of_puncturedDensity {μ : Measure Space3} {C : Space3 → ℝ}
    (hF : HasPuncturedFourierDensity μ C)
    (hI : ∀ s : 𝓢(Space3,ℂ), Integrable (s : Space3 → ℂ) μ)
    (O : Space3 ≃ₗᵢ[ℝ] Space3) (hinv : ∀ p : Space3, C (O p) = C p)
    (φ : 𝓢(Space3,ℂ)) : (∫ x, φ (O x) ∂μ) = ∫ x, φ x ∂μ := by
  obtain ⟨b,hb,hbr⟩ := exists_radial_reference
  let f := 𝓕⁻ φ
  let fO := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ O.toContinuousLinearEquiv f
  let β := (f 0) • b
  let s := f - β
  let u := fO - β
  have hs : s 0 = 0 := by change f 0 - (f 0)*b 0=0; rw [hb,mul_one,sub_self]
  have hu' (p : Space3) : u p = s (O p) := by
    change f (O p) - (f 0)*b p = f (O p) - (f 0)*b (O p)
    rw [hbr]
  have hu : u 0 = 0 := by rw [hu', O.map_zero, hs]
  have he : (∫ x, (𝓕 u) x ∂μ) = ∫ x, (𝓕 s) x ∂μ := by
    rw [hF u hu,hF s hs]
    calc _ = ∫ p, (C (O p):ℂ) * s (O p) := by simp only [hinv,hu']
         _ = _ := O.measurePreserving.integral_comp O.toHomeomorph.measurableEmbedding
           (fun p : Space3 => (C p:ℂ)*s p)
  have hsub (a : 𝓢(Space3,ℂ)) :
      (∫ x, (𝓕 (a-β)) x ∂μ) = (∫ x, (𝓕 a) x ∂μ) - ∫ x, (𝓕 β) x ∂μ := by
    have hh : 𝓕 (a-β) = 𝓕 a - 𝓕 β := (FourierTransform.fourierCLM ℂ 𝓢(Space3,ℂ)).map_sub a β
    rw [hh]
    exact integral_sub (hI (𝓕 a)) (hI (𝓕 β))
  change (∫ x, (𝓕 (fO-β)) x ∂μ) = ∫ x, (𝓕 (f-β)) x ∂μ at he
  rw [hsub,hsub] at he
  have hφ : 𝓕 f = φ := by simp [f]
  have ho (x : Space3) : (𝓕 fO) x = φ (O x) := by
    rw [← hφ]
    exact Real.fourier_comp_linearIsometry O (f : Space3 → ℂ) x
  simpa only [ho,hφ] using sub_left_inj.mp he

end IsingRotation
namespace IsingScaling
open IsingRotation


/-- The signed permutations of the original cubic lattice acting on a measure. -/
def CubicMeasureInvariant (μ : Measure Space) : Prop :=
  ∀ (p : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool), μ.map (cubicMotion p s) = μ

private theorem punctured_quarter_of_cubic {μ : Measure Space}
    [IsLocallyFiniteMeasure μ] (hcu : CubicMeasureInvariant μ) {C : Space → ℝ}
    (hF : HasPuncturedFourierDensity μ C) (hc : ContinuousOn C {0}ᶜ)
    (x y z : ℝ) : C (xyz (-y) x z) = C (xyz x y z) := by
  have hh := puncturedDensity_invariant_of_map_eq hF hc
    (cubicMotion (Equiv.swap 0 1) (fun i => decide (i=0))) (hcu _ _) (xyz x y z)
  have he : cubicMotion (Equiv.swap 0 1) (fun i => decide (i=0)) (xyz x y z) =
      xyz (-y) x z := by ext i; fin_cases i <;> rfl
  rwa [he] at hh

theorem punctured_frequency_base_of_cubic {μ : Measure Space}
    [IsLocallyFiniteMeasure μ] (hcu : CubicMeasureInvariant μ) {C : Space → ℝ}
    (hF : HasPuncturedFourierDensity μ C) (hc : ContinuousOn C {0}ᶜ)
    (i : ℤ) : ∃ d : Bool, ∀ v u z, C (planeFrequency ((i:ℝ)*(π/4)) v u z) =
      C (planeFrequency (Packet.frameAngle d) v u z) := by
  have hper (v u z : ℝ) : Function.Periodic (fun a => C (planeFrequency a v u z)) (π/2) := by
    intro a
    change C (planeFrequency (a+π/2) v u z) = C (planeFrequency a v u z)
    unfold planeFrequency
    rw [← punctured_quarter_of_cubic hcu hF hc (v*Real.cos a-u*Real.sin a)
      (v*Real.sin a+u*Real.cos a) z]
    simp [Real.cos_add, Real.sin_add]
    congr 1
    ring
  let j : ℤ := (i+1)/2
  have hcases : i=2*j ∨ i=2*j-1 := by dsimp [j]; omega
  rcases hcases with he | he
  · refine ⟨false, fun v u z => ?_⟩
    have ha : (i:ℝ)*(π/4) = Packet.frameAngle false + (j:ℝ)*(π/2) := by
      rw [he]; simp [Packet.frameAngle]; ring
    rw [ha]; exact (hper v u z).int_mul j _
  · refine ⟨true, fun v u z => ?_⟩
    have ha : (i:ℝ)*(π/4) = Packet.frameAngle true + (j:ℝ)*(π/2) := by
      rw [he]; simp [Packet.frameAngle]; ring
    rw [ha]; exact (hper v u z).int_mul j _

theorem punctured_tangent_frequency_base {β : ℝ} {μ : Measure Space}
    [IsLocallyFiniteMeasure μ] (ht : IsTwoPointTangent β μ) {C : Space → ℝ}
    (hF : HasPuncturedFourierDensity μ C) (hc : ContinuousOn C {0}ᶜ)
    (i : ℤ) : ∃ d : Bool, ∀ v u z, C (planeFrequency ((i:ℝ)*(π/4)) v u z) =
      C (planeFrequency (Packet.frameAngle d) v u z) :=
  punctured_frequency_base_of_cubic (fun p s => ht.cubic_invariant p s) hF hc i

theorem rotation_of_cubic_punctured_directionalProfiles {μ : Measure Space}
    [IsLocallyFiniteMeasure μ] (hcu : CubicMeasureInvariant μ) {C : Space → ℝ}
    (hF : HasPuncturedFourierDensity μ C) (hc : ContinuousOn C {0}ᶜ)
    (hB : BoundedAwayFromOrigin C) (hI : ∀ s : 𝓢(Space3,ℂ), Integrable (s : Space → ℂ) μ)
    (hp : HasDirectionalProfiles C) (O : Space ≃ₗᵢ[ℝ] Space) : μ.map O = μ := by
  let p : Equiv.Perm (Fin 3) := (Equiv.swap 0 1).trans (Equiv.swap 1 2)
  have hcyc (x y z : ℝ) : C (xyz x y z) = C (xyz z x y) := by
    have hh := puncturedDensity_invariant_of_map_eq hF hc (cubicMotion p (fun _ => false))
      (hcu _ _) (xyz x y z)
    have he : cubicMotion p (fun _ => false) (xyz x y z) = xyz z x y := by
      ext i; fin_cases i <;> rfl
    rwa [he,eq_comm] at hh
  apply map_eq_of_rotated_schwartz O
  exact schwartz_integral_rotation_of_puncturedDensity hF hI O
    (orthogonal_of_angularStrips _ C hc hB.on_spectator hcyc (punctured_quarter_of_cubic hcu hF hc)
      (angularCharts_of_directionalProfiles C hc hB.on_spectator hp) O)

theorem tangent_rotation_of_punctured_directionalProfiles {β : ℝ} {μ : Measure Space}
    [IsLocallyFiniteMeasure μ] (ht : IsTwoPointTangent β μ) {C : Space → ℝ}
    (hF : HasPuncturedFourierDensity μ C) (hc : ContinuousOn C {0}ᶜ)
    (hB : BoundedAwayFromOrigin C) (hI : ∀ s : 𝓢(Space3,ℂ), Integrable (s : Space → ℂ) μ)
    (hp : HasDirectionalProfiles C) (O : Space ≃ₗᵢ[ℝ] Space) : μ.map O = μ :=
  rotation_of_cubic_punctured_directionalProfiles (fun p s => ht.cubic_invariant p s) hF hc hB hI hp O

/-- Both rotational conclusions under a punctured Fourier identity and
the compact physical packets. The spectral density need not be locally
integrable at zero in this statement. -/
theorem rotation_of_cubic_punctured_physical_profiles {μ : Measure Space}
    [IsLocallyFiniteMeasure μ] (hcu : CubicMeasureInvariant μ) {C : Space → ℝ}
    (hF : HasPuncturedFourierDensity μ C) (hc : ContinuousOn C {0}ᶜ)
    (hB : BoundedAwayFromOrigin C) (hI : ∀ s : 𝓢(Space3,ℂ), Integrable (s : Space → ℂ) μ)
    (hp : HasPhysicalPacketProfiles C) : ∀ O : Space ≃ₗᵢ[ℝ] Space,
      μ.map O = μ ∧ ∀ c : ℝ≥0∞, c ≠ ⊤ → ∀ f : Space → ℝ≥0∞,
        Measurable f → ContinuousOn f {0}ᶜ → μ = c • Measure.dirac 0 + volume.withDensity f →
        ∀ x : Space, x ≠ 0 → f (O x) = f x := by
  intro O
  have hd := directionalProfiles_of_packet_profiles_and_base
    (punctured_frequency_base_of_cubic hcu hF hc) hc hB hp
  have h := rotation_of_cubic_punctured_directionalProfiles hcu hF hc hB hI hd O
  exact ⟨h, fun c hc' f hf hfc hm => spatialDensity_invariant_of_map_eq μ c hc' f hf hfc hm O h⟩

theorem tangent_rotation_of_punctured_physical_profiles {β : ℝ} {μ : Measure Space}
    [IsLocallyFiniteMeasure μ] (ht : IsTwoPointTangent β μ) {C : Space → ℝ}
    (hF : HasPuncturedFourierDensity μ C) (hc : ContinuousOn C {0}ᶜ)
    (hB : BoundedAwayFromOrigin C) (hI : ∀ s : 𝓢(Space3,ℂ), Integrable (s : Space → ℂ) μ)
    (hp : HasPhysicalPacketProfiles C) : ∀ O : Space ≃ₗᵢ[ℝ] Space,
      μ.map O = μ ∧ ∀ c : ℝ≥0∞, c ≠ ⊤ → ∀ f : Space → ℝ≥0∞,
        Measurable f → ContinuousOn f {0}ᶜ → μ = c • Measure.dirac 0 + volume.withDensity f →
        ∀ x : Space, x ≠ 0 → f (O x) = f x :=
  rotation_of_cubic_punctured_physical_profiles (fun p s => ht.cubic_invariant p s) hF hc hB hI hp

end IsingScaling
end
end

/-! Source 53 · MathlibProbe.PuncturedFourierShells. -/
section
/-! Fourier summation of three-dimensional annuli with bounded amplitude.
At the frequency origin a vanishing Schwartz test provides the missing
power of the radius. -/
noncomputable section
open MeasureTheory Filter Finset Set
open scoped Topology FourierTransform SchwartzMap NNReal
namespace IsingRotation.FourierShell

private lemma half_geom : Summable (fun j : ℕ => (1/2:ℝ)^j) :=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)

private lemma prefix_eight (k : ℕ) : ∑ j ∈ Finset.range k, (8:ℝ)^j ≤ 8^k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    linarith [show (0:ℝ) ≤ 8^k by positivity]

/-- Low frequency costs the volume of the annulus. Fourth differences
give one summable power of the reciprocal annular radius. -/
theorem dyadic_volume_bound (a : ℕ → ℝ) (ha : ∀ j, 0 ≤ a j) {A u : ℝ}
    (hA : 0 ≤ A) (hu : 0 < u) (low : ∀ j, a j ≤ A*8^j)
    (high : ∀ j, a j ≤ A*u^4*(1/2:ℝ)^j) :
    ∑' j, a j ≤ 10*A*u^3 := by
  obtain ⟨k,huk,hku⟩ : ∃ k : ℕ, u ≤ (2:ℝ)^k ∧ (k=0 ∨ (2:ℝ)^k ≤ 2*u) := by
    by_cases h : 1 ≤ u
    · obtain ⟨k, hk, hk'⟩ := exists_nat_pow_near h (show (1:ℝ) < 2 by norm_num)
      exact ⟨k+1,hk'.le,Or.inr (by rw [pow_succ]; linarith)⟩
    · exact ⟨0,by simpa using le_of_not_ge h, Or.inl rfl⟩
  have hs := Summable.of_nonneg_of_le ha high (half_geom.mul_left (A*u^4))
  have hp : ∑ j ∈ Finset.range k, a j ≤ 8*A*u^3 := by
    rcases hku with rfl|hk
    · simp [mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) hA) (pow_nonneg hu.le 3)]
    · calc
        _ ≤ ∑ j ∈ Finset.range k, A*8^j := Finset.sum_le_sum fun j _ => low j
        _ ≤ A*8^k := by rw [← Finset.mul_sum]; gcongr; exact prefix_eight k
        _ = A*((2:ℝ)^k)^3 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
        _ ≤ A*(2*u)^3 := by gcongr
        _ = _ := by ring
  have hh (j : ℕ) : a (j+k) ≤ (A*u^3)*(1/2:ℝ)^j := by
    have hsmall : u*(1/2:ℝ)^k ≤ 1 := by
      rw [one_div,inv_pow,← div_eq_mul_inv,div_le_one (by positivity)]; exact huk
    calc
      _ ≤ A*u^4*((1/2:ℝ)^j*(1/2:ℝ)^k) := by simpa only [pow_add] using high (j+k)
      _ = (A*u^3*(1/2:ℝ)^j)*(u*(1/2:ℝ)^k) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hsmall
  have ht : ∑' j, a (j+k) ≤ A*u^3*2 := by
    calc
      _ ≤ ∑' j : ℕ, (A*u^3)*(1/2:ℝ)^j :=
        ((summable_nat_add_iff k).mpr hs).tsum_le_tsum hh (half_geom.mul_left _)
      _ = _ := by rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
                    (by norm_num)]; norm_num
  rw [← hs.sum_add_tsum_nat_add k]
  linarith

/-- A first-order zero of the test absorbs one of the three singular
powers, so this multiplier can be integrated absolutely. -/
theorem inverse_cube_test_integrable (A : ℝ) (hA : 0 ≤ A) (φ : 𝓢(V,ℂ)) (hφ : φ 0 = 0) :
    Integrable (fun p : V => (A/‖p‖^3)*‖φ p‖) := by
  let D := SchwartzMap.seminorm ℝ 0 1 φ
  have hD : 0 ≤ D := apply_nonneg _ _
  have hlip : LipschitzWith (⟨D,hD⟩ : ℝ≥0) (φ : V → ℂ) := by
    apply lipschitzWith_of_nnnorm_fderiv_le (φ.smooth 1).differentiable_one
    intro x
    change ‖fderiv ℝ (φ : V → ℂ) x‖ ≤ D
    simpa only [norm_iteratedFDeriv_one] using φ.norm_iteratedFDeriv_le_seminorm ℝ 1 x
  have hsmall (p : V) : ‖φ p‖ ≤ D*‖p‖ := by
    have h := hlip.dist_le_mul p 0
    change dist (φ p) (φ 0) ≤ D*dist p 0 at h
    simpa only [hφ, dist_zero_right] using h
  let B := Metric.ball (0:V) 1
  let b (p : V) := (A/‖p‖^3)*‖φ p‖
  have hm : Measurable b := by dsimp [b]; fun_prop
  have hpos (p : V) : 0 ≤ b p := by dsimp [b]; positivity
  have hnear : IntegrableOn b B := by
    apply (inverse_square_ball (A*D) 1).integrable.mono' hm.aestronglyMeasurable.restrict
    filter_upwards [ae_restrict_of_ae (volume.ae_ne (0:V))] with p hp
    rw [Real.norm_of_nonneg (hpos p)]
    calc b p ≤ (A/‖p‖^3)*(D*‖p‖) := mul_le_mul_of_nonneg_left (hsmall p) (by positivity)
         _ = _ := by field_simp [norm_ne_zero_iff.mpr hp]
  have hfar : IntegrableOn b Bᶜ := by
    apply ((φ.integrable.norm.const_mul A).integrableOn (s:=Bᶜ)).mono' hm.aestronglyMeasurable.restrict
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet.compl] with p hp
    have hv : 1 ≤ ‖p‖ := by simpa [B,Metric.mem_ball,dist_zero_right] using hp
    rw [Real.norm_of_nonneg (hpos p)]
    exact mul_le_mul_of_nonneg_right (div_le_self hA (one_le_pow₀ hv)) (norm_nonneg _)
  simpa only [B, Set.union_compl_self, integrableOn_univ] using hnear.union hfar

/-- Fourier estimates for bounded-amplitude pieces at scale 2^j.
The high-frequency inequality may use a different normal on each
piece of a spatial partition. -/
structure VolumeShellBounds (f : ℕ → V → ℂ) (A : ℝ) : Prop where
  nonneg : 0 ≤ A
  integrable (j : ℕ) : Integrable (f j)
  low (j : ℕ) (p : V) : ‖𝓕 (f j) p‖ ≤ A*(8:ℝ)^j
  high (j : ℕ) {p : V} (hp : p ≠ 0) : ‖𝓕 (f j) p‖ ≤ (A/‖p‖^4)*(1/2:ℝ)^j

namespace VolumeShellBounds
variable {f : ℕ → V → ℂ} {A : ℝ} (h : VolumeShellBounds f A)
include h

theorem summable_norm {p : V} (hp : p ≠ 0) : Summable (fun j => ‖𝓕 (f j) p‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => h.high j hp) (half_geom.mul_left _)

theorem absolute_bound {p : V} (hp : p ≠ 0) : ∑' j, ‖𝓕 (f j) p‖ ≤ 10*A/‖p‖^3 := by
  simpa only [inv_pow, ← div_eq_mul_inv] using dyadic_volume_bound (fun j => ‖𝓕 (f j) p‖)
    (fun _ => norm_nonneg _) h.nonneg (inv_pos.mpr (norm_pos_iff.mpr hp)) (fun j => h.low j p)
    (fun j => by simpa only [inv_pow, ← div_eq_mul_inv] using h.high j hp)

theorem continuousOn {U : Set V} {r : ℝ} (hr : 0 < r) (hU : ∀ p ∈ U, r ≤ ‖p‖) :
    ContinuousOn (shellDensity f) U := by
  refine continuousOn_tsum ?_ (half_geom.mul_left (A/r^4)) ?_
  · intro j
    exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ (E:=V)).continuous₂ (h.integrable j)).continuousOn
  · intro j p hp
    exact (h.high j (norm_pos_iff.mp (hr.trans_le (hU _ hp)))).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left h.nonneg (by positivity)
        (pow_le_pow_left₀ hr.le (hU _ hp) 4)) (by positivity))

theorem continuousOff : ContinuousOn (shellDensity f) {0}ᶜ := by
  intro p hp
  have hn : 0 < ‖p‖ := norm_pos_iff.mpr hp
  have hop : IsOpen {x : V | ‖p‖/2 < ‖x‖} := isOpen_lt continuous_const continuous_norm
  have hmem : p ∈ {x : V | ‖p‖/2 < ‖x‖} := half_lt_self hn
  exact ((h.continuousOn (by positivity) (fun _ hx => le_of_lt hx)).continuousAt
    (hop.mem_nhds hmem)).continuousWithinAt

theorem tested {φ : 𝓢(V,ℂ)} (hφ : φ 0 = 0) :
    Tendsto (fun N => ∑ j ∈ Finset.range N, ∫ x, (f j x)*(𝓕 φ) x) atTop
        (𝓝 (∫ p, shellDensity f p * φ p)) := by
  have hcont (j : ℕ) : Continuous (𝓕 (f j)) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ (E:=V)).continuous₂ (h.integrable j)
  let S (N : ℕ) (p : V) := ∑ j ∈ Finset.range N, 𝓕 (f j) p * φ p
  have hS (N : ℕ) : Continuous (S N) :=
    continuous_finset_sum _ fun j _ => (hcont j).mul φ.continuous
  have hconv : Tendsto (fun N => ∫ p, S N p) atTop (𝓝 (∫ p, shellDensity f p * φ p)) := by
    apply tendsto_integral_of_dominated_convergence (fun p : V => (10*A/‖p‖^3)*‖φ p‖)
      (fun N => (hS N).aestronglyMeasurable)
      (inverse_cube_test_integrable _ (mul_nonneg (by norm_num) h.nonneg) φ hφ)
    · intro N
      filter_upwards [volume.ae_ne (0:V)] with p hp
      calc ‖S N p‖ ≤ ∑ j ∈ Finset.range N, ‖𝓕 (f j) p*φ p‖ := norm_sum_le _ _
           _ = (∑ j ∈ Finset.range N, ‖𝓕 (f j) p‖)*‖φ p‖ := by simp [Finset.sum_mul]
           _ ≤ _ := mul_le_mul_of_nonneg_right (((h.summable_norm hp).sum_le_tsum _
             (fun _ _ => norm_nonneg _)).trans (h.absolute_bound hp)) (norm_nonneg _)
    · filter_upwards [volume.ae_ne (0:V)] with p hp
      exact (((h.summable_norm hp).of_norm.hasSum).mul_right (φ p)).tendsto_sum_nat
  convert hconv using 1
  funext N
  rw [show (∫ p, S N p) = ∑ j ∈ Finset.range N, ∫ p, 𝓕 (f j) p*φ p from
    integral_finset_sum _ (fun j _ => φ.integrable.bdd_mul (hcont j).aestronglyMeasurable
      (.of_forall (fun p => VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _)))]
  apply Finset.sum_congr rfl
  intro j _
  symm
  simpa using (VectorFourier.integral_fourierIntegral_smul_eq_flip (L:=innerₗ V)
    Real.continuous_fourierChar continuous_inner (h.integrable j) φ.integrable)

end VolumeShellBounds
end IsingRotation.FourierShell
end
end

/-! Source 54 · MathlibProbe.IsingFiniteDomain. -/
section
/-! Free correlations on arbitrary induced finite subdomains. -/
noncomputable section
open Finset Filter MeasureTheory
open scoped BigOperators Topology
namespace IsingScaling

private lemma domain_sum_restrict_spin {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V]
    [DecidableEq W] (e : V ↪ W) :
    ∃ c : ℝ, 0 < c ∧ ∀ f : (V → Bool) → ℝ,
      (∑ σ : W → Bool, f (σ ∘ e)) = c * ∑ τ : V → Bool, f τ := by
  classical
  let D := {w : W // w ∉ Set.range e}
  let e' : V ⊕ D ≃ W :=
    (Equiv.sumCongr (Equiv.ofInjective e e.injective) (Equiv.refl D)).trans
      (Equiv.Set.sumCompl (Set.range e))
  let E : (W → Bool) ≃ ((V → Bool) × (D → Bool)) :=
    (e'.symm.arrowCongr (Equiv.refl Bool)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  let : Fintype D := Fintype.ofFinite _
  refine ⟨Fintype.card (D → Bool), by exact_mod_cast Fintype.card_pos, ?_⟩
  intro f
  have he (σ : W → Bool) : (E σ).1 = σ ∘ e := rfl
  calc
    _ = ∑ σ : W → Bool, (fun k : (V → Bool) × (D → Bool) => f k.1) (E σ) := rfl
    _ = ∑ k : (V → Bool) × (D → Bool), f k.1 :=
      Equiv.sum_comp E (fun k : (V → Bool) × (D → Bool) => f k.1)
    _ = _ := by simp [Fintype.sum_prod_type, nsmul_eq_mul, Finset.mul_sum]

private def domainBoxBonds (L : ℕ) : Finset (BoxSite L × BoxSite L) :=
  Finset.univ.filter fun e => latticeDistance e.1 e.2 = 1

private lemma domainCubeWeight_eq (β L) (σ : Spin L) :
    bondWeight (domainBoxBonds L) (fun _ => β/2) σ = gibbsWeight β L σ := by
  unfold bondWeight gibbsWeight interaction domainBoxBonds bondScore
  apply congrArg Real.exp
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  rw [← mul_div_assoc, ← div_mul_eq_mul_div]
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro y _
  split <;> simp_all

private lemma domainBoxCorrelation_graphPair (β L) (x y : BoxSite L) :
    boxCorrelation β L x y = graphPair (domainBoxBonds L) (fun _ => β/2) (x,y) := by
  unfold boxCorrelation graphPair
  simp only [domainCubeWeight_eq, bondScore, mul_assoc]

/-- The free correlation on any finite list of distinct lattice vertices,
using the induced nearest-neighbor bonds. -/
def volumePair {V : Type*} [Fintype V] [DecidableEq V] (β : ℝ) (loc : V → Site) (x y : V) : ℝ :=
  graphPair (Finset.univ.filter (fun e : V×V => latticeDistance (loc e.1) (loc e.2) = 1))
    (fun _ => β/2) (x,y)

theorem volumePair_cube (β : ℝ) (L : ℕ) (x y : BoxSite L) :
    volumePair β Subtype.val x y = boxCorrelation β L x y := (domainBoxCorrelation_graphPair ..).symm

/-- Finite-volume comparison for an arbitrary induced subdomain; isolated
spins outside the embedded subgraph are summed in both normalizations. -/
theorem volumePair_embed {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (u : V → Site) (v : W → Site) (e : V ↪ W) (he : ∀ w, v (e w)=u w)
    {β : ℝ} (hβ : 0≤β) (x y : V) :
    volumePair β u x y ≤ volumePair β v (e x) (e y) := by
  classical
  let A := Finset.univ.filter (fun a : V×V => latticeDistance (u a.1) (u a.2) = 1)
  let B := Finset.univ.filter (fun a : W×W => latticeDistance (v a.1) (v a.2) = 1)
  let K := A.map (e.prodMap e)
  have hKB : K⊆B := by
    intro q hq
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hq
    change (e a.1,e a.2) ∈ B
    simpa only [A,B,Finset.mem_filter,Finset.mem_univ,true_and,he] using ha
  have HW (σ : W → Bool) :
      bondWeight K (fun _ => β/2) σ = bondWeight A (fun _ => β/2) (σ ∘ e) := by
    unfold bondWeight
    rw [show K=A.map (e.prodMap e) from rfl, Finset.sum_map]; rfl
  have H : graphPair K (fun _ => β/2) (e x,e y) = graphPair A (fun _ => β/2) (x,y) := by
    obtain ⟨C,hC,hh⟩ := domain_sum_restrict_spin e
    unfold graphPair
    simp only [HW]
    have h1 := hh (fun τ => bondWeight A (fun _ => β/2) τ * bondScore (x,y) τ)
    have h2 := hh (bondWeight A (fun _ => β/2))
    change (∑ σ : W → Bool, bondWeight A _ (σ ∘ e) * bondScore (x,y) (σ ∘ e)) / _ = _
    rw [h2,h1]; field_simp
  change graphPair A _ _ ≤ graphPair B _ _
  rw [← H]
  exact graphPair_mono hKB _ (by intro; positivity) _

end IsingScaling
end
end

/-! Source 55 · MathlibProbe.IsingBondMirror. -/
section
/-! The coordinate bond mirror at x₀=1/2 on the actual free rectangular
nearest-neighbor lattice, with the full cross-interface bond weight retained. -/
noncomputable section
open Finset Filter MeasureTheory
open scoped Topology BigOperators
namespace IsingScaling.BondMirror

abbrev T (L : ℕ) := ↥(Finset.Icc (-(L:ℤ)) (L:ℤ))
abbrev P (L : ℕ) := Fin (L+1) × T L × T L
abbrev V (L : ℕ) := Bool × P L

def loc {L : ℕ} (v : V L) : Site :=
  ![if v.1 then (v.2.1.val:ℤ)+1 else -(v.2.1.val:ℤ),v.2.2.1.val,v.2.2.2.val]

lemma loc_inj {L} : Function.Injective (loc (L:=L)) := by
  rintro ⟨b,i,u,v⟩ ⟨b',j,u',v'⟩ H
  have h0 := congrFun H 0
  have h1 := congrFun H 1
  have h2 := congrFun H 2
  simp only [loc,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val] at h0 h1 h2
  have eu : u=u' := Subtype.ext h1
  have ev : v=v' := Subtype.ext h2
  subst u'; subst v'
  cases b <;> cases b' <;> simp only [Bool.false_eq_true,ite_false,ite_true] at h0
  all_goals first | (have hij : i=j := Fin.ext (by omega); subst j; rfl) | omega

lemma same_dist {L} (i j : P L) :
    latticeDistance (loc (false,i)) (loc (false,j)) =
      latticeDistance (loc (true,i)) (loc (true,j)) := by
  simp [latticeDistance,loc,Fin.sum_univ_three]; omega

lemma cross_dist {L} (b : Bool) (i j : P L) :
    latticeDistance (loc (b,i)) (loc (!b,j)) = 1 ↔ i=j ∧ i.1.val=0 := by
  constructor
  · intro H
    have h0 : i.1.val=0 ∧ j.1.val=0 ∧ i.2.1.val=j.2.1.val ∧ i.2.2.val=j.2.2.val := by
      cases b <;> simp [latticeDistance,loc,Fin.sum_univ_three] at H <;> omega
    exact ⟨Prod.ext (Fin.ext (by omega)) (Prod.ext (Subtype.ext h0.2.2.1) (Subtype.ext h0.2.2.2)),h0.1⟩
  · rintro ⟨rfl,h⟩
    cases b <;> simp [latticeDistance,loc,Fin.sum_univ_three,h]

private def spinProduct (a b : Bool) : Bool := a == b
private lemma spin_val (a b : Bool) : value (spinProduct a b) = value a * value b := by
  cases a <;> cases b <;> norm_num [value,spinProduct]
private lemma val_sq (a : Bool) : value a*value a=1 := by cases a <;> norm_num [value]

def spins {L} (η u : P L → Bool) (v : V L) : Bool :=
  if v.1 then u v.2 else spinProduct (u v.2) (η v.2)

def equivSpin {L} : (V L → Bool) ≃ (P L → Bool) × (P L → Bool) where
  toFun σ := (fun i => spinProduct (σ (true,i)) (σ (false,i)), fun i => σ (true,i))
  invFun q := spins q.1 q.2
  left_inv σ := by
    funext p
    rcases p with ⟨b,i⟩
    cases b
    · change spinProduct (σ (true,i)) (spinProduct (σ (true,i)) (σ (false,i))) = σ (false,i)
      cases σ (true,i) <;> cases σ (false,i) <;> rfl
    · rfl
  right_inv q := by
    apply Prod.ext
    · funext i
      change spinProduct (q.2 i) (spinProduct (q.2 i) (q.1 i)) = q.1 i
      cases q.2 i <;> cases q.1 i <;> rfl
    · rfl

private def J {L} (β : ℝ) (η : P L → Bool) (e : P L×P L) : ℝ :=
  if latticeDistance (loc (true,e.1)) (loc (true,e.2))=1
  then β/2*(1+value (η e.1)*value (η e.2)) else 0

private lemma J_nonneg {L} {β} (hβ : 0≤β) (η : P L → Bool) (e) : 0≤J β η e := by
  unfold J
  split_ifs
  · apply mul_nonneg (by positivity)
    cases η e.1 <;> cases η e.2 <;> norm_num [value]
  · exact le_rfl

private def seam {L} (β : ℝ) (η : P L → Bool) (i : P L) : ℝ :=
  if i.1.val=0 then β*value (η i) else 0

private def bonds (L) := Finset.univ.filter (fun e : V L×V L => latticeDistance (loc e.1) (loc e.2)=1)

lemma sum_halves {L} (f : V L → ℝ) :
    (∑ v, f v) = (∑ i : P L, f (true,i)) + ∑ i : P L, f (false,i) := by
  rw [Fintype.sum_prod_type,Fintype.sum_bool]

private lemma weight {L} (β : ℝ) (η u : P L → Bool) :
    bondWeight (bonds L) (fun _ => β/2) (spins η u) =
      Real.exp (∑ i, seam β η i) *
      Real.exp (∑ e : P L×P L, J β η e*(value (u e.1)*value (u e.2))) := by
  let a (v w : V L) := if latticeDistance (loc v) (loc w)=1 then
    β/2 * (value (spins η u v)*value (spins η u w)) else 0
  have hh (i j : P L) : a (true,i) (true,j) + a (false,i) (false,j) =
      J β η (i,j)*(value (u i)*value (u j)) := by
    simp only [a,spins,Bool.false_eq_true,ite_false,ite_true,J,same_dist,spin_val]
    split_ifs <;> ring
  have cross (i j : P L) : a (true,i) (false,j) + a (false,i) (true,j) =
      if j=i then seam β η i else 0 := by
    have h1 : latticeDistance (loc (true,i)) (loc (false,j)) = 1 ↔ i=j ∧ i.1.val=0 := cross_dist true i j
    have h2 : latticeDistance (loc (false,i)) (loc (true,j)) = 1 ↔ i=j ∧ i.1.val=0 := cross_dist false i j
    by_cases hij : j=i
    · subst j
      by_cases h : i.1.val=0
      · simp [a,spins,spin_val,h1,h2,h,seam]
        have hv := val_sq (u i); linear_combination β*value (η i)*hv
      · simp [a,h1,h2,h,seam]
    · simp [a,h1,h2,hij,Ne.symm hij]
  have rearr (i j : P L) :
      a (true,i) (true,j) + a (true,i) (false,j) +
      (a (false,i) (true,j)+a (false,i) (false,j)) =
      (if j=i then seam β η i else 0)+J β η (i,j)*(value (u i)*value (u j)) := by
    rw [← hh, ← cross]; ring
  rw [← Real.exp_add]
  apply congrArg Real.exp
  unfold bonds
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  change (∑ v, ∑ w, a v w) = _
  have hp : (∑ e : P L×P L, J β η e * (value (u e.1)*value (u e.2))) =
      ∑ i : P L, ∑ j : P L, J β η (i,j)*(value (u i)*value (u j)) := Fintype.sum_prod_type _
  rw [hp]
  simp only [sum_halves]
  simp_rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  calc _ = ∑ j, ((if j=i then seam β η i else 0)+J β η (i,j)*(value (u i)*value (u j))) :=
          Finset.sum_congr rfl fun j _ => by rw [← rearr]
       _ = _ := by simp [Finset.sum_add_distrib]

/-- Pair order across a coordinate bond plane on the exact finite induced
rectangle; occupied cross-interface bonds remain in the scalar seam factor. -/
theorem finite_same_side {L β} (hβ : 0≤β) (i j : P L) :
    volumePair β loc (true,i) (false,j) ≤ volumePair β loc (true,i) (true,j) := by
  classical
  let W (σ : V L → Bool) := bondWeight (bonds L) (fun _ => β/2) σ
  let H (σ : V L → Bool) := W σ * (value (σ (true,i)) *
    (value (σ (true,j))-value (σ (false,j))))
  have hH : 0 ≤ ∑ σ, H σ := by
    rw [← Equiv.sum_comp equivSpin.symm H, Fintype.sum_prod_type]
    apply Finset.sum_nonneg
    intro η _
    let c := (1-value (η j))*Real.exp (∑ k, seam β η k)
    have hc : 0≤c := by
      apply mul_nonneg _ (Real.exp_pos _).le
      cases η j <;> norm_num [value]
    have hterm (u : P L → Bool) : H (equivSpin.symm (η,u)) =
        c*((value (u i)*value (u j))*
          Real.exp (∑ e : P L×P L, J β η e*(value (u e.1)*value (u e.2)))) := by
      change H (spins η u) = _
      simp only [H,W,weight,spins,Bool.false_eq_true,ite_false,ite_true,spin_val,c]; ring
    simp_rw [hterm,← Finset.mul_sum]
    exact mul_nonneg hc (finite_pair_bond_sum_nonneg Finset.univ id (J β η) (J_nonneg hβ η) i j)
  apply div_le_div_of_nonneg_right _ (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
  apply sub_nonneg.mp
  rw [← Finset.sum_sub_distrib]
  apply hH.trans_eq
  apply Finset.sum_congr rfl
  intro σ _
  dsimp [H,W,volumePair,bonds,bondScore]
  ring

def place {L} (x : BoxSite L) : V L := by
  have hx := x.property
  simp only [cube,Fintype.mem_piFinset,Finset.mem_Icc] at hx
  have h0 := hx 0
  let i := if 0<x.val 0 then (x.val 0-1).toNat else (-x.val 0).toNat
  have hi : i<L+1 := by dsimp [i]; split_ifs <;> omega
  exact (decide (0<x.val 0),⟨i,hi⟩,⟨x.val 1,Finset.mem_Icc.mpr (hx 1)⟩,
    ⟨x.val 2,Finset.mem_Icc.mpr (hx 2)⟩)

lemma place_loc {L} (x : BoxSite L) : loc (place x) = x.val := by
  ext i
  fin_cases i
  · simp [loc,place]; split_ifs <;> omega
  · rfl
  · rfl

def inner (L : ℕ) : BoxSite L ↪ V L where
  toFun := place
  inj' := fun x y h => Subtype.ext <| (place_loc x).symm.trans ((congrArg loc h).trans (place_loc y))

def outer (L : ℕ) : V L ↪ BoxSite (L+1) where
  toFun p := ⟨loc p, by
    simp only [cube,Fintype.mem_piFinset,Finset.mem_Icc]
    intro j
    obtain ⟨b,i,u,v⟩ := p
    have hi := i.isLt
    have hu := Finset.mem_Icc.mp u.property
    have hv := Finset.mem_Icc.mp v.property
    cases b <;> fin_cases j <;> simp [loc] <;> omega⟩
  inj' := fun _ _ h => loc_inj (congrArg Subtype.val h)

lemma place_pos {L} (x : BoxSite L) (hx : 0<x.val 0) : (place x).1=true := by
  simp [place,hx]

def reflected (v : Site) : Site := ![1-v 0,v 1,v 2]

lemma flip_loc {L} (j : P L) : loc (false,j) = reflected (loc (true,j)) := by
  ext a; fin_cases a <;> simp [loc,reflected]

lemma ev_cube (v : Site) : ∀ᶠ L : ℕ in atTop, v∈cube L := by
  filter_upwards [eventually_ge_atTop (∑ j, (v j).natAbs)] with L hL
  simp only [cube,Fintype.mem_piFinset,Finset.mem_Icc]
  intro j
  have H := Finset.single_le_sum (f:=fun i => (v i).natAbs) (fun i _ => Nat.zero_le _) (mem_univ j)
  change (v j).natAbs ≤ ∑ j, (v j).natAbs at H
  omega

/-- Infinite-volume bond-mirror comparison from genuine finite rectangular
Gibbs laws squeezed between two successive centered free cubes. -/
theorem same_side {β g} (hg : IsFreeTwoPoint β g) (hβ : 0≤β)
    (x y : Site) (hx : 0<x 0) (hy : 0<y 0) :
    g (x-reflected y) ≤ g (x-y) := by
  have hG := hg.stationary_pair_limit hβ
  have hlim := (Filter.tendsto_add_atTop_iff_nat 1).mpr (hG x y)
  apply le_of_tendsto_of_tendsto (hG x (reflected y)) hlim
  filter_upwards [ev_cube x,ev_cube y,ev_cube (reflected y)] with L hX hY hY'
  let X : BoxSite L := ⟨x,hX⟩
  let Y : BoxSite L := ⟨y,hY⟩
  let Y' : BoxSite L := ⟨reflected y,hY'⟩
  let i := (place X).2
  let j := (place Y).2
  have h1 : inner L X = (true,i) := Prod.ext (place_pos X hx) rfl
  have h2 : inner L Y = (true,j) := Prod.ext (place_pos Y hy) rfl
  have h3 : inner L Y' = (false,j) := by
    apply loc_inj
    rw [show loc (inner L Y')=reflected y from place_loc _,flip_loc]
    have ho : loc (true,j)=y := by rw [← h2]; exact place_loc Y
    rw [ho]
  have hlo := volumePair_embed Subtype.val loc (inner L) (fun t => place_loc t) hβ X Y'
  have hhi := volumePair_embed loc Subtype.val (outer L) (fun _ => rfl) hβ (true,i) (true,j)
  rw [volumePair_cube,boxCorrelation_eq_freePair,h1,h3] at hlo
  rw [volumePair_cube,boxCorrelation_eq_freePair] at hhi
  change volumePair β loc (true,i) (true,j) ≤ freePair β (L+1) (loc (true,i)) (loc (true,j)) at hhi
  have hi : loc (true,i) = x := by rw [← h1]; exact place_loc X
  have hj : loc (true,j) = y := by rw [← h2]; exact place_loc Y
  rw [hi,hj] at hhi
  exact hlo.trans ((finite_same_side hβ i j).trans hhi)

/-- Unit-step transverse-uniform coordinate monotonicity of the original Gibbs
thermodynamic two-point function. No critical-temperature theorem is assumed. -/
theorem coordinate_antitone {β g} (hg : IsFreeTwoPoint β g) (hβ : 0≤β) (b c : ℤ) :
    Antitone (fun k : ℕ => g ![(k:ℤ),b,c]) := by
  apply antitone_nat_of_succ_le
  intro k
  have H := same_side hg hβ ![(k:ℤ)+1,b,c] ![1,0,0] (by simp) (by norm_num)
  have h1 : (![(k:ℤ)+1,b,c]:Site)-reflected ![1,0,0] = ![((k+1:ℕ):ℤ),b,c] := by
    ext i; fin_cases i <;> simp [reflected]
  have h2 : (![(k:ℤ)+1,b,c]:Site)-![1,0,0] = ![(k:ℤ),b,c] := by
    ext i; fin_cases i <;> simp
  rwa [h1,h2] at H

private theorem product_gram {S I : Type*} [Fintype S] [DecidableEq I]
    (A B : I → ℝ) (U : I → S → ℝ) (hA : ∀ i, 0 ≤ A i) (hB : ∀ i, 0 ≤ B i)
    (T : Finset I) (F : S → ℝ) :
    0 ≤ ∑ u, ∑ v, F u * F v * ∏ i ∈ T, (A i + B i * U i u * U i v) := by
  classical
  induction T using Finset.induction_on generalizing F with
  | empty =>
    simp only [Finset.prod_empty,mul_one,←Finset.mul_sum,←Finset.sum_mul]
    exact mul_self_nonneg _
  | @insert i T hi ih =>
    let K (u v : S) := ∏ a ∈ T, (A a + B a * U a u * U a v)
    let G (u : S) := F u * U i u
    have he : ∑ u, ∑ v, F u * F v * ∏ j ∈ insert i T, (A j + B j * U j u * U j v) =
        A i * (∑ u, ∑ v, F u*F v*K u v) + B i * (∑ u, ∑ v, G u*G v*K u v) := by
      simp only [Finset.prod_insert hi,Finset.mul_sum,←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro u _
      apply Finset.sum_congr rfl; intro v _
      dsimp only [K,G]; ring
    rw [he]
    exact add_nonneg (mul_nonneg (hA i) (ih F)) (mul_nonneg (hB i) (ih G))

private def halves (L : ℕ) : (V L → Bool) ≃ (P L → Bool) × (P L → Bool) where
  toFun σ := (fun i => σ (true,i), fun i => σ (false,i))
  invFun q v := if v.1 then q.1 v.2 else q.2 v.2
  left_inv σ := by funext ⟨b,i⟩; cases b <;> rfl
  right_inv q := by rcases q with ⟨u,v⟩; rfl

private def halfScore {L : ℕ} (β : ℝ) (u : P L → Bool) (e : P L × P L) : ℝ :=
  if latticeDistance (loc (true,e.1)) (loc (true,e.2)) = 1
  then β/2*(value (u e.1)*value (u e.2)) else 0

private def wallCoupling {L : ℕ} (β : ℝ) (i : P L) := if i.1.val=0 then β else 0

private theorem half_weight {L : ℕ} (β : ℝ) (u v : P L → Bool) :
    bondWeight (bonds L) (fun _ => β/2) ((halves L).symm (u,v)) =
      (Real.exp (∑ e, halfScore β u e) * Real.exp (∑ e, halfScore β v e)) *
       ∏ i, (Real.cosh (wallCoupling β i) +
         Real.sinh (wallCoupling β i) * value (u i) * value (v i)) := by
  let η i := spinProduct (u i) (v i)
  have hspin : (halves L).symm (u,v) = spins η u := by
    funext ⟨b,i⟩
    cases b <;> cases hu : u i <;> cases hv : v i <;> simp [η,halves,spins,spinProduct,hu,hv]
  have H (e : P L × P L) :
      J β η e*(value (u e.1)*value (u e.2)) = halfScore β u e + halfScore β v e := by
    simp only [J,halfScore,η,spin_val]
    split_ifs
    · cases u e.1 <;> cases u e.2 <;> cases v e.1 <;> cases v e.2 <;> norm_num [value] <;> ring
    · ring
  have Hwall (i : P L) : Real.exp (seam β η i) = Real.cosh (wallCoupling β i) +
      Real.sinh (wallCoupling β i) * value (u i) * value (v i) := by
    by_cases hi : i.1.val=0
    · cases hu : u i <;> cases hv : v i <;>
        simp [seam,η,spinProduct,wallCoupling,hi,hu,hv,value,←Real.cosh_add_sinh]
    · simp [seam,wallCoupling,hi]
  rw [hspin,weight]
  simp only [H,Finset.sum_add_distrib,Real.exp_add,Real.exp_sum,Hwall]
  ring

private theorem finite_reflection_form {L β} (hβ : 0 ≤ β) (F : (P L → Bool) → ℝ) :
    0 ≤ ∑ σ, bondWeight (bonds L) (fun _ => β/2) σ *
      (F (fun i => σ (true,i)) * F (fun i => σ (false,i))) := by
  let W (σ : V L → Bool) := bondWeight (bonds L) (fun _ => β/2) σ *
    (F (fun i => σ (true,i)) * F (fun i => σ (false,i)))
  let G (u : P L → Bool) := F u * Real.exp (∑ e, halfScore β u e)
  change 0 ≤ ∑ σ, W σ
  rw [←Equiv.sum_comp (halves L).symm W,Fintype.sum_prod_type]
  refine (product_gram (fun i : P L => Real.cosh (wallCoupling β i))
    (fun i => Real.sinh (wallCoupling β i)) (fun i u => value (u i))
    (fun i => (Real.cosh_pos _).le) (fun i => Real.sinh_nonneg_iff.mpr
      (by unfold wallCoupling; split <;> positivity)) Finset.univ G).trans_eq ?_
  apply Finset.sum_congr rfl; intro u _
  apply Finset.sum_congr rfl; intro v _
  dsimp only [W]
  rw [half_weight]
  change G u * G v * _ = _ * (F u * F v)
  unfold G; ring

private theorem finite_reflected_positive {L β} (hβ : 0 ≤ β) {ι : Type*} [Fintype ι]
    (x : ι → P L) (c : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, c i * c j * volumePair β loc (true,x i) (false,x j) := by
  classical
  let W (σ : V L → Bool) := bondWeight (bonds L) (fun _ => β/2) σ
  let F (u : P L → Bool) := ∑ i, c i * value (u (x i))
  have hf := finite_reflection_form hβ F
  have hz : 0 ≤ ∑ σ, W σ := Finset.sum_nonneg (fun _ _ => (Real.exp_pos _).le)
  have hswap (a : (V L → Bool) → ι → ι → ℝ) :
      (∑ i, ∑ j, ∑ σ, a σ i j) = ∑ σ, ∑ i, ∑ j, a σ i j := by
    calc _ = ∑ i, ∑ σ, ∑ j, a σ i j := sum_congr rfl (fun _ _ => sum_comm)
         _ = _ := sum_comm
  change 0 ≤ ∑ i, ∑ j, c i*c j * ((∑ σ, W σ *
      (value (σ (true,x i))*value (σ (false,x j)))) / ∑ σ, W σ)
  simp_rw [←mul_div_assoc,Finset.mul_sum]
  simp_rw [div_eq_mul_inv,←Finset.sum_mul]
  rw [←div_eq_mul_inv]
  apply div_nonneg _ hz
  rw [hswap]
  refine hf.trans_eq (Finset.sum_congr rfl (fun σ _ => ?_))
  change W σ * ((∑ i, c i*value (σ (true,x i))) * ∑ j, c j*value (σ (false,x j))) = _
  simp only [Finset.sum_mul,Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  ring

def port (L : ℕ) (x : Site) : P L :=
  if hx : x ∈ cube L then (place (⟨x,hx⟩:BoxSite L)).2
  else (0,⟨0,by simp⟩,⟨0,by simp⟩)

private theorem port_tendsto {β : ℝ} {g : Site → ℝ} (hg : IsFreeTwoPoint β g) (hβ : 0≤β)
    (x y : Site) (hx : 0<x 0) (hy : 0<y 0) :
    Tendsto (fun L => volumePair β loc (true,port L x) (false,port L y)) atTop
      (𝓝 (g (x-reflected y))) := by
  have hG := hg.stationary_pair_limit hβ x (reflected y)
  have hboth : ∀ᶠ L : ℕ in atTop, freePair β L x (reflected y) ≤
      volumePair β loc (true,port L x) (false,port L y) ∧
      volumePair β loc (true,port L x) (false,port L y) ≤ freePair β (L+1) x (reflected y) := by
    filter_upwards [ev_cube x,ev_cube y,ev_cube (reflected y)] with L hX hY hY'
    let X : BoxSite L := ⟨x,hX⟩
    let Y : BoxSite L := ⟨y,hY⟩
    let Z : BoxSite L := ⟨reflected y,hY'⟩
    have ex : inner L X = (true,port L x) := Prod.ext (place_pos X hx)
      (by simp only [X,port,dif_pos hX]; rfl)
    have ey : inner L Y = (true,port L y) := Prod.ext (place_pos Y hy)
      (by simp only [Y,port,dif_pos hY]; rfl)
    have lx : loc (true,port L x) = x := by rw [←ex]; exact place_loc X
    have ly : loc (false,port L y) = reflected y := by
      rw [flip_loc,←ey,show loc (inner L Y) = y from place_loc Y]
    have ez : inner L Z = (false,port L y) := loc_inj ((place_loc Z).trans ly.symm)
    have hlo := volumePair_embed Subtype.val loc (inner L) (fun t => place_loc t) hβ X Z
    have hhi := volumePair_embed loc Subtype.val (outer L) (fun _ => rfl) hβ
      (true,port L x) (false,port L y)
    rw [volumePair_cube,boxCorrelation_eq_freePair,ex,ez] at hlo
    rw [volumePair_cube,boxCorrelation_eq_freePair] at hhi
    change _ ≤ freePair β (L+1) (loc (true,port L x)) (loc (false,port L y)) at hhi
    rw [lx,ly] at hhi
    exact ⟨hlo,hhi⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hG ((tendsto_add_atTop_iff_nat 1).mpr hG)
    (hboth.mono fun _ => And.left) (hboth.mono fun _ => And.right)

/-- Positive quadratic form at the bond plane x₀=1/2 for the original
ferromagnetic thermodynamic correlation. The finite representatives use
the true cross-interface bonds of the free rectangle. -/
theorem reflected_positive {β : ℝ} {g : Site → ℝ} (hg : IsFreeTwoPoint β g) (hβ : 0≤β)
    {ι : Type*} [Fintype ι] (x : ι → Site) (hx : ∀ i, 0 < x i 0) (c : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, c i * c j * g (x i-reflected (x j)) := by
  have hm : Tendsto (fun L => ∑ i, ∑ j, c i*c j *
      volumePair β loc (true,port L (x i)) (false,port L (x j))) atTop
      (𝓝 (∑ i, ∑ j, c i*c j*g (x i-reflected (x j)))) :=
    tendsto_finset_sum _ (fun i _ => tendsto_finset_sum _ (fun j _ =>
      tendsto_const_nhds.mul (port_tendsto hg hβ (x i) (x j) (hx i) (hx j))))
  exact ge_of_tendsto' hm (fun L => finite_reflected_positive hβ (fun i => port L (x i)) c)



end IsingScaling.BondMirror
end
end

/-! Source 56 · MathlibProbe.IsingAnnularGradient. -/
section
/-! Unit-step annular gradient estimates for actual free-limit correlations.
An oblique normal and the longitudinal axis control each transverse step. -/
noncomputable section
open Finset
open scoped BigOperators
namespace IsingScaling
namespace AnnularGradient
open NormalDifference

def weight (k R : ℕ) := ((min (2*k) R:ℕ):ℝ)^3 * (k+1:ℕ)
private lemma weight_nonneg (k R) : 0≤weight k R := by unfold weight; positivity

private theorem axial_two {β g} (hg : IsFreeTwoPoint β g) (hβ : 0≤β)
    (k R : ℕ) (hk : 0<k) (hR : 0<R) (a b c : ℤ) (ha : 4*(k:ℤ)≤a) :
    weight k R * |g ![a,b,c] - g ![a+2,b,c]| ≤ 1728*susceptibility g R := by
  let w : Site := ![a-4*(k:ℤ),b,c]
  have hu := susceptibility_difference hg hβ .axis w 0 (by simp [tip,w]; omega)
    (by simp [tip]) 1 k (2*k) R hk hR (by omega)
  have he (m : ℕ) : kernel .axis g w 0 (2*m) = g ![2*(m:ℤ)+(a-4*k),b,c] := by
    apply congrArg g; ext i; fin_cases i <;> simp [w,step,NormalDifference.refl]
  simpa only [Function.iterate_one,Packet.diff,he,Nat.cast_add,Nat.cast_mul,Nat.cast_one,
    Nat.cast_ofNat,pow_one,show 2*(2*(k:ℤ))+(a-4*k)=a by ring,
    show 2*(2*(k:ℤ)+1)+(a-4*k)=a+2 by ring,weight] using hu

private theorem diagonal_two {β g} (hg : IsFreeTwoPoint β g) (hβ : 0≤β)
    (k R : ℕ) (hk : 0<k) (hR : 0<R) (a b c : ℤ) (hab : 8*(k:ℤ)≤a-b) :
    weight k R * |g ![a,b,c] - g ![a+2,b-2,c]| ≤ 1728*susceptibility g R := by
  let w : Site := ![a-4*(k:ℤ),b+4*k,c]
  have hu := susceptibility_difference hg hβ .faceDiagonal w 0 (by simp [tip,w]; omega)
    (by simp [tip]) 1 k (2*k) R hk hR (by omega)
  have he (m : ℕ) : kernel .faceDiagonal g w 0 (2*m) =
      g ![2*(m:ℤ)+(a-4*k),-(2*(m:ℤ))+(b+4*k),c] := by
    apply congrArg g; ext i; fin_cases i <;> simp [w,step,NormalDifference.refl]
  simpa only [Function.iterate_one,Packet.diff,he,Nat.cast_add,Nat.cast_mul,Nat.cast_one,
    Nat.cast_ofNat,pow_one,show 2*(2*(k:ℤ))+(a-4*k)=a by ring,
    show 2*(2*(k:ℤ)+1)+(a-4*k)=a+2 by ring,
    show -(2*(2*(k:ℤ)))+(b+4*k)=b by ring,
    show -(2*(2*(k:ℤ)+1))+(b+4*k)=b-2 by ring,weight] using hu

private lemma swap01 {β g} (hg : IsFreeTwoPoint β g) (a b c : ℤ) : g ![a,b,c]=g ![b,a,c] := by
  have hv : signedPerm (Equiv.swap 0 1) (fun _=>false) ![a,b,c]=![b,a,c] := by ext i; fin_cases i <;> rfl
  exact (freeLimit_signedPerm hg _ _ _).symm.trans (congrArg g hv)
private lemma swap02 {β g} (hg : IsFreeTwoPoint β g) (a b c : ℤ) : g ![a,b,c]=g ![c,b,a] := by
  have hv : signedPerm (Equiv.swap 0 2) (fun _=>false) ![a,b,c]=![c,b,a] := by ext i; fin_cases i <;> rfl
  exact (freeLimit_signedPerm hg _ _ _).symm.trans (congrArg g hv)
private lemma signY {β g} (hg : IsFreeTwoPoint β g) (a b c : ℤ) : g ![a,-b,c]=g ![a,b,c] := by
  have hv : signedPerm (Equiv.refl _) (fun i=>decide (i=1)) ![a,b,c]=![a,-b,c] := by ext i; fin_cases i <;> rfl
  exact (congrArg g hv).symm.trans (freeLimit_signedPerm hg _ _ _)

theorem longitudinal {β g} (hg : IsFreeTwoPoint β g) (hβ : 0≤β)
    (k R : ℕ) (hk : 0<k) (hR : 0<R) (a : ℕ) (b c : ℤ) (ha : 4*k≤a) :
    weight k R * |g ![(a:ℤ),b,c] - g ![(a:ℤ)+1,b,c]| ≤ 1728*susceptibility g R := by
  let F (m : ℕ) := g ![(m:ℤ),b,c]
  have hanti : Antitone F := BondMirror.coordinate_antitone hg hβ b c
  have h1 := hanti (show a≤a+1 by omega)
  have h2 := hanti (show a+1≤a+2 by omega)
  change weight k R * |F a-F (a+1)| ≤ _
  have hh := axial_two hg hβ k R hk hR a b c (by exact_mod_cast ha)
  change weight k R * |F a-F (a+2)| ≤ _ at hh
  rw [abs_of_nonneg (sub_nonneg.mpr h1)]
  rw [abs_of_nonneg (sub_nonneg.mpr (h2.trans h1))] at hh
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left h2 _) (weight_nonneg ..)).trans hh

theorem transverse {β g} (hg : IsFreeTwoPoint β g) (hβ : 0≤β)
    (k R : ℕ) (hk : 0<k) (hR : 0<R) (a b : ℕ) (c : ℤ) (ha : 8*k≤a) :
    weight k R * |g ![(a:ℤ),(b:ℤ),c]-g ![(a:ℤ),(b:ℤ)+1,c]| ≤ 3456*susceptibility g R := by
  let F (m : ℕ) := g ![(a:ℤ),(m:ℤ),c]
  have hanti : Antitone F := by
    intro m n hmn
    exact (swap01 hg a n c).le.trans (((BondMirror.coordinate_antitone hg hβ a c hmn)).trans (swap01 hg a m c).ge)
  have h1 := hanti (show b≤b+1 by omega)
  have h2 := hanti (show b+1≤b+2 by omega)
  have hdiag := diagonal_two hg hβ k R hk hR a (-(b:ℤ)) c (by omega)
  have hax := axial_two hg hβ k R hk hR a (-((b+2:ℕ):ℤ)) c (by exact_mod_cast (show 4*k≤a by omega))
  rw [show -(b:ℤ)-2 = -((b+2:ℕ):ℤ) by omega] at hdiag
  rw [signY hg, signY hg] at hdiag hax
  change weight k R * |F b-F (b+1)| ≤ _
  rw [abs_of_nonneg (sub_nonneg.mpr h1)]
  have htri := abs_sub_le (F b) (g ![(a:ℤ)+2,((b+2:ℕ):ℤ),c]) (F (b+2))
  rw [abs_sub_comm (g ![(a:ℤ)+2,((b+2:ℕ):ℤ),c])] at htri
  have ht := mul_le_mul_of_nonneg_left htri (weight_nonneg k R)
  have hmono := mul_le_mul_of_nonneg_left (sub_le_sub_left h2 (F b)) (weight_nonneg k R)
  rw [abs_of_nonneg (sub_nonneg.mpr (h2.trans h1))] at ht
  change _ * |F b - _| ≤ _ at hdiag
  change _ * |F (b+2) - _| ≤ _ at hax
  rw [mul_add] at ht
  linarith only [hmono,ht,hdiag,hax]

private def oct (a b c : ℕ) : Site := ![(a:ℤ),(b:ℤ),(c:ℤ)]
private lemma abs_coordinates {β g} (hg : IsFreeTwoPoint β g) (x : Site) :
    g x = g (oct (x 0).natAbs (x 1).natAbs (x 2).natAbs) := by
  let s (i : Fin 3) := decide (x i<0)
  have H : signedPerm (Equiv.refl _) s x = oct (x 0).natAbs (x 1).natAbs (x 2).natAbs := by
    ext j
    have aux (j : Fin 3) : signedPerm (Equiv.refl _) s x j = ((x j).natAbs:ℤ) := by
      change (if decide (x j<0) then -(x j) else x j) = _
      rw [Int.natCast_natAbs]
      by_cases hj : x j < 0
      · simp [hj,abs_of_neg hj]
      · simp [hj,abs_of_nonneg (le_of_not_gt hj)]
    fin_cases j <;> apply aux
  exact (freeLimit_signedPerm hg _ _ x).symm.trans (congrArg g H)

private lemma first_chart {β g} (hg : IsFreeTwoPoint β g) (hβ : 0≤β)
    (k R a b c : ℕ) (hk : 0<k) (hR : 0<R) (hfar : 8*k≤max a (max b c)) :
    weight k R * |g (oct a b c)-g (oct (a+1) b c)| ≤ 3456*susceptibility g R := by
  rcases le_or_gt (8*k) a with ha | ha
  · have H := longitudinal hg hβ k R hk hR a b c (by omega)
    have hχ := (hg.positive_cube_mass hβ).2 R
    exact H.trans (by linarith)
  rcases le_or_gt (8*k) b with hb | hb
  · change weight k R * |g ![(a:ℤ),b,c]-g ![((a+1:ℕ):ℤ),b,c]| ≤ _
    rw [swap01 hg a b c, swap01 hg (a+1:ℕ) b c]
    exact transverse hg hβ k R hk hR b a c hb
  · have hc : 8*k≤c := by omega
    change weight k R * |g ![(a:ℤ),b,c]-g ![((a+1:ℕ):ℤ),b,c]| ≤ _
    rw [swap01 hg a b c, swap01 hg (a+1:ℕ) b c,swap02 hg b a c,swap02 hg b (a+1:ℕ) c]
    exact transverse hg hβ k R hk hR c a b hc

private lemma second_chart {β g} (hg : IsFreeTwoPoint β g) (hβ : 0≤β)
    (k R a b c : ℕ) (hk : 0<k) (hR : 0<R) (hfar : 8*k≤max a (max b c)) :
    weight k R * |g (oct a b c)-g (oct a (b+1) c)| ≤ 3456*susceptibility g R := by
  change weight k R * |g ![(a:ℤ),b,c]-g ![(a:ℤ),((b+1:ℕ):ℤ),c]| ≤ _
  rw [swap01 hg a b c,swap01 hg a (b+1:ℕ) c]
  exact first_chart hg hβ k R b a c hk hR (by omega)

private lemma third_chart {β g} (hg : IsFreeTwoPoint β g) (hβ : 0≤β)
    (k R a b c : ℕ) (hk : 0<k) (hR : 0<R) (hfar : 8*k≤max a (max b c)) :
    weight k R * |g (oct a b c)-g (oct a b (c+1))| ≤ 3456*susceptibility g R := by
  change weight k R * |g ![(a:ℤ),b,c]-g ![(a:ℤ),b,((c+1:ℕ):ℤ)]| ≤ _
  rw [swap02 hg a b c,swap02 hg a b (c+1:ℕ)]
  exact first_chart hg hβ k R c b a hk hR (by omega)

/-- A uniform bound for every nearest-neighbor increment on the actual lattice,
with a single lattice site of slack at the inner edge of the chart. -/
theorem adjacent {β g} (hg : IsFreeTwoPoint β g) (hβ : 0≤β) (k R : ℕ)
    (hk : 0<k) (hR : 0<R) (x y : Site) (hxy : latticeDistance x y=1)
    (hfar : ∃ i, 8*k+1≤(x i).natAbs) :
    weight k R * |g x-g y| ≤ 3456*susceptibility g R := by
  have H : 8*k+1 ≤ max (x 0).natAbs (max (x 1).natAbs (x 2).natAbs) := by
    rcases hfar with ⟨i,hi⟩; fin_cases i
    · exact hi.trans (le_max_left _ _)
    · exact hi.trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact hi.trans ((le_max_right _ _).trans (le_max_right _ _))
  simp only [latticeDistance, Fin.sum_univ_three] at hxy
  let a := (x 0).natAbs
  let b := (x 1).natAbs
  let c := (x 2).natAbs
  let d := (y 0).natAbs
  let e := (y 1).natAbs
  let f := (y 2).natAbs
  have cmp (i : Fin 3) :
      (x i).natAbs ≤ (y i).natAbs + (x i-y i).natAbs ∧
      (y i).natAbs ≤ (x i).natAbs + (x i-y i).natAbs := by omega
  have h0 := cmp 0
  have h1 := cmp 1
  have h2 := cmp 2
  have hcases : (a=d ∧ b=e ∧ c=f) ∨ (a+1=d ∧ b=e ∧ c=f) ∨ (d+1=a ∧ b=e ∧ c=f) ∨
      (a=d ∧ b+1=e ∧ c=f) ∨ (a=d ∧ e+1=b ∧ c=f) ∨
      (a=d ∧ b=e ∧ c+1=f) ∨ (a=d ∧ b=e ∧ f+1=c) := by
    dsimp only [a,b,c,d,e,f]; omega
  rw [abs_coordinates hg x,abs_coordinates hg y]
  change weight k R * |g (oct a b c)-g (oct d e f)| ≤ _
  change 8*k+1 ≤ max a (max b c) at H
  rcases hcases with h|h|h|h|h|h|h
  · rw [h.1,h.2.1,h.2.2,sub_self,abs_zero,mul_zero]
    exact mul_nonneg (by norm_num) ((hg.positive_cube_mass hβ).2 R).le
  · rw [← h.1, ← h.2.1, ← h.2.2]; exact first_chart hg hβ k R a b c hk hR (by omega)
  · rw [← h.1, h.2.1,h.2.2,abs_sub_comm]; exact first_chart hg hβ k R d e f hk hR (by omega)
  · rw [← h.1, ← h.2.1, ← h.2.2]; exact second_chart hg hβ k R a b c hk hR (by omega)
  · rw [h.1, ← h.2.1, h.2.2,abs_sub_comm]; exact second_chart hg hβ k R d e f hk hR (by omega)
  · rw [← h.1, ← h.2.1, ← h.2.2]; exact third_chart hg hβ k R a b c hk hR (by omega)
  · rw [h.1, h.2.1, ← h.2.2,abs_sub_comm]; exact third_chart hg hβ k R d e f hk hR (by omega)

end AnnularGradient
end IsingScaling
end
end

/-! Source 57 · MathlibProbe.IsingPhysicalCoordinateBounds. -/
section
/-! Coordinate-box input for spatial compactness of the actual free Ising
correlation. The mesh size is chosen from one nonzero macroscopic coordinate. -/
noncomputable section
open Filter
open scoped Topology
namespace IsingScaling.Packet

private lemma upper_step (z : Site) (i : Fin 3) :
    latticeDistance z (Function.update z i (z i+1)) = 1 := by
  classical
  unfold latticeDistance
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Function.update_of_ne hji]
  · simp

private theorem local_values_increments {β g} (hg : IsFreeTwoPoint β g) (hβ : 0≤β)
    {R : ℕ → ℕ} (hR : Tendsto R atTop atTop) (x : Space) (hx : x≠0) :
    ∃ (j : Fin 3) (t B C : ℝ), 0<t ∧ 0≤C ∧ ∀ᶠ n in atTop, ∀ z : Site,
      |(scaledSite (R n) z) j - x j| < t →
      ‖normalization g (R n)*g z‖ ≤ B ∧
      ∀ i : Fin 3, dist (normalization g (R n)*g z)
        (normalization g (R n)*g (Function.update z i (z i+1))) ≤ C/(R n:ℝ) := by
  obtain ⟨j,hj⟩ : ∃ j : Fin 3, x j ≠ 0 := by
    by_contra! h; apply hx; ext j; exact h j
  let t := min (|x j|/2) 1
  let s := t/32
  have ht : 0<t := lt_min (half_pos (abs_pos.mpr hj)) zero_lt_one
  have hs : 0<s := by dsimp [s]; positivity
  have ht1 : t≤1 := min_le_right ..
  have ht2 : t≤|x j|/2 := min_le_left ..
  refine ⟨j,t,1728/s^3,3456/s^4,ht,by positivity,?_⟩
  have hrr : Tendsto (fun n => (R n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hR
  filter_upwards [hrr.eventually_ge_atTop (32/t),hR.eventually_ge_atTop 1] with n hbig hpos
  intro z hnear
  let r := R n
  have hr : 0<(r:ℝ) := by exact_mod_cast hpos
  have hχ := (hg.positive_cube_mass hβ).2 r
  have hnon := (hg.positive_cube_mass hβ).1
  let k := ⌊t*(r:ℝ)/16⌋₊
  have hlarge : 32≤(r:ℝ)*t := (div_le_iff₀ ht).mp hbig
  rw [mul_comm (r:ℝ) t] at hlarge
  have hk₁ : (k:ℝ)≤t*(r:ℝ)/16 := Nat.floor_le (by positivity)
  have hk₂ : t*(r:ℝ)/16<(k:ℝ)+1 := Nat.lt_floor_add_one _
  have hk : 0<k := by exact_mod_cast (show 0<(k:ℝ) by linarith only [hlarge,hk₂])
  have hlow : s*(r:ℝ)≤(k:ℝ) := by dsimp [s]; linarith only [hlarge,hk₂]
  have h2kr : 2*k ≤ r := by
    exact_mod_cast (show 2*(k:ℝ)≤r by linarith only [hk₁,mul_le_mul_of_nonneg_right ht1 hr.le])
  have hjj : t < |(scaledSite r z) j| := by
    have hh := abs_sub_le (x j) ((scaledSite r z) j) 0
    simp only [sub_zero,abs_sub_comm (x j)] at hh
    linarith only [hh,hnear,ht2]
  have habs : |(scaledSite r z) j| = ((z j).natAbs:ℝ)/(r:ℝ) := by
    change |(z j:ℝ)/(r:ℝ)| = _
    simp only [Nat.cast_natAbs,Int.cast_abs,abs_div,abs_of_pos hr]
  rw [habs] at hjj
  have hfar : 8*k+1 ≤ (z j).natAbs := by
    exact_mod_cast (show 8*(k:ℝ)+1≤((z j).natAbs:ℝ) by
      linarith only [(lt_div_iff₀ hr).mp hjj,hlarge,hk₁])
  have hcoord : k ≤ min (z j).natAbs r := le_min (by omega) (by omega)
  have hK3 : s^3*(r:ℝ)^3 ≤ ((min (z j).natAbs r:ℕ):ℝ)^3 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg hs.le hr.le) (hlow.trans (Nat.cast_le.mpr hcoord)) 3
  have hK4 : s^4*(r:ℝ)^4 ≤ AnnularGradient.weight k r := by
    rw [← mul_pow]
    calc
      _ ≤ (k:ℝ)^4 := pow_le_pow_left₀ (mul_nonneg hs.le hr.le) hlow 4
      _ ≤ _ := by
        unfold AnnularGradient.weight
        rw [min_eq_left h2kr]
        push_cast
        nlinarith [show 0≤(k:ℝ)^4 by positivity,show 0≤(k:ℝ)^3 by positivity]
  refine ⟨?_,?_⟩
  · have hbound := (mul_le_mul_of_nonneg_right hK3 (hnon z)).trans
        (site_coordinate_density hg hβ z j r (by omega) hpos)
    change ‖(r:ℝ)^3/susceptibility g r * g z‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (div_nonneg (by positivity) hχ.le) (hnon z))]
    field_simp [hχ.ne',hs.ne']
    nlinarith only [hbound]
  · intro i
    let y := Function.update z i (z i+1)
    have hbound := (mul_le_mul_of_nonneg_right hK4 (abs_nonneg (g z-g y))).trans
        (AnnularGradient.adjacent hg hβ k r hk hpos z y (upper_step z i) ⟨j,hfar⟩)
    change dist ((r:ℝ)^3/susceptibility g r * g z) ((r:ℝ)^3/susceptibility g r * g y) ≤ _
    rw [Real.dist_eq,←mul_sub,abs_mul,abs_of_nonneg (div_nonneg (by positivity) hχ.le)]
    field_simp [hχ.ne',hs.ne',hr.ne']
    nlinarith only [hbound]

theorem physical_coordinate_bounds {β g} (hg : IsFreeTwoPoint β g) (hβ : 0≤β)
    {R : ℕ → ℕ} (hR : Tendsto R atTop atTop) (x : Space) (hx : x≠0) :
    ∃ r C : ℝ, 0<r ∧ 0≤C ∧ ∀ᶠ n in atTop, ∀ z : Site,
      (∀ j, |(scaledSite (R n) z) j-x j|<r) →
      ∀ i : Fin 3, dist (normalization g (R n)*g z)
        (normalization g (R n)*g (Function.update z i (z i+1))) ≤ C/(R n:ℝ) := by
  obtain ⟨j,t,B,C,ht,hC,h⟩ := local_values_increments hg hβ hR x hx
  refine ⟨t,C,ht,hC,?_⟩
  filter_upwards [h] with n hn z hz
  exact (hn z (hz j)).2

theorem physical_coordinate_values {β g} (hg : IsFreeTwoPoint β g) (hβ : 0≤β)
    {R : ℕ → ℕ} (hR : Tendsto R atTop atTop) (x : Space) (hx : x≠0) :
    ∃ B, ∀ᶠ n in atTop, ‖normalization g (R n)*g (gridIndex (R n) x)‖ ≤ B := by
  obtain ⟨j,t,B,C,ht,hC,h⟩ := local_values_increments hg hβ hR x hx
  have H := gridIndex_scaled_tendsto (v := fun _ => x) hR tendsto_const_nhds
  have H' := (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.continuousAt.tendsto.comp H
  refine ⟨B,?_⟩
  filter_upwards [h,(Metric.tendsto_nhds.1 H') t ht] with n hn hx
  exact (hn _ (by simpa [Real.dist_eq] using hx)).1

end IsingScaling.Packet
end
end

/-! Source 58 · MathlibProbe.IsingPhysicalTwoPointProfiles. -/
section
/-! Spatial profiles of the actual Gibbs two-point function. The lattice
site in the limit may follow an arbitrary sequence converging to a
nonzero macroscopic displacement. For an already specified vague tangent
the auxiliary subsequence still realizes that very measure. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology CompactlySupported NNReal ENNReal
namespace IsingScaling.Packet
open IsingRotation

/-- Compactness on all annuli along a common subsequence of any sequence
of diverging lattice scales. The microscopic estimates come from the
actual free Ising correlation. -/
theorem exists_offOriginLimit {β g} (hg : IsFreeTwoPoint β g) (hβ : 0≤β)
    {R : ℕ → ℕ} (hR : Tendsto R atTop atTop) :
    ∃ (u : ℕ → ℕ) (f : Space → ℝ), StrictMono u ∧ OffOriginLimit g (R ∘ u) f :=
  extract_of_coordinate_bounds hR (physical_coordinate_values hg hβ hR)
    (physical_coordinate_bounds hg hβ hR)

end IsingScaling.Packet

namespace IsingScaling
open IsingRotation Packet

/-- A given locally finite two-point tangent and its same realizing
sequence, refined to a subsequence carrying a continuous spatial
profile off the origin. The arbitrary value of this density at zero is
chosen to be zero, while the contact mass is retained separately. -/
theorem IsTwoPointTangent.exists_spatial_profile {β : ℝ} {μ : Measure Space}
    [IsLocallyFiniteMeasure μ] (ht : IsTwoPointTangent β μ) (hβ : 0≤β) :
    ∃ (g : Site → ℝ) (R : ℕ → ℕ) (f : Space → ℝ),
      IsFreeTwoPoint β g ∧ Tendsto R atTop atTop ∧
      (∀ φ : C_c(Space,ℝ), Tendsto (fun n => ∫ x, φ x ∂twoPointMeasure g (R n))
        atTop (𝓝 (∫ x, φ x ∂μ))) ∧
      OffOriginLimit g R f ∧ ContinuousOn f {0}ᶜ ∧ LocallyIntegrable f ∧
      BoundedAwayFromOrigin f ∧ (∀ x, 0 ≤ f x) ∧
      μ = μ {0} • Measure.dirac 0 + volume.withDensity (fun v => ENNReal.ofReal (f v)) := by
  obtain ⟨g,R,hg,hn,hχ,hR,hm⟩ := ht.realizes
  obtain ⟨u,f₀,hu,hf₀⟩ := exists_offOriginLimit hg hβ hR
  let f (v : Space) := if v = 0 then 0 else f₀ v
  have hR' := hR.comp hu.tendsto_atTop
  have hsp : OffOriginLimit g (R ∘ u) f := by
    intro x hx k hk
    simpa only [f,hx,ite_false] using hf₀ x hx k hk
  have hm' (φ : C_c(Space,ℝ)) := (hm φ).comp hu.tendsto_atTop
  have hfc := hsp.continuousOn hR'
  refine ⟨g,R ∘ u,f,hg,hR',hm',hsp,hfc,
    offOrigin_locallyIntegrable hn hR' (fun n => hχ (u n)) hfc hsp,
    hsp.boundedAwayFromOrigin_of_free hg hβ hR',?_,
    tangent_eq_contact_add_density hn hR' (fun n => hχ (u n)) hsp hm'⟩
  intro x
  by_cases hx : x = 0
  · simp [f,hx]
  · exact hsp.nonneg_of_free hg hβ hR' x hx



end IsingScaling
end
end

/-! Source 59 · MathlibProbe.IsingTangentAnnularPartition. -/
section
/-! The spatial annuli on which estimates at infinity are used. The
unresolved choice of a constant contact mass never enters a shell:
all shell factors vanish in a neighbourhood of the origin. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff SchwartzMap ENNReal
namespace IsingScaling.Packet
open IsingRotation

/-- The cutoff is fixed in macroscopic Euclidean coordinates. -/
def spatialShellBump : ContDiffBump (0:Space) := ⟨1,2,by norm_num,by norm_num⟩

def spatialShellMother (x : Space) : ℝ :=
  spatialShellBump ((2:ℝ)⁻¹ • x) - spatialShellBump x

theorem spatialShellMother_smooth : ContDiff ℝ ∞ spatialShellMother :=
by
  have h : ContDiff ℝ ∞ (fun x : Space => (2:ℝ)⁻¹ • x) := contDiff_const_smul ((2:ℝ)⁻¹)
  exact (spatialShellBump.contDiff.comp h).sub spatialShellBump.contDiff

theorem spatialShellMother_even (x : Space) : spatialShellMother (-x) = spatialShellMother x := by
  simp only [spatialShellMother,smul_neg,ContDiffBump.neg]

theorem spatialShellMother_tsupport :
    tsupport spatialShellMother ⊆ {x : Space | 1 ≤ ‖x‖ ∧ ‖x‖ ≤ 4} := by
  apply closure_minimal _ ((isClosed_le continuous_const continuous_norm).inter
    (isClosed_le continuous_norm continuous_const))
  intro x hx
  change 1 ≤ ‖x‖ ∧ ‖x‖ ≤ 4
  by_contra H
  rw [not_and_or,not_le,not_le] at H
  apply hx
  rcases H with h|h
  · have h₁ : spatialShellBump x = 1 := spatialShellBump.one_of_mem_closedBall (by
      simpa [Metric.mem_closedBall,spatialShellBump] using h.le)
    have h₂ : spatialShellBump ((2:ℝ)⁻¹ • x) = 1 := spatialShellBump.one_of_mem_closedBall (by
      simp only [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_inv,
        abs_of_pos (show 0<(2:ℝ) by norm_num),spatialShellBump]
      linarith)
    simp only [spatialShellMother,h₁,h₂,sub_self]
  · have h₁ : spatialShellBump x = 0 := spatialShellBump.zero_of_le_dist (by
      change 2 ≤ dist x 0; rw [dist_zero_right]; linarith)
    have h₂ : spatialShellBump ((2:ℝ)⁻¹ • x) = 0 := spatialShellBump.zero_of_le_dist (by
      change 2 ≤ dist _ 0
      rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos (show 0<(2:ℝ) by norm_num)]
      linarith)
    simp only [spatialShellMother,h₁,h₂,sub_self]

theorem spatialShellMother_compact : HasCompactSupport spatialShellMother := by
  apply (isCompact_closedBall (0:Space) 4).of_isClosed_subset (isClosed_tsupport _)
  intro x hx
  simpa [Metric.mem_closedBall] using (spatialShellMother_tsupport hx).2

def spatialShellWeight (j : ℕ) (x : Space) : ℝ := spatialShellBump (((2:ℝ)^j)⁻¹ • x)
def spatialShellInner (f : Space → ℝ) (x : Space) : ℝ := spatialShellBump x * f x
def spatialShell (f : Space → ℝ) (j : ℕ) (x : Space) : ℝ :=
  spatialShellMother (((2:ℝ)^j)⁻¹ • x) * f x

theorem spatialShellWeight_step (j : ℕ) (x : Space) :
    spatialShellMother (((2:ℝ)^j)⁻¹ • x) = spatialShellWeight (j+1) x-spatialShellWeight j x := by
  simp only [spatialShellMother,spatialShellWeight,smul_smul,pow_succ,mul_inv_rev]

theorem spatialShell_telescope (N : ℕ) (x : Space) (f : Space → ℝ) :
    spatialShellInner f x + ∑ j ∈ Finset.range N, spatialShell f j x = spatialShellWeight N x * f x := by
  induction N with
  | zero => simp [spatialShellInner,spatialShellWeight]
  | succ N ih =>
    rw [Finset.sum_range_succ,←add_assoc,ih,spatialShell,spatialShellWeight_step]
    ring

theorem spatialShellWeight_eventually (x : Space) : ∀ᶠ N : ℕ in atTop, spatialShellWeight N x = 1 := by
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).eventually_ge_atTop ‖x‖] with N hN
  apply spatialShellBump.one_of_mem_closedBall
  change dist _ 0 ≤ 1
  rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos (by positivity : 0<(2:ℝ)^N)]
  exact (inv_mul_le_iff₀ (by positivity : 0<(2:ℝ)^N)).2 (by simpa using hN)

theorem OffOriginLimit.even {β g} (hg : IsFreeTwoPoint β g) {R : ℕ → ℕ}
    (hR : Tendsto R atTop atTop) {f : Space → ℝ} (hsp : OffOriginLimit g R f) (x : Space) :
    f (-x) = f x := by
  by_cases hx : x=0
  · simp [hx]
  let q (n : ℕ) := gridIndex (R n) x
  have hq : Tendsto (fun n => scaledSite (R n) (q n)) atTop (𝓝 x) :=
    gridIndex_scaled_tendsto hR tendsto_const_nhds
  have hneg (r : ℕ) (a:Site) : scaledSite r (-a) = -scaledSite r a := by
    ext i
    change (((-(a i):ℤ):ℝ)/(r:ℝ)) = -((a i:ℝ)/(r:ℝ))
    simp only [Int.cast_neg,neg_div]
  have hgn (a:Site) : g (-a)=g a := by
    have he : signedPerm (Equiv.refl _) (fun _ => true) a = -a := rfl
    simpa only [he] using freeLimit_signedPerm hg (Equiv.refl _) (fun _ => true) a
  have hq' := hsp (-x) (neg_ne_zero.mpr hx) (fun n => -q n) (by simpa only [hneg] using hq.neg)
  exact tendsto_nhds_unique (by simpa only [hgn] using hq') (hsp x hx q hq)

theorem spatialShellInner_even {f : Space → ℝ} (he : ∀ x, f (-x)=f x) (x : Space) :
    spatialShellInner f (-x)=spatialShellInner f x := by simp only [spatialShellInner,ContDiffBump.neg,he]

theorem spatialShell_even {f : Space → ℝ} (he : ∀ x, f (-x)=f x) (j : ℕ) (x : Space) :
    spatialShell f j (-x)=spatialShell f j x := by simp only [spatialShell,smul_neg,spatialShellMother_even,he]

private theorem compact_weight_integrable {f : Space → ℝ} (hL : LocallyIntegrable f)
    (w : Space → ℝ) (hw : Continuous w) (hK : HasCompactSupport w) :
    Integrable (fun x => ((w x * f x : ℝ):ℂ)) := by
  suffices H : Integrable (fun x => w x * f x) by exact H.ofReal
  apply (integrableOn_iff_integrable_of_support_subset (s:=tsupport w) ?_).1
  · simpa only [mul_comm] using (hL.integrableOn_isCompact hK).mul_continuousOn hw.continuousOn hK
  · intro x hx
    apply subset_tsupport w
    intro hzero
    exact hx (by change w x * f x = 0; rw [hzero,zero_mul])

theorem spatialShellInner_integrable {f : Space → ℝ} (hL : LocallyIntegrable f) :
    Integrable (fun x => (spatialShellInner f x:ℂ)) :=
  compact_weight_integrable hL _ spatialShellBump.continuous spatialShellBump.hasCompactSupport

theorem spatialShell_integrable {f : Space → ℝ} (hL : LocallyIntegrable f) (j : ℕ) :
    Integrable (fun x => (spatialShell f j x:ℂ)) := by
  exact compact_weight_integrable hL (fun x => spatialShellMother (((2:ℝ)^j)⁻¹ • x))
    (spatialShellMother_smooth.continuous.comp (continuous_const_smul _))
    (spatialShellMother_compact.comp_smul (by positivity : ((2:ℝ)^j)⁻¹ ≠ 0))

private theorem integral_cutoff_limit {F : Space → ℂ} (hF : Integrable F) :
    Tendsto (fun N => ∫ x, (spatialShellWeight N x:ℂ)*F x) atTop (𝓝 (∫ x, F x)) := by
  have hc (n : ℕ) : Continuous (fun x => (spatialShellWeight n x:ℂ)) :=
    Complex.continuous_ofReal.comp (spatialShellBump.continuous.comp (continuous_const_smul ((2:ℝ)^n)⁻¹))
  apply tendsto_integral_of_dominated_convergence (fun x => ‖F x‖)
    (fun n => (hc n).aestronglyMeasurable.mul hF.aestronglyMeasurable) hF.norm
  · intro n
    apply ae_of_all
    intro x
    change ‖(spatialShellWeight n x:ℂ)*F x‖ ≤ ‖F x‖
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ spatialShellWeight n x from spatialShellBump.nonneg)]
    exact mul_le_of_le_one_left (norm_nonneg _) spatialShellBump.le_one
  · apply ae_of_all
    intro x
    apply Tendsto.congr' (f₁ := fun _ => F x) _ tendsto_const_nhds
    filter_upwards [spatialShellWeight_eventually x] with n hn
    simp [hn]

/-- Dyadic decomposition of the physical integral. In addition to the
inner and annular densities this retains the exact original atom. -/
theorem spatialShell_test_partition {μ : Measure Space} [IsLocallyFiniteMeasure μ]
    {f : Space → ℝ} (hL : LocallyIntegrable f) (hB : BoundedAwayFromOrigin f)
    (hf : Measurable f) (hn : ∀ x, 0 ≤ f x)
    (hμ : μ = μ {0} • Measure.dirac 0 + volume.withDensity (fun x => ENNReal.ofReal (f x)))
    (ψ : 𝓢(Space,ℂ)) :
    Integrable ψ μ ∧ Tendsto (fun N => ((μ {0}).toReal:ℂ)*ψ 0 +
      (∫ x, (spatialShellInner f x:ℂ)*ψ x) +
      ∑ j ∈ Finset.range N, ∫ x, (spatialShell f j x:ℂ)*ψ x) atTop (𝓝 (∫ x, ψ x ∂μ)) := by
  have hF := weighted_schwartz hL hB hf ψ
  have hfin : ∀ᵐ x ∂(volume:Measure Space), ENNReal.ofReal (f x) < ⊤ := .of_forall fun _ => ENNReal.ofReal_lt_top
  have hd : Integrable ψ (volume.withDensity (fun x => ENNReal.ofReal (f x))) := by
    apply (integrable_withDensity_iff_integrable_smul' hf.ennreal_ofReal hfin).2
    simpa only [ENNReal.toReal_ofReal (hn _),Complex.real_smul] using hF
  have ha : Integrable ψ (μ {0} • Measure.dirac (0:Space)) :=
    (integrable_dirac (by simp)).smul_measure measure_singleton_lt_top.ne
  have hv : (∫ x, ψ x ∂μ) = ((μ {0}).toReal:ℂ)*ψ 0 + ∫ x, (f x:ℂ)*ψ x := by
    conv_lhs => rw [hμ]
    rw [integral_add_measure ha hd,integral_smul_measure,integral_dirac,
      integral_withDensity_eq_integral_toReal_smul hf.ennreal_ofReal hfin]
    simp only [ENNReal.toReal_ofReal (hn _)]
    congr 1
  refine ⟨hμ ▸ ha.add_measure hd,?_⟩
  rw [hv]
  have h := (tendsto_const_nhds (x:=((μ {0}).toReal:ℂ)*ψ 0)).add (integral_cutoff_limit hF)
  apply h.congr
  intro N
  rw [add_assoc]
  congr 1
  have hi := (spatialShellInner_integrable hL).mul_bdd ψ.continuous.aestronglyMeasurable
    (.of_forall (ψ.norm_le_seminorm ℝ))
  have hs j := (spatialShell_integrable hL j).mul_bdd ψ.continuous.aestronglyMeasurable
    (.of_forall (ψ.norm_le_seminorm ℝ))
  rw [←integral_finset_sum _ (fun j _ => hs j),←integral_add hi (integrable_finset_sum _ (fun j _ => hs j))]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  have ht := congrArg (fun u : ℝ => (u:ℂ)*ψ x) (spatialShell_telescope N x f)
  simpa only [Complex.ofReal_add,Complex.ofReal_sum,Complex.ofReal_mul,add_mul,Finset.sum_mul,mul_assoc]
    using ht.symm


end IsingScaling.Packet
end
end

/-! Source 60 · MathlibProbe.IsingTwoPointSpatialAssembly. -/
section
/-! Assemble the original-lattice rotation proof using only spatial data. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal FourierTransform SchwartzMap CompactlySupported
namespace IsingScaling
open IsingRotation FourierShell Packet

private theorem exists_fourierDensity_of_shells
    (μ : Measure Space) (c : ℝ) (u : Space → ℝ) (sh : ℕ → Space → ℝ) (A : ℝ)
    (hi : Integrable (fun x => (u x:ℂ))) (he : ∀ x, u (-x) = u x)
    (hs : SpatialShells (fun j x => (sh j x:ℂ)) A)
    (hse : ∀ j x, sh j (-x) = sh j x)
    (hμ : ∀ ψ : 𝓢(Space,ℂ), Tendsto (fun N => (c:ℂ)*ψ 0 + (∫ x, (u x:ℂ)*ψ x) +
       ∑ j ∈ Finset.range N, ∫ x, (sh j x:ℂ)*ψ x)
      atTop (𝓝 (∫ x, ψ x ∂μ))) :
    ∃ C : Space → ℝ, HasTwoPointFourierDensity μ C ∧ LocallyIntegrable C ∧
      ContinuousOn C {0}ᶜ ∧ BoundedAwayFromOrigin C := by
  let U (x : Space) : ℂ := u x
  let S : Space → ℂ := shellDensity (fun j x => (sh j x:ℂ))
  let D (p : Space) : ℂ := (c:ℂ) + 𝓕 U p + S p
  have hu : Continuous (𝓕 U) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ (E:=Space)).continuous₂ hi
  have hS : LocallyIntegrable S := hs.density_locallyIntegrable
  have h₁ : Continuous (fun p => (c:ℂ) + 𝓕 U p) := continuous_const.add hu
  have hD : LocallyIntegrable D := h₁.locallyIntegrable.add hS
  refine ⟨fun p => (D p).re, hasTwoPointFourierDensity_of_spatialShells μ c u sh A
    hi he hs hse hμ, fun x => Complex.reCLM.integrableAtFilter_comp (hD x),
    Complex.continuous_re.comp_continuousOn (h₁.continuousOn.add hs.continuousOn_density), ?_⟩
  intro ε hε
  refine ⟨‖(c:ℂ)‖ + (∫ x, ‖U x‖) + 6*A/ε^2, fun p hp => ?_⟩
  have hne : p ≠ 0 := norm_pos_iff.mp (hε.trans_le hp)
  calc
    ‖(D p).re‖ ≤ ‖D p‖ := Complex.abs_re_le_norm _
    _ ≤ ‖(c:ℂ)‖ + ‖𝓕 U p‖ + ‖S p‖ :=
      (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ ≤ _ := add_le_add
      (add_le_add_right (VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _) _)
      ((hs.density_bound hne).trans (div_le_div_of_nonneg_left
        (mul_nonneg (by norm_num) hs.nonneg) (sq_pos_of_pos hε) (by gcongr)))

/-- Same-sequence spatial version. Only the off-origin lattice limit and
the large-annulus estimates enter. Its continuity, integrability, contact,
Fourier density and directional spectral measures are derived. -/
theorem gibbs_rotation_of_spatial_shells {β : ℝ} {g : Site → ℝ}
    (hβ : 0 ≤ β) (hg : IsFreeTwoPoint β g) {R : ℕ → ℕ} (hR : Tendsto R atTop atTop)
    {μ : Measure Space} [IsLocallyFiniteMeasure μ]
    (hv : ∀ ψ : C_c(Space,ℝ), Tendsto (fun j => ∫ x, ψ x ∂twoPointMeasure g (R j))
        atTop (𝓝 (∫ x, ψ x ∂μ)))
    {f : Space → ℝ} (hsp : OffOriginLimit g R f)
    (u : Space → ℝ) (sh : ℕ → Space → ℝ) (A : ℝ)
    (hi : Integrable (fun x => (u x:ℂ))) (he : ∀ x, u (-x) = u x)
    (hs : SpatialShells (fun j x => (sh j x:ℂ)) A) (hse : ∀ j x, sh j (-x) = sh j x)
    (hpart : ∀ ψ : 𝓢(Space,ℂ), Tendsto (fun N => ((μ {0}).toReal:ℂ)*ψ 0 +
       (∫ x, (u x:ℂ)*ψ x) + ∑ j ∈ Finset.range N, ∫ x, (sh j x:ℂ)*ψ x)
      atTop (𝓝 (∫ x, ψ x ∂μ))) :
    ∀ O : Space ≃ₗᵢ[ℝ] Space, μ.map O = μ ∧ ∀ x ≠ 0, f (O x) = f x := by
  obtain ⟨gn,gχ⟩ := hg.positive_cube_mass hβ
  have hχ (j : ℕ) := gχ (R j)
  have ht : IsTwoPointTangent β μ := ⟨g, R, hg, gn, hχ, hR, hv⟩
  let F (x : Space) := max (f x) 0
  have hpos (x : Space) (hx : x ≠ 0) : F x = f x :=
    max_eq_left (OffOriginLimit.nonneg_of_free hg hβ hR hsp x hx)
  have hspF : OffOriginLimit g R F := fun x hx q hq => hpos x hx ▸ hsp x hx q hq
  have hcnt := hspF.continuousOn hR
  let c := (μ {0}).toNNReal
  have hμ := tangent_eq_contact_add_density gn hR hχ hspF hv
  have hce : (c:ℝ≥0∞) = μ {0} := ENNReal.coe_toNNReal measure_singleton_lt_top.ne
  rw [← hce] at hμ
  obtain ⟨C, hF, hL, hc, hB⟩ := exists_fourierDensity_of_shells μ (μ {0}).toReal
    u sh A hi he hs hse hpart
  have hall := tangent_rotation_of_gibbs_spatial_limit ht hβ hg hR hcnt hspF
    (offOrigin_locallyIntegrable gn hR hχ hcnt hspF)
    (OffOriginLimit.boundedAwayFromOrigin_of_free hg hβ hR hspF) (fun _ => le_max_right _ _)
    c hμ hF hL hc hB
  intro O
  obtain ⟨hmap, hrot⟩ := hall O
  refine ⟨hmap, fun x hx => ?_⟩
  simpa only [hpos x hx, hpos (O x) ((map_ne_zero_iff O O.injective).2 hx)] using hrot x hx

/-- At bounded spatial amplitude the inverse-cube Fourier majorant is
tested only after removal of the value at zero frequency. -/
theorem exists_puncturedFourierDensity_of_volume_shells
    (μ : Measure Space) (c : ℝ) (u : Space → ℝ) (sh : ℕ → Space → ℝ) {A : ℝ}
    (hi : Integrable (fun x => (u x:ℂ))) (he : ∀ x, u (-x) = u x)
    (hs : VolumeShellBounds (fun j x => (sh j x:ℂ)) A)
    (hse : ∀ j x, sh j (-x) = sh j x)
    (hpart : ∀ q : 𝓢(Space,ℂ), Tendsto (fun N => (c:ℂ)*q 0 + (∫ x, (u x:ℂ)*q x) +
       ∑ j ∈ Finset.range N, ∫ x, (sh j x:ℂ)*q x) atTop (𝓝 (∫ x, q x ∂μ))) :
    ∃ C : Space → ℝ, HasPuncturedFourierDensity μ C ∧ ContinuousOn C {0}ᶜ ∧
      BoundedAwayFromOrigin C := by
  let U (x : Space) : ℂ := u x
  let S := shellDensity (fun j x => (sh j x:ℂ))
  let D (p : Space) : ℂ := (c:ℂ) + 𝓕 U p + S p
  have hu : Continuous (𝓕 U) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ (E:=Space)).continuous₂ hi
  have hsC : ContinuousOn S {0}ᶜ := hs.continuousOff
  have hbS (p : Space) (hp : p ≠ 0) : ‖S p‖ ≤ 10*A/‖p‖^3 :=
    (norm_tsum_le_tsum_norm (hs.summable_norm hp)).trans (hs.absolute_bound hp)
  refine ⟨fun p => (D p).re, ?_, Complex.continuous_re.comp_continuousOn
    ((continuous_const.add hu).continuousOn.add hsC), ?_⟩
  · intro φ hφ
    apply fourier_test_of_even_partition μ c u sh hi he hse hpart φ _ (hs.tested hφ)
    apply (inverse_cube_test_integrable (10*A) (mul_nonneg (by norm_num) hs.nonneg) φ hφ).mono'
      ((measurable_of_continuousOn_compl_singleton 0 hsC).aestronglyMeasurable.mul
        φ.continuous.aestronglyMeasurable)
    filter_upwards [volume.ae_ne (0:Space)] with p hp
    change ‖S p*φ p‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hbS p hp) (norm_nonneg _)
  · intro ε hε
    refine ⟨‖(c:ℂ)‖ + (∫ x, ‖U x‖) + 10*A/ε^3, fun p hp => ?_⟩
    have hne : p ≠ 0 := norm_pos_iff.mp (hε.trans_le hp)
    calc
      ‖(D p).re‖ ≤ ‖D p‖ := Complex.abs_re_le_norm _
      _ ≤ ‖(c:ℂ)‖ + ‖𝓕 U p‖ + ‖S p‖ :=
        (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      _ ≤ _ := add_le_add
        (add_le_add_right (VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _) _)
        ((hbS p hne).trans (div_le_div_of_nonneg_left
          (mul_nonneg (by norm_num) hs.nonneg) (pow_pos hε 3) (by gcongr)))

/-- For the concrete mother shell of a Gibbs tangent, only two numerical
Fourier bounds per shell are needed. All input measures and spatial
profiles in the packet laws are those of this same subsequence. -/
theorem gibbs_rotation_of_volume_annuli {β : ℝ} {μ : Measure Space}
    [IsLocallyFiniteMeasure μ] (ht : IsTwoPointTangent β μ)
    {g : Site → ℝ} (hβ : 0 ≤ β) (hg : IsFreeTwoPoint β g)
    {R : ℕ → ℕ} (hR : Tendsto R atTop atTop) {f : Space → ℝ} (hsp : OffOriginLimit g R f)
    (hf : ContinuousOn f {0}ᶜ) (hL : LocallyIntegrable f) (hB : BoundedAwayFromOrigin f)
    (hn : ∀ x, 0 ≤ f x)
    (hμ : μ = μ {0} • Measure.dirac 0 + volume.withDensity (fun x => ENNReal.ofReal (f x)))
    {A : ℝ} (hs : VolumeShellBounds (fun j x => (spatialShell f j x:ℂ)) A) :
    ∀ O : Space ≃ₗᵢ[ℝ] Space, μ.map O = μ ∧
      ∀ c : ℝ≥0∞, c ≠ ⊤ → ∀ F : Space → ℝ≥0∞, Measurable F → ContinuousOn F {0}ᶜ →
        μ = c • Measure.dirac 0 + volume.withDensity F → ∀ x ≠ 0, F (O x) = F x := by
  have hp := spatialShell_test_partition hL hB (measurable_of_continuousOn_compl_singleton 0 hf)
    hn hμ
  have he := hsp.even hg hR
  obtain ⟨C,hF,hcont,hbound⟩ := exists_puncturedFourierDensity_of_volume_shells μ
    (μ {0}).toReal (spatialShellInner f) (spatialShell f) (spatialShellInner_integrable hL)
    (spatialShellInner_even he) hs (spatialShell_even he) (fun ψ => (hp ψ).2)
  let c := (μ {0}).toNNReal
  have hce : (c:ℝ≥0∞) = μ {0} := ENNReal.coe_toNNReal measure_singleton_lt_top.ne
  rw [← hce] at hμ
  have hspec : HasPhysicalPacketProfiles C :=
    physical_spectralSlice_profile hβ hg hR hf hsp hL hB hn c hμ hF hcont hbound
  exact tangent_rotation_of_punctured_physical_profiles ht hF hcont hbound (fun ψ => (hp ψ).1) hspec

end IsingScaling
end
end

/-! Source 61 · MathlibProbe.IsingMacroscopicDifferences. -/
section
/-! Forward differences of the actual spatial tangent in positive-time charts.
A polarized pair uses the sum of the diagonal spectra to bound either sign of
its mixed numerator. For a general cubic kernel the result bounds the
mixed increment by (2 j h / t)^j times the same profile on the normal
at time t/2. Thus a bound off the origin is sufficient on any buffered
cone. Every packet used here has the same kernel, scale sequence and
susceptibility normalization as the spatial limit. -/
noncomputable section
open MeasureTheory Filter Finset Set
open scoped Topology NNReal
namespace IsingScaling.Packet

private def specFactor (t h : ℝ) (j : ℕ) (E : ℝ≥0) :=
  Real.exp (-t*(E:ℝ))*(1-Real.exp (-h*(E:ℝ)))^j

private lemma one_sub_exp_mem {h : ℝ} (hh : 0≤h) (E : ℝ≥0) :
    0≤1-Real.exp (-h*(E:ℝ)) ∧ 1-Real.exp (-h*(E:ℝ))≤1 := by
  refine ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) E.2)),
    sub_le_self _ (Real.exp_pos _).le⟩

private lemma specFactor_nonneg {h : ℝ} (hh : 0≤h) (t : ℝ) (j : ℕ) (E : ℝ≥0) :
    0≤specFactor t h j E := mul_nonneg (Real.exp_pos _).le (pow_nonneg (one_sub_exp_mem hh E).1 _)

private lemma integrable_specFactor {ρ : Measure ℝ≥0} {h t : ℝ} (hh : 0≤h) (j : ℕ)
    (H : Integrable (fun E : ℝ≥0 => Real.exp (-t*(E:ℝ))) ρ) :
    Integrable (specFactor t h j) ρ := by
  apply H.mono' (by unfold specFactor; fun_prop)
  exact Eventually.of_forall fun E => by
    rw [Real.norm_eq_abs,abs_of_nonneg (specFactor_nonneg hh t j E)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le
      (pow_le_one₀ (one_sub_exp_mem hh E).1 (one_sub_exp_mem hh E).2)

/-- All orders of the finite increment identify the untruncated tilted
energy integral; only strictly positive-time tilts need be finite. -/
private theorem diff_rep {F : ℝ→ℝ} {ρ : Measure ℝ≥0}
    (H : ∀ t : ℝ, 0<t → Integrable (fun E : ℝ≥0 => Real.exp (-t*(E:ℝ))) ρ ∧
      (∫ E : ℝ≥0, Real.exp (-t*(E:ℝ)) ∂ρ) = F t)
    {t h : ℝ} (ht : 0<t) (hh : 0≤h) (j m : ℕ) :
    (diff^[j]) (fun n : ℕ => F (t+n*h)) m =
      ∫ E, specFactor (t+m*h) h j E ∂ρ := by
  induction j generalizing m with
  | zero => simpa [specFactor] using (H (t+m*h) (by positivity)).2.symm
  | succ j ih =>
    rw [Function.iterate_succ_apply',diff,ih,ih,←integral_sub
      (integrable_specFactor hh j (H _ (by positivity)).1)
      (integrable_specFactor hh j (H _ (by positivity)).1)]
    apply integral_congr_ae
    exact Eventually.of_forall fun E => by
      dsimp only [specFactor]
      rw [show -(t+((m+1:ℕ):ℝ)*h)*(E:ℝ) = -(t+(m:ℝ)*h)*E+(-h*E) by push_cast; ring,
        Real.exp_add,pow_succ]
      ring

private lemma specFactor_upper (j : ℕ) {t h : ℝ} (ht : 0<t) (hh : 0≤h)
    (E : ℝ≥0) : specFactor t h j E ≤ (2*(j:ℝ)*h/t)^j * Real.exp (-(t/2)*(E:ℝ)) := by
  by_cases hz : j=0
  · subst j
    simp only [specFactor,pow_zero,mul_one,one_mul,Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_right (by linarith) E.2
  have hj : 0<j := Nat.pos_of_ne_zero hz
  let a := t/(2*(j:ℝ))
  have hjr : 0<(j:ℝ) := by exact_mod_cast hj
  have ha : 0<a := by dsimp [a]; positivity
  have h₁ : 1-Real.exp (-h*(E:ℝ)) ≤ h*E := by linarith [Real.add_one_le_exp (-h*(E:ℝ))]
  have h₂ : (a*(E:ℝ))*Real.exp (-(a*(E:ℝ))) ≤ 1 :=
    (Real.mul_exp_neg_le_exp_neg_one _).trans (Real.exp_le_one_iff.mpr (by norm_num))
  have h₃ : (1-Real.exp (-h*(E:ℝ))) * Real.exp (-(a*(E:ℝ))) ≤ 2*(j:ℝ)*h/t := by
    calc
      _ ≤ (h/a) * ((a*(E:ℝ))*Real.exp (-(a*(E:ℝ)))) := by
        rw [show (h/a) * ((a*(E:ℝ))*Real.exp (-(a*(E:ℝ)))) =
          (h*(E:ℝ))*Real.exp (-(a*(E:ℝ))) by field_simp]
        exact mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le
      _ ≤ h/a := mul_le_of_le_one_right (div_nonneg hh ha.le) h₂
      _ = _ := by dsimp [a]; field_simp
  have h₄ := pow_le_pow_left₀ (mul_nonneg (one_sub_exp_mem hh E).1 (Real.exp_pos _).le) h₃ j
  have H := mul_le_mul_of_nonneg_right h₄ (Real.exp_pos (-(t/2)*(E:ℝ))).le
  apply le_trans (b := ((1-Real.exp (-h*(E:ℝ))) * Real.exp (-(a*(E:ℝ))))^j * Real.exp (-(t/2)*E)) _ H
  apply le_of_eq
  unfold specFactor
  rw [mul_pow,←Real.exp_nat_mul,mul_assoc,←Real.exp_add]
  rw [show (j:ℝ)* -(a*(E:ℝ)) + -(t/2)*E = -t*E by dsimp [a]; field_simp; ring]
  ring

private lemma diff_linear₂ (A B : ℝ) (f g : ℕ→ℝ) (j : ℕ) :
    (diff^[j]) (fun n=> A*f n+B*g n) = fun n=>A*(diff^[j]) f n+B*(diff^[j]) g n := by
  induction j with
  | zero => rfl
  | succ j ih => funext n; simp only [Function.iterate_succ_apply',ih,diff]; ring

theorem OffOriginLimit.normal_difference_of_source {g : Site → ℝ}
    {R : ℕ → ℕ} {delay : ℕ} (src : NormalizedPacketSource g R delay) (hR : Tendsto R atTop atTop) {f : Space → ℝ}
    (hf : ContinuousOn f {0}ᶜ) (hsp : OffOriginLimit g R f) (d : Bool) {t h : ℝ}
    (ht : 0<t) (hh : 0≤h) (x y : ℝ) (j : ℕ) :
    |(diff^[j]) (fun n : ℕ => f (packetVector d (t+n*h) x y)) 0| ≤
      (2*(j:ℝ)*h/t)^j * f (packetVector d (t/2) 0 0) := by
  let S (u : ℝ) := f (packetVector d u 0 0)
  let F (u : ℝ) := f (packetVector d u x y)
  let s (n : ℕ) := S (t+n*h)
  let v (n : ℕ) := F (t+n*h)
  have quad (b : ℝ) : 0≤ (1+b*b)*(diff^[j]) s 0+(2*b)*(diff^[j]) v 0 := by
    let c : Fin 2 → ℝ := ![1,b]
    let X : Fin 2 → ℝ := ![x,0]
    let Y : Fin 2 → ℝ := ![y,0]
    obtain ⟨ρ,H⟩ := finiteTimePacket_laplace_of_moments src.moments src.cube_pos hR hf hsp d c X Y
    have hs (u : ℝ) (hu : 0<u) : finiteTimePacket f d c X Y u = (1+b*b)*S u+(2*b)*F u := by
      have hswap := packet_transverse_swap_of_cubic src.cubic hR hsp d hu x 0 y 0
      simp only [sub_zero,zero_sub] at hswap
      simp only [finiteTimePacket,Fin.sum_univ_two,c,X,Y,Matrix.cons_val_zero,Matrix.cons_val_one,
        sub_self,sub_zero,zero_sub,one_mul,mul_one,S,F]
      rw [←hswap]; ring
    have hseq : (fun n : ℕ => finiteTimePacket f d c X Y (t+n*h)) =
        fun n => (1+b*b)*s n+(2*b)*v n := funext fun n=> hs _ (by positivity)
    have hr := diff_rep H ht hh j 0
    rw [hseq,diff_linear₂] at hr
    change (1+b*b)*(diff^[j]) s 0+(2*b)*(diff^[j]) v 0 = _ at hr
    rw [hr]
    exact integral_nonneg fun E => specFactor_nonneg hh _ _ E
  have hp := quad 1
  have hm := quad (-1)
  have hb : |(diff^[j]) v 0| ≤ (diff^[j]) s 0 := abs_le.mpr ⟨by linarith,by linarith⟩
  obtain ⟨ρ,H'⟩ := finiteTimePacket_laplace_of_moments src.moments src.cube_pos hR hf hsp d (fun _ : Unit => (1:ℝ))
    (fun _=>0) (fun _=>0)
  have H (u : ℝ) (hu : 0<u) : Integrable (fun E : ℝ≥0 => Real.exp (-u*(E:ℝ))) ρ ∧
      (∫ E : ℝ≥0, Real.exp (-u*(E:ℝ)) ∂ρ) = S u := by
    simpa [finiteTimePacket,S] using H' u hu
  have hrepr := diff_rep H ht hh j 0
  change (diff^[j]) s 0 = _ at hrepr
  simp only [Nat.cast_zero,zero_mul,add_zero] at hrepr
  have hint := integral_mono (integrable_specFactor hh j (H t ht).1)
    ((H (t/2) (by positivity)).1.const_mul ((2*(j:ℝ)*h/t)^j)) (specFactor_upper j ht hh)
  rw [integral_const_mul,(H _ (half_pos ht)).2] at hint
  exact hb.trans (hrepr.le.trans hint)

theorem OffOriginLimit.normal_difference {β g} (hg : IsFreeTwoPoint β g) (hβ : 0≤β)
    {R : ℕ → ℕ} (hR : Tendsto R atTop atTop) {f : Space → ℝ}
    (hf : ContinuousOn f {0}ᶜ) (hsp : OffOriginLimit g R f) (d : Bool) {t h : ℝ}
    (ht : 0<t) (hh : 0≤h) (x y : ℝ) (j : ℕ) :
    |(diff^[j]) (fun n : ℕ => f (packetVector d (t+n*h) x y)) 0| ≤
      1728*(2*(j:ℝ)*h/t)^j/(min t 1)^3 := by
  let S (u : ℝ) := f (packetVector d u 0 0)
  have H := hsp.normal_difference_of_source (normalizedPacketSource_of_free hβ hg R) hR hf d ht hh x y j
  have hpoint := hsp.coordinate_density hg hβ hR (packetVector d (t/2) 0 0)
    (packetVector_ne d (half_pos ht) 0 0) 0
  have hval : (packetVector d (t/2) 0 0) 0 = t := by
    cases d <;> change _ = t <;> simp [packetVector,IsingRotation.xyz] <;> ring
  rw [hval,abs_of_pos ht] at hpoint
  have hpos : 0< min t 1 := lt_min ht zero_lt_one
  have HH := (le_div_iff₀ (pow_pos hpos 3)).mpr (show S (t/2)*(min t 1)^3≤1728 by
    simpa only [S,mul_comm] using hpoint)
  calc
    _ ≤ (2*(j:ℝ)*h/t)^j * S (t/2) := H
    _ ≤ (2*(j:ℝ)*h/t)^j * (1728/(min t 1)^3) := mul_le_mul_of_nonneg_left HH (by positivity)
    _ = _ := by ring

/-- Normal vectors use the physical lattice coordinates, so the face
diagonal has length √2. -/
def latticeNormal (d : Bool) : Space := IsingRotation.xyz 1 (if d then -1 else 0) 0

def chartTime (d : Bool) (z : Space) : ℝ := if d then (z 0-z 1)/4 else z 0/2

private lemma chart_line (d : Bool) (z : Space) (a : ℝ) :
    packetVector d (chartTime d z+a/2) (if d then (z 0+z 1)/2 else z 1) (z 2) =
      z+a • latticeNormal d := by
  ext i
  cases d <;> fin_cases i <;>
    simp [packetVector,chartTime,latticeNormal,IsingRotation.xyz] <;> ring

private lemma chart_inner (d : Bool) (z : Space) :
    inner ℝ (latticeNormal d) z = (if d then 4 else 2)*chartTime d z := by
  erw [EuclideanSpace.inner_eq_star_dotProduct]
  unfold dotProduct
  cases d <;> simp [Fin.sum_univ_three,chartTime,latticeNormal,IsingRotation.xyz] <;> ring

theorem OffOriginLimit.cubic_profile_of_cubic {g : Site → ℝ} (hcub : CubicKernel g)
    {R : ℕ → ℕ} (hR : Tendsto R atTop atTop) {f : Space → ℝ}
    (hsp : OffOriginLimit g R f) (p : Equiv.Perm (Fin 3)) (s : Fin 3→Bool) (z : Space) :
    f (cubicMotion p s z) = f z := by
  by_cases hz : z=0
  · simp [hz]
  let T := cubicMotion p s
  let q (n : ℕ) := gridIndex (R n) z
  have hq := gridIndex_scaled_tendsto (v := fun _ => z) hR tendsto_const_nhds
  have hq' := T.continuous.continuousAt.tendsto.comp hq
  have hs' : Tendsto (fun n => scaledSite (R n) (signedPerm p s (q n))) atTop (𝓝 (T z)) := by
    simpa only [Function.comp_def,T,cubicMotion_scaledSite,q] using hq'
  apply tendsto_nhds_unique (hsp (T z) (fun hzero => hz (T.injective (hzero.trans T.map_zero.symm))) _ hs')
  exact (hsp z hz q hq).congr' (Eventually.of_forall fun n =>
    congrArg (fun v : ℝ => normalization g (R n) * v) (hcub p s (q n)).symm)

theorem OffOriginLimit.cubic_profile {β g} (hg : IsFreeTwoPoint β g)
    {R : ℕ → ℕ} (hR : Tendsto R atTop atTop) {f : Space → ℝ}
    (hsp : OffOriginLimit g R f) (p : Equiv.Perm (Fin 3)) (s : Fin 3→Bool) (z : Space) :
    f (cubicMotion p s z) = f z :=
  hsp.cubic_profile_of_cubic (freeLimit_signedPerm hg) hR p s z

/-- In a signed cubic chart, the source buffer is the single lower bound
on the scalar product with the physical normal. Its transverse coordinate
is unrestricted; the forward step can have any nonnegative size. -/
theorem OffOriginLimit.cone_difference_of_source {g : Site → ℝ}
    {R : ℕ → ℕ} {delay : ℕ} (src : NormalizedPacketSource g R delay) (hR : Tendsto R atTop atTop) {f : Space → ℝ}
    (hf : ContinuousOn f {0}ᶜ) (hsp : OffOriginLimit g R f)
    (p : Equiv.Perm (Fin 3)) (s : Fin 3→Bool) (d : Bool) (x : Space) {L δ h : ℝ}
    (hL : 1≤L) (hδ : 0<δ) (hh : 0≤h)
    (hbuf : δ*L ≤ inner ℝ ((cubicMotion p s).symm (latticeNormal d)) x)
    (j : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hself : ∀ u : ℝ, δ/4 ≤ u → f (packetVector d (u/2) 0 0) ≤ B) :
    |(diff^[j]) (fun n : ℕ => f (x+((n:ℝ)*h) • (cubicMotion p s).symm (latticeNormal d))) 0| ≤
      (B*(4*(j:ℝ)/δ)^j)*(h/L)^j := by
  let T := cubicMotion p s
  let z := T x
  let t := chartTime d z
  have hI : inner ℝ (T.symm (latticeNormal d)) x = inner ℝ (latticeNormal d) z :=
    T.symm.inner_map_eq_flip _ _
  rw [hI,chart_inner] at hbuf
  have htL : δ*L/4 ≤ t := by
    change δ*L ≤ (if d then (4:ℝ) else 2)*t at hbuf
    have hδL : 0<δ*L := mul_pos hδ (by linarith)
    cases d <;> simp only [Bool.false_eq_true,↓reduceIte] at hbuf <;> linarith
  have ht : 0<t := (by positivity : 0<δ*L/4).trans_le htL
  have ht0 : δ/4≤t := by nlinarith only [htL,mul_le_mul_of_nonneg_left hL hδ.le]
  let X := if d then (z 0+z 1)/2 else z 1
  have H := hsp.normal_difference_of_source src hR hf d ht (show 0≤h/2 by positivity) X (z 2) j
  have he (n : ℕ) : t + (n:ℝ)*(h/2) = chartTime d z + ((n:ℝ)*h)/2 := by dsimp [t]; ring
  have hv (n : ℕ) : f (packetVector d (t+n*(h/2)) X (z 2)) =
      f (x+((n:ℝ)*h) • T.symm (latticeNormal d)) := by
    rw [he,show X=(if d then (z 0+z 1)/2 else z 1) from rfl,chart_line]
    convert hsp.cubic_profile_of_cubic src.cubic hR p s (x+((n:ℝ)*h) • T.symm (latticeNormal d)) using 1
    congr 1
    simp [z,T]
  simp_rw [hv] at H
  change |(diff^[j]) (fun n : ℕ => f (x+((n:ℝ)*h) • T.symm (latticeNormal d))) 0| ≤ _
  have hL' : 0<L := by linarith
  have h₁ : 2*(j:ℝ)*(h/2)/t ≤ (4*(j:ℝ)/δ)*(h/L) := by
    rw [div_le_iff₀ ht]
    field_simp [hδ.ne',hL'.ne']
    nlinarith only [mul_le_mul_of_nonneg_right htL (show 0≤4*(j:ℝ)*h by positivity)]
  calc
    _ ≤ (2*(j:ℝ)*(h/2)/t)^j * f (packetVector d (t/2) 0 0) := H
    _ ≤ (2*(j:ℝ)*(h/2)/t)^j * B := mul_le_mul_of_nonneg_left (hself t ht0) (by positivity)
    _ ≤ ((4*(j:ℝ)/δ)*(h/L))^j * B :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h₁ j) hB
    _ = _ := by rw [mul_pow]; ring

theorem OffOriginLimit.cone_difference {β g} (hg : IsFreeTwoPoint β g) (hβ : 0≤β)
    {R : ℕ → ℕ} (hR : Tendsto R atTop atTop) {f : Space → ℝ}
    (hf : ContinuousOn f {0}ᶜ) (hsp : OffOriginLimit g R f)
    (p : Equiv.Perm (Fin 3)) (s : Fin 3→Bool) (d : Bool) (x : Space) {L δ h : ℝ}
    (hL : 1≤L) (hδ : 0<δ) (hh : 0≤h)
    (hbuf : δ*L ≤ inner ℝ ((cubicMotion p s).symm (latticeNormal d)) x)
    (j : ℕ) :
    |(diff^[j]) (fun n : ℕ => f (x+((n:ℝ)*h) • (cubicMotion p s).symm (latticeNormal d))) 0| ≤
      (1728*(4*(j:ℝ)/δ)^j/(min (δ/4) 1)^3)*(h/L)^j := by
  let B := 1728/(min (δ/4) 1)^3
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hself (u : ℝ) (hu : δ/4 ≤ u) : f (packetVector d (u/2) 0 0) ≤ B := by
    have hu' : 0 < u := lt_of_lt_of_le (by positivity : 0<δ/4) hu
    have hp := hsp.coordinate_density hg hβ hR (packetVector d (u/2) 0 0)
      (packetVector_ne d (half_pos hu') 0 0) 0
    have hv : (packetVector d (u/2) 0 0) 0 = u := by
      cases d <;> simp [packetVector,IsingRotation.xyz] <;> ring
    rw [hv,abs_of_pos hu'] at hp
    apply (le_div_iff₀ (pow_pos (lt_min (by positivity) zero_lt_one) 3)).mpr
    have hnn := hsp.nonneg_of_free hg hβ hR _ (packetVector_ne d (half_pos hu') 0 0)
    calc
      _ ≤ f (packetVector d (u/2) 0 0)*(min u 1)^3 := by
        apply mul_le_mul_of_nonneg_left _ hnn
        exact pow_le_pow_left₀ (le_min (by positivity) zero_le_one) (min_le_min_right 1 hu) 3
      _ ≤ _ := by simpa only [mul_comm] using hp
  have H := hsp.cone_difference_of_source (normalizedPacketSource_of_free hβ hg R)
    hR hf p s d x hL hδ hh hbuf j hB hself
  dsimp only [B] at H
  convert H using 1
  ring

/-- The three positive normals of one cubic shell chart. -/
private theorem exists_normal_chart (p : Equiv.Perm (Fin 3)) (s : Fin 3→Bool)
    (i : Fin 3) (v : Space) (hv : v = (cubicMotion p s).symm
      (![IsingRotation.xyz 1 0 0,IsingRotation.xyz 1 (-1) 0,IsingRotation.xyz 1 0 (-1)] i)) :
    ∃ (q : Equiv.Perm (Fin 3)) (s' : Fin 3 → Bool) (d : Bool),
      v = (cubicMotion q s').symm (latticeNormal d) := by
    fin_cases i
    · exact ⟨p,s,false,hv⟩
    · exact ⟨p,s,true,hv⟩
    · let e : Equiv.Perm (Fin 3) := Equiv.swap 1 2
      let q := e.trans p
      let s' : Fin 3 → Bool := fun i => s (e i)
      refine ⟨q,s',true,?_⟩
      let T := cubicMotion p s
      let U := cubicMotion q s'
      let z := IsingRotation.xyz 1 0 (-1)
      change v = T.symm z at hv
      change v = U.symm (latticeNormal true)
      apply U.injective
      rw [LinearIsometryEquiv.apply_symm_apply,hv]
      have he (w : Space) (i : Fin 3) : U w i = T w (e i) := rfl
      ext i
      rw [he,LinearIsometryEquiv.apply_symm_apply]
      fin_cases i <;> rfl

theorem OffOriginLimit.three_cone_differences_of_source {g : Site → ℝ}
    {R : ℕ → ℕ} {delay : ℕ} (src : NormalizedPacketSource g R delay) (hR : Tendsto R atTop atTop) {f : Space → ℝ}
    (hf : ContinuousOn f {0}ᶜ) (hsp : OffOriginLimit g R f)
    (p : Equiv.Perm (Fin 3)) (s : Fin 3→Bool) (i : Fin 3) (x : Space) {L δ h : ℝ}
    (hL : 1≤L) (hδ : 0<δ) (hh : 0≤h)
    (v : Space) (hv : v = (cubicMotion p s).symm
      (![IsingRotation.xyz 1 0 0,IsingRotation.xyz 1 (-1) 0,IsingRotation.xyz 1 0 (-1)] i))
    (hbuf : δ*L ≤ inner ℝ v x) (j : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hself : ∀ d : Bool, ∀ u : ℝ, δ/4 ≤ u → f (packetVector d (u/2) 0 0) ≤ B) :
    |(diff^[j]) (fun n : ℕ => f (x+((n:ℝ)*h) • v)) 0| ≤
      (B*(4*(j:ℝ)/δ)^j)*(h/L)^j := by
  obtain ⟨q,s',d,hd⟩ := exists_normal_chart p s i v hv
  rw [hd] at hbuf ⊢
  exact hsp.cone_difference_of_source src hR hf q s' d x hL hδ hh hbuf j hB (hself d)

theorem OffOriginLimit.three_cone_differences {β g} (hg : IsFreeTwoPoint β g) (hβ : 0≤β)
    {R : ℕ → ℕ} (hR : Tendsto R atTop atTop) {f : Space → ℝ}
    (hf : ContinuousOn f {0}ᶜ) (hsp : OffOriginLimit g R f)
    (p : Equiv.Perm (Fin 3)) (s : Fin 3→Bool) (i : Fin 3) (x : Space) {L δ h : ℝ}
    (hL : 1≤L) (hδ : 0<δ) (hh : 0≤h)
    (v : Space) (hv : v = (cubicMotion p s).symm
      (![IsingRotation.xyz 1 0 0,IsingRotation.xyz 1 (-1) 0,IsingRotation.xyz 1 0 (-1)] i))
    (hbuf : δ*L ≤ inner ℝ v x) (j : ℕ) :
    |(diff^[j]) (fun n : ℕ => f (x+((n:ℝ)*h) • v)) 0| ≤
      (1728*(4*(j:ℝ)/δ)^j/(min (δ/4) 1)^3)*(h/L)^j := by
  obtain ⟨q,s',d,hd⟩ := exists_normal_chart p s i v hv
  rw [hd] at hbuf ⊢
  exact hsp.cone_difference hg hβ hR hf q s' d x hL hδ hh hbuf j

end IsingScaling.Packet
end
end

/-! Source 62 · MathlibProbe.SpatialCutoffDifferences. -/
section
/-! Translation estimates for compact smooth cutoffs used on a spatial
annulus. The product formula keeps all intermediate evaluation sites. -/
noncomputable section
open MeasureTheory Set
open scoped Topology NNReal ContDiff
namespace IsingRotation.FourierShell
namespace Cutoff

def diff {F : Type*} [Sub F] (h : V) (f : V → F) (x : V) : F := f x - f (x+h)

private theorem smooth_iter {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : V → F} (hf : ContDiff ℝ ∞ f) (h : V) (k : ℕ) :
    ContDiff ℝ ∞ ((diff h)^[k] f) := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.sub (ih.comp (contDiff_id.add contDiff_const))

private theorem fderiv_iter {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : V → F} (hf : ContDiff ℝ ∞ f) (h : V) (k : ℕ) :
    fderiv ℝ ((diff h)^[k] f) = (diff h)^[k] (fderiv ℝ f) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    let g := (diff h)^[k] f
    have hd : Differentiable ℝ g := (smooth_iter hf h k).differentiable (by simp)
    funext x
    change fderiv ℝ (fun y => g y - g (y+h)) x = _
    rw [fderiv_fun_sub (hd x) ((differentiableAt_comp_add_right _).2 (hd (x+h))),
        fderiv_comp_add_right]
    change fderiv ℝ g x - fderiv ℝ g (x+h) = _
    simp only [g,ih,diff]

theorem smooth_difference_bound (k : ℕ) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : V → F) (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h x, ‖((diff h)^[k] f) x‖ ≤ C*‖h‖^k := by
  induction k generalizing F with
  | zero =>
    obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn hf.continuous.continuousOn
    refine ⟨max B 0, le_max_right .., fun h x => ?_⟩
    simp only [pow_zero,mul_one,Function.iterate_zero_apply]
    by_cases hx : x ∈ tsupport f
    · exact (hB x hx).trans (le_max_left ..)
    · simp [image_eq_zero_of_notMem_tsupport hx]
  | succ k ih =>
    obtain ⟨B,hB,hBd⟩ := ih (fderiv ℝ f) (hf.fderiv_right (by simp)) (hk.fderiv (𝕜:=ℝ))
    refine ⟨B,hB,fun h x => ?_⟩
    let g := (diff h)^[k] f
    let L : ℝ≥0 := ⟨B*‖h‖^k, by positivity⟩
    have hL : LipschitzWith L g := by
      apply lipschitzWith_of_nnnorm_fderiv_le ((smooth_iter hf h k).differentiable (by simp))
      intro z
      change ‖fderiv ℝ ((diff h)^[k] f) z‖ ≤ B*‖h‖^k
      rw [fderiv_iter hf]; exact hBd h z
    rw [Function.iterate_succ_apply']
    change ‖g x-g (x+h)‖ ≤ _
    have hh := hL.dist_le_mul x (x+h)
    change dist (g x) (g (x+h)) ≤ (B*‖h‖^k)*dist x (x+h) at hh
    simpa only [dist_eq_norm, sub_add_cancel_left, norm_neg, pow_succ, mul_assoc] using hh

theorem fourth_product {K : Type*} [CommRing K] (h : V) (u v : V → K) (x : V) :
    ((diff h)^[4] (fun z => u z*v z)) x =
       ((diff h)^[4] u) x * v x +
       4*((diff h)^[3] u) (x+h) * (diff h v) x +
       6*((diff h)^[2] u) (x+(2:ℕ) • h) * ((diff h)^[2] v) x +
       4*(diff h u) (x+(3:ℕ) • h) * ((diff h)^[3] v) x +
       u (x+(4:ℕ) • h) * ((diff h)^[4] v) x := by
  norm_num [Function.iterate_succ_apply',diff, succ_nsmul, ← add_assoc]
  ring

theorem diff_scale (c : ℝ) (h : V) (u : V → ℝ) (k : ℕ) (x : V) :
    ((diff h)^[k] (fun z => u (c • z))) x = ((diff (c • h))^[k] u) (c • x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply',diff,ih,smul_add]

theorem diff_of_stencil_zero {F : Type*} [AddGroup F] (h : V) (k : ℕ) (u : V → F) (x : V)
    (hz : ∀ i ≤ k, u (x + i • h) = 0) : ((diff h)^[k] u) x = 0 := by
  induction k generalizing x with
  | zero => simpa using hz 0 (by omega)
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    change _ - _ = 0
    rw [ih x (fun i hi => hz i (by omega)), ih (x+h) (fun i hi => ?_), sub_self]
    simpa only [succ_nsmul,add_assoc,add_left_comm,add_comm] using hz (i+1) (by omega)

private lemma cutoff_uniform (γ : V → ℝ) (hs : ContDiff ℝ ∞ γ) (hk : HasCompactSupport γ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ k ≤ 4, ∀ w y, ‖((diff w)^[k] γ) y‖ ≤ A*‖w‖^k := by
  choose C hC h using fun k : ℕ => smooth_difference_bound k γ hs hk
  let A := ∑ k ∈ Finset.range 5, C k
  refine ⟨A, Finset.sum_nonneg (fun k _ => hC k), fun k hk w y => (h k w y).trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact Finset.single_le_sum (f:=C) (fun i _ => hC i) (Finset.mem_range.mpr (by omega))

private theorem product_estimate (u v : V → ℝ) (w x : V) {A B r : ℝ}
    (hA : 0≤A) (_hB : 0≤B) (hr : 0≤r)
    (hu : ∀ k ≤ 4, ∀ z, ‖((diff w)^[k] u) z‖ ≤ A*r^k)
    (hv : ∀ k ≤ 4, ‖((diff w)^[k] v) x‖ ≤ B*r^k) :
    ‖((diff w)^[4] (fun z => u z*v z)) x‖ ≤ (16*A*B)*r^4 := by
  let term (i : Fin 5) := (Nat.choose 4 i:ℝ) *
    ((diff w)^[4-i.val] u) (x+i.val • w) * ((diff w)^[i.val] v) x
  have he : ((diff w)^[4] (fun z => u z*v z)) x = ∑ i, term i := by
    rw [fourth_product]
    norm_num [term,Fin.sum_univ_succ,Nat.choose,Function.iterate_succ_apply']
    ring
  rw [he]
  calc
    _ ≤ ∑ i : Fin 5, ‖term i‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin 5, (Nat.choose 4 i:ℝ) * (A*r^(4-i.val)) * (B*r^i.val) := by
      apply Finset.sum_le_sum
      intro i _
      simp only [term,norm_mul, Real.norm_natCast]
      gcongr
      · exact hu _ (by omega) _
      · exact hv _ (by omega)
    _ = _ := by norm_num [Fin.sum_univ_succ,Nat.choose]; ring

/-- A compact piece supported on a positive cone permits the four-step
product bound even if its first evaluation site lies outside the support. -/
theorem localized_fourth (d : V) (hd : ‖d‖ ≤ 2) (γ f : V → ℝ)
    (hs : ContDiff ℝ ∞ γ) (hk : HasCompactSupport γ)
    (hγ : ∀ y ∈ tsupport γ, 1/4 ≤ inner ℝ d y ∧ ‖y‖ ≤ 5)
    {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ k ≤ 4, ∀ {L t : ℝ}, 1≤L → 0≤t → ∀ x, L/8 ≤ inner ℝ d x →
        ‖((diff (t • d))^[k] f) x‖ ≤ B*(t/L)^k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L t : ℝ}, 1≤L → 0≤t → t≤L/256 → ∀ x,
      let P := (diff (t • d))^[4] (fun z => γ (L⁻¹ • z)*f z)
      ‖P x‖ ≤ C*(t/L)^4 ∧ (6*L ≤ ‖x‖ → P x = 0) := by
  obtain ⟨A,hA,hcut⟩ := cutoff_uniform γ hs hk
  refine ⟨256*A*B,by positivity,?_⟩
  intro L t hL ht hsmall x
  have hL' : 0 < L := lt_of_lt_of_le zero_lt_one hL
  let w := t • d
  let U (z : V) := γ (L⁻¹ • z)
  change ‖((diff w)^[4] (fun z => U z * f z)) x‖ ≤ _ ∧ _
  by_cases hhit : ∃ i : ℕ, i≤4 ∧ L⁻¹ • (x+i • w) ∈ tsupport γ
  · obtain ⟨i,hi,hz⟩ := hhit
    obtain ⟨hproj,hrad⟩ := hγ _ hz
    have hi' : (i:ℝ) ≤ 4 := by exact_mod_cast hi
    have hw : ‖w‖ ≤ 2*t := by
      rw [show ‖w‖ = |t| * ‖d‖ from norm_smul t d,abs_of_nonneg ht,mul_comm]
      gcongr
    have hw' : ‖i • w‖ ≤ 8*t := by
      exact norm_nsmul_le.trans (by nlinarith [mul_le_mul hi' hw (norm_nonneg w) (by norm_num)])
    rw [real_inner_smul_right,inv_mul_eq_div,le_div_iff₀ hL'] at hproj
    rw [inner_add_right] at hproj
    have hcross : inner ℝ d (i • w) ≤ 16*t :=
      (real_inner_le_norm _ _).trans (by nlinarith [mul_le_mul hd hw' (norm_nonneg _) (by norm_num)])
    have hbuf : L/8 ≤ inner ℝ d x := by linarith
    have htr : 0 ≤ t/L := div_nonneg ht hL'.le
    have hU (k : ℕ) (h4 : k ≤ 4) (z : V) : ‖((diff w)^[k] U) z‖ ≤ A*(2*(t/L))^k := by
      rw [show ((diff w)^[k] U) z = _ from diff_scale L⁻¹ w γ k z]
      apply (hcut k h4 _ _).trans
      gcongr
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL'.le), inv_mul_eq_div]
      rw [← mul_div_assoc]; gcongr
    have hv (k : ℕ) (h4 : k≤4) : ‖((diff w)^[k] f) x‖ ≤ B*(2*(t/L))^k :=
      (hf k h4 hL ht x hbuf).trans (by gcongr; linarith)
    refine ⟨(product_estimate U f w x hA hB (by positivity) hU hv).trans_eq (by ring),?_⟩
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hL'.le),inv_mul_eq_div,div_le_iff₀ hL'] at hrad
    have hnx : ‖x‖ ≤ ‖x+i • w‖ + ‖i • w‖ := by simpa using norm_sub_le (x+i • w) (i • w)
    intro hx
    exfalso; linarith
  · push Not at hhit
    have hz := diff_of_stencil_zero w 4 (fun z => U z*f z) x (fun i hi => by
      simp [U,image_eq_zero_of_notMem_tsupport (hhit i hi)])
    exact ⟨hz ▸ (by simp [mul_nonneg (mul_nonneg (by positivity : 0 ≤ 256*A) hB) (by positivity : 0 ≤ (t/L)^4)]),
      fun _ => hz⟩

end Cutoff
end IsingRotation.FourierShell
end
end

/-! Source 63 · MathlibProbe.IsingShellCones. -/
section
/-! A finite smooth cover of spatial dyadic shells by triples of physical
normal directions. -/
noncomputable section
open MeasureTheory Filter Set
open scoped FourierTransform Real Topology ContDiff Manifold
namespace IsingScaling.ShellCone
open IsingRotation

abbrev Chart := Equiv.Perm (Fin 3) × (Fin 3 → Bool)
def frame (q : Chart) := cubicMotion q.1 q.2

def baseNormal : Fin 3 → Space := ![xyz 1 0 0,xyz 1 (-1) 0,xyz 1 0 (-1)]
def normal (q : Chart) (j : Fin 3) : Space := (frame q).symm (baseNormal j)

private theorem inner_xyz (a b c : ℝ) (x : Space) :
    inner ℝ (xyz a b c) x = a*x 0 + b*x 1 + c*x 2 := by
  erw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct,Fin.sum_univ_three,xyz,mul_comm]

theorem projections (q : Chart) (x : Space) :
    (fun j => inner ℝ (normal q j) x) =
      ![(frame q x) 0, (frame q x) 0 - (frame q x) 1, (frame q x) 0 - (frame q x) 2] := by
  funext j
  rw [← (frame q).inner_map_map (normal q j) x]
  simp only [normal, LinearIsometryEquiv.apply_symm_apply]
  fin_cases j <;> simp [baseNormal,inner_xyz,sub_eq_add_neg]

theorem norm_normal_le (q : Chart) (j : Fin 3) : ‖normal q j‖ ≤ 2 := by
  rw [normal,(frame q).symm.norm_map]
  have hh : ‖baseNormal j‖^2 ≤ 4 := by
    rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
    fin_cases j
    · change (1:ℝ)^2+0^2+0^2 ≤ 4; norm_num
    · change (1:ℝ)^2+(-1)^2+0^2 ≤ 4; norm_num
    · change (1:ℝ)^2+0^2+(-1)^2 ≤ 4; norm_num
  nlinarith

theorem linearIndependent_normal (q : Chart) : LinearIndependent ℝ (normal q) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  have he : ∑ i, c i • baseNormal i = 0 := by
    calc _ = (frame q).toLinearEquiv.toLinearMap (∑ i, c i • normal q i) := by
               rw [map_sum]; simp [normal]
         _ = _ := by rw [hc,map_zero]
  rw [Fin.sum_univ_three] at he
  have h0 := congrArg (fun x : Space => x 0) he
  have h1 := congrArg (fun x : Space => x 1) he
  have h2 := congrArg (fun x : Space => x 2) he
  change c 0*1 + c 1*1 + c 2*1 = 0 at h0
  change c 0*0 + c 1*(-1) + c 2*0 = 0 at h1
  change c 0*0 + c 1*0 + c 2*(-1) = 0 at h2
  intro j
  fin_cases j
  · change c 0 = 0; linarith
  · change c 1 = 0; linarith
  · change c 2 = 0; linarith

private theorem coord_large (x : Space) {a : ℝ} (ha : 0 < a) (hx : a ≤ ‖x‖) :
    ∃ i, a/3 ≤ |x i| := by
  by_contra! hh
  have hsq (i : Fin 3) : (x i)^2 < (a/3)^2 := sq_lt_sq.mpr
    (by simpa only [abs_of_pos (by positivity : 0<a/3)] using hh i)
  have hnorm := EuclideanSpace.real_norm_sq_eq x
  rw [Fin.sum_univ_three] at hnorm
  nlinarith only [pow_le_pow_left₀ ha.le hx 2,hnorm,hsq 0,hsq 1,hsq 2,sq_pos_of_pos ha]

def shell (a A : ℝ) : Set Space := {x | a ≤ ‖x‖ ∧ ‖x‖ ≤ A}
def patch (a A : ℝ) (q : Chart) : Set Space :=
  {x | ‖x‖ < A+1 ∧ ∀ j, a/4 < inner ℝ (normal q j) x}

private theorem patch_open (a A : ℝ) (q : Chart) : IsOpen (patch a A q) := by
  change IsOpen ({x : Space | ‖x‖ < A+1} ∩ {x : Space | ∀ j, a/4 < inner ℝ (normal q j) x})
  apply (isOpen_lt continuous_norm continuous_const).inter
  rw [show {x : Space | ∀ j, a/4 < inner ℝ (normal q j) x} =
      ⋂ j, {x : Space | a/4 < inner ℝ (normal q j) x} by ext; simp]
  exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (continuous_const.inner continuous_id)

theorem cover {a A : ℝ} (ha : 0 < a) : shell a A ⊆ ⋃ q, patch a A q := by
  intro x hx
  obtain ⟨i,hi⟩ := coord_large x ha hx.1
  let p := Equiv.swap 0 i
  let s (j : Fin 3) := if j=0 then decide (x (p j) < 0) else decide (0 < x (p j))
  let q : Chart := (p,s)
  have h0 : frame q x 0 = |x i| := by
    change (if s 0 then -(x (p 0)) else x (p 0)) = |x i|
    simp only [s,ite_true,Equiv.swap_apply_left,p,decide_eq_true_eq]
    by_cases h : x i < 0
    · simp [h, abs_of_neg h]
    · simp [h, abs_of_nonneg (le_of_not_gt h)]
  have hj (j : Fin 3) (h : j ≠ 0) : frame q x j ≤ 0 := by
    change (if s j then -(x (p j)) else x (p j)) ≤ 0
    simp only [s,ite_false, h,decide_eq_true_eq]
    split_ifs <;> linarith
  have h1 := hj 1 (by decide)
  have h2 := hj 2 (by decide)
  refine mem_iUnion.mpr ⟨q, hx.2.trans_lt (by linarith),?_⟩
  intro j
  have hh := congrFun (projections q x) j
  rw [hh]
  fin_cases j
  · change a/4 < (frame q x) 0; linarith
  · change a/4 < (frame q x) 0 - (frame q x) 1; linarith
  · change a/4 < (frame q x) 0 - (frame q x) 2; linarith

theorem exists_partition {a A : ℝ} (ha : 0<a) :
    ∃ χ : Chart → Space → ℝ, (∀ q, ContDiff ℝ ∞ (χ q) ∧ HasCompactSupport (χ q) ∧
      tsupport (χ q) ⊆ patch a A q ∧ ∀ x, 0 ≤ χ q x) ∧
      ∀ x ∈ shell a A, ∑ q, χ q x = 1 := by
  classical
  have hclosed : IsClosed (shell a A) :=
    (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
  obtain ⟨χ,hχ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ,Space) hclosed
    (patch a A) (patch_open a A) (cover ha)
  refine ⟨fun q => χ q, fun q => ⟨(χ q).contMDiff.contDiff,?_,hχ q,χ.nonneg q⟩,?_⟩
  · exact (isCompact_closedBall (0:Space) (A+1)).of_isClosed_subset (isClosed_tsupport _)
      (fun x hx => Metric.mem_closedBall.mpr (by simpa using ((hχ q hx).1.le)))
  · intro x hx
    simpa only [finsum_eq_sum_of_fintype] using χ.sum_eq_one hx

theorem exists_shell_pieces (v : Space → ℝ) (hv : ContDiff ℝ ∞ v)
    (hs : tsupport v ⊆ shell 1 4) :
    ∃ γ : Chart → Space → ℝ, (∀ q, ContDiff ℝ ∞ (γ q) ∧ HasCompactSupport (γ q) ∧
      tsupport (γ q) ⊆ patch 1 4 q) ∧ ∀ x, ∑ q, γ q x = v x := by
  classical
  obtain ⟨χ,hχ,hsum⟩ := exists_partition (A:=4) (show (0:ℝ)<1 by norm_num)
  refine ⟨fun q x => (χ q x)*(v x), fun q => ⟨(hχ q).1.mul hv, (hχ q).2.1.mul_right,?_⟩,?_⟩
  · exact (tsupport_mul_subset_left (f:=χ q) (g:=v)).trans (hχ q).2.2.1
  · intro x
    change (∑ q, χ q x*v x) = v x
    rw [← Finset.sum_mul]
    by_cases hx : x ∈ tsupport v
    · simp [hsum x (hs hx)]
    · have hh : v x = 0 := by by_contra hn; exact hx (subset_tsupport v hn)
      simp [hh]

theorem exists_frequency_normal (q : Chart) (p : Space) (hp : p ≠ 0) :
    ∃ j, ‖p‖/6 ≤ |inner ℝ (normal q j) p| := by
  by_contra! hh
  let t := ‖p‖/6
  have ht : 0<t := div_pos (norm_pos_iff.mpr hp) (by norm_num)
  let x := frame q p
  have hpl (j : Fin 3) := congrFun (projections q p) j
  have h0 := hh 0
  have h1 := hh 1
  have h2 := hh 2
  rw [hpl 0] at h0
  rw [hpl 1] at h1
  rw [hpl 2] at h2
  change |x 0| < t at h0
  change |x 0 - x 1| < t at h1
  change |x 0 - x 2| < t at h2
  obtain ⟨i,hi⟩ := coord_large x (norm_pos_iff.mpr hp) (by dsimp [x]; rw [(frame q).norm_map])
  have h1' : |x 1| < 2*t := by
    rw [show x 1 = x 0 - (x 0-x 1) by ring]
    exact (abs_sub _ _).trans_lt (by linarith)
  have h2' : |x 2| < 2*t := by
    rw [show x 2 = x 0 - (x 0-x 2) by ring]
    exact (abs_sub _ _).trans_lt (by linarith)
  change 0 < ‖p‖ / 6 at ht
  dsimp only [t] at h0 h1' h2'
  fin_cases i
  · change ‖p‖/3 ≤ |x 0| at hi; linarith
  · change ‖p‖/3 ≤ |x 1| at hi; linarith
  · change ‖p‖/3 ≤ |x 2| at hi; linarith

private theorem phase_half {t : ℝ} (ht : t = 1/2 ∨ t = -(1/2)) :
    (Real.fourierChar t : ℂ) = -1 := by
  rw [Real.fourierChar_apply]
  rcases ht with rfl | rfl
  · rw [show 2 * Real.pi * (1/2:ℝ) = Real.pi by ring, Complex.exp_pi_mul_I]
  · rw [show 2 * Real.pi * (-(1/2):ℝ) = -Real.pi by ring,
      Complex.ofReal_neg, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num

private theorem fourier_difference_of_half {v p : Space}
    (hc : (Real.fourierChar (inner ℝ v p) : ℂ) = -1) (f : Space → ℂ)
    (hi : Integrable f) :
    𝓕 (FourierShell.translateDifference v f) p = 2 * 𝓕 f p := by
  have hs := congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar
    (volume : Measure Space) (innerₗ Space) f v) p
  change 𝓕 (fun x => f (x+v)) p = Real.fourierChar (inner ℝ v p) • 𝓕 f p at hs
  simp only [Circle.smul_def,hc,neg_one_smul] at hs
  calc 𝓕 (FourierShell.translateDifference v f) p =
        𝓕 f p - 𝓕 (fun x => f (x+v)) p := by
          simp only [Real.fourier_eq, FourierShell.translateDifference,smul_sub]
          exact integral_sub ((Real.fourierIntegral_convergent_iff p).2 hi)
            ((Real.fourierIntegral_convergent_iff p).2 (hi.comp_add_right v))
       _ = _ := by rw [hs]; ring

/-- A positive physical step in one of the three cone normals negates the
Fourier character. The fourth forward difference thus costs exactly a factor
of 16, including frequencies with a negative projection on the chosen normal. -/
theorem exists_halfPeriod (q : Chart) {p : Space} (hp : p ≠ 0) :
    ∃ (j : Fin 3) (h : ℝ), 0 < h ∧ h ≤ 3/‖p‖ ∧
      ∀ f : Space → ℂ, Integrable f → ‖𝓕 f p‖ ≤
        (1/16:ℝ) * ∫ x, ‖((FourierShell.translateDifference (h • normal q j))^[4] f) x‖ := by
  obtain ⟨j,hj⟩ := exists_frequency_normal q p hp
  let a := inner ℝ (normal q j) p
  let h := 1/(2*|a|)
  have hp' := norm_pos_iff.mpr hp
  have ha : 0 < |a| := lt_of_lt_of_le (by positivity : 0<‖p‖/6) hj
  have hpos : 0 < 2*|a| := by positivity
  refine ⟨j,h,by exact div_pos one_pos hpos,(div_le_div_iff₀ hpos hp').2 (by linarith),?_⟩
  have hc : (Real.fourierChar (inner ℝ (h • normal q j) p) : ℂ) = -1 := by
    apply phase_half
    rw [real_inner_smul_left]
    change h*a = _ ∨ h*a = _
    rcases lt_or_gt_of_ne (abs_pos.mp ha) with hn | hp
    · right
      dsimp only [h]; rw [abs_of_neg hn]; field_simp [ne_of_lt hn]
    · left
      dsimp only [h]; rw [abs_of_pos hp]; field_simp
  intro f hi
  let v := h • normal q j
  have hiter (k : ℕ) :
      𝓕 ((FourierShell.translateDifference v)^[k] f) p = (2:ℂ)^k * 𝓕 f p := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply',fourier_difference_of_half hc _
        (FourierShell.translateDifference_integrable v hi k),ih,pow_succ]; ring
  have hb := FourierShell.norm_fourier_le_integral ((FourierShell.translateDifference v)^[4] f) p
  rw [hiter 4,norm_mul,norm_pow] at hb
  norm_num at hb
  change 16 * ‖𝓕 f p‖ ≤ ∫x, ‖((FourierShell.translateDifference v)^[4] f) x‖ at hb
  change ‖𝓕 f p‖ ≤ (1/16:ℝ)*∫x, ‖((FourierShell.translateDifference v)^[4] f) x‖
  linarith

end IsingScaling.ShellCone
end
end

/-! Source 64 · MathlibProbe.IsingAnnularFourierBounds. -/
section
/-! Third-dimensional low-frequency volume and fourth-difference high-frequency
estimates for a finite cover of the expanding annuli. -/
noncomputable section
open MeasureTheory Filter Finset Set
open scoped Topology FourierTransform NNReal ContDiff
namespace IsingScaling.ShellCone
open IsingRotation IsingRotation.FourierShell

private theorem iter_real_complex (v : Space) (f : Space→ℝ) (k : ℕ) (x : Space) :
    ((translateDifference v)^[k] (fun y=>(f y:ℂ))) x = ((Cutoff.diff v)^[k] f x:ℝ) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',translateDifference,Cutoff.diff,ih,ih]
    simp only [Complex.ofReal_sub]

private theorem iter_along (v : Space) (f : Space→ℝ) (k : ℕ) (x : Space) (n : ℕ) :
    (Packet.diff^[k]) (fun a : ℕ => f (x+(a:ℝ) • v)) n =
      ((Cutoff.diff v)^[k] f) (x+(n:ℝ) • v) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',Packet.diff,Cutoff.diff,ih,ih]
    rw [Nat.cast_add,Nat.cast_one,add_smul,one_smul,add_assoc]

private theorem physical_cutoff_input {g : Site → ℝ} {R : ℕ → ℕ}
    {delay : ℕ} (src : Packet.NormalizedPacketSource g R delay) (hR : Tendsto R atTop atTop) {f : Space → ℝ}
    (hf : ContinuousOn f {0}ᶜ) (hsp : Packet.OffOriginLimit g R f) (hBnd : BoundedAwayFromOrigin f)
    (q : Chart) (i : Fin 3) :
    ∃ B : ℝ, 0≤B ∧ ∀ k ≤ 4, ∀ {L t : ℝ}, 1≤L → 0≤t → ∀ x, L/8 ≤ inner ℝ (normal q i) x →
      ‖((Cutoff.diff (t • normal q i))^[k] f) x‖ ≤ B*(t/L)^k := by
  obtain ⟨b,hb⟩ := hBnd (1/32) (by norm_num)
  have hs (d : Bool) (u : ℝ) (hu : (1/8:ℝ)/4 ≤ u) :
      f (Packet.packetVector d (u/2) 0 0) ≤ max b 0 := by
    have hu' : (1/32:ℝ) ≤ u := by linarith
    have hfirst : (Packet.packetVector d (u/2) 0 0) 0 = u := by
      cases d <;> change _ = u <;> simp [Packet.packetVector,xyz] <;> ring
    have hcoord := PiLp.norm_apply_le (p:=2) (Packet.packetVector d (u/2) 0 0) (0:Fin 3)
    rw [hfirst,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ u)] at hcoord
    exact (le_abs_self _).trans ((hb _ (hu'.trans hcoord)).trans (le_max_left _ _))
  let B (k : ℕ) := max b 0*(4*(k:ℝ)/(1/8))^k
  have hB (k) : 0 ≤ B k := mul_nonneg (le_max_right _ _) (pow_nonneg (by positivity) _)
  refine ⟨∑ k ∈ Finset.range 5, B k,Finset.sum_nonneg (fun k _=>hB k),?_⟩
  intro k hk L t hL ht x hproj
  have H := hsp.three_cone_differences_of_source src hR hf q.1 q.2 i x (δ:=1/8) hL
    (by norm_num) ht (normal q i) rfl (by linarith) k (le_max_right _ _) hs
  have hin (m : ℕ) : ((m:ℝ)*t) • normal q i = (m:ℝ) • (t • normal q i) := mul_smul ..
  simp_rw [hin] at H
  rw [iter_along] at H
  simp only [Nat.cast_zero,zero_smul,add_zero] at H
  exact (show ‖_‖≤B k*(t/L)^k from H).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun a _ => hB a) (show k ∈ Finset.range 5 by simp; omega)) (by positivity))

private theorem sum_volume {ι : Type} [Fintype ι] {u : ι→ℕ→V→ℂ} {A : ι→ℝ}
    (H : ∀ i, VolumeShellBounds (u i) (A i)) :
    VolumeShellBounds (fun j x => ∑ i, u i j x) (∑ i, A i) := by
  have hd (j : ℕ) (p : V) : 𝓕 (fun x => ∑ i, u i j x) p = ∑ i, 𝓕 (u i j) p := by
    simp only [Real.fourier_eq,Finset.smul_sum]
    rw [integral_finset_sum _ (fun i _ => (Real.fourierIntegral_convergent_iff p).2 ((H i).integrable j))]
  refine ⟨Finset.sum_nonneg (fun i _ => (H i).nonneg),
    fun j => integrable_finset_sum _ (fun i _ => (H i).integrable j),?_,?_⟩
  · intro j p
    rw [hd,Finset.sum_mul]
    exact (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => (H i).low j p)
  · intro j p hp
    rw [hd,Finset.sum_div,Finset.sum_mul]
    exact (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => (H i).high j hp)

private theorem piece_vol_bounds (q : Chart) (u : ℕ→V→ℂ) {C : ℝ} (hC : 0≤C)
    (hi : ∀ j, Integrable (u j))
    (hm : ∀ j x, ‖u j x‖ ≤ C) (hs : ∀ j x, 6*(2:ℝ)^j ≤ ‖x‖ → u j x=0)
    (hD : ∀ j i {t : ℝ}, 0≤t → t≤(2:ℝ)^j/256 → ∀ x,
      let D := (translateDifference (t • normal q i))^[4] (u j)
      ‖D x‖ ≤ C*(t/(2:ℝ)^j)^4 ∧ (6*(2:ℝ)^j ≤ ‖x‖ → D x=0))
    (halfP : ∀ p : V, p≠0 → ∃ i t, 0<t ∧ t≤3/‖p‖ ∧ ∀ (v : V→ℂ),
      Integrable v → ‖𝓕 v p‖ ≤ (1/16:ℝ)*(∫ x, ‖((translateDifference (t • normal q i))^[4] v) x‖)) :
    ∃ A, VolumeShellBounds u A := by
  let V₁ := volume.real (Metric.ball (0:V) 1)
  let B := V₁*6^3*C
  have hb : 0≤B := by dsimp [B,V₁]; positivity
  have low (j : ℕ) (p : V) : ‖𝓕 (u j) p‖ ≤ B*((2:ℝ)^j)^3 := by
    apply (norm_fourier_le_integral ..).trans
    apply (norm_integral_from_ball (r:=6*2^j) (by positivity) (hi j) (hs j) (hm j)).trans
    dsimp only [B,V₁]; ring_nf; rfl
  let K : ℝ := 768
  refine ⟨B*K^4,⟨by dsimp [K]; positivity,hi,?_,?_⟩⟩
  · intro j p
    have heq : ((2:ℝ)^j)^3 = 8^j := by rw [←pow_mul,Nat.mul_comm,pow_mul]; norm_num
    rw [← heq]
    exact (low j p).trans (by gcongr; exact le_mul_of_one_le_right hb (by norm_num [K]))
  · intro j p hp
    let L := (2:ℝ)^j
    have hL : 0<L := by dsimp [L]; positivity
    have hp' := norm_pos_iff.mpr hp
    obtain ⟨i,t,ht,hpT,hH⟩ := halfP p hp
    have htP := (le_div_iff₀ hp').mp hpT
    have heq : (1/2:ℝ)^j = 1/L := by simp [L]
    rw [heq,mul_one_div,le_div_iff₀ hL]
    by_cases hsmall : t≤L/256
    · let D := (translateDifference (t • normal q i))^[4] (u j)
      have hvol := norm_integral_from_ball (r:=6*L) (D:=C*(t/L)^4) (by positivity)
        (translateDifference_integrable (t • normal q i) (hi j) 4)
        (fun x => (hD j i ht.le hsmall x).2) (fun x => (hD j i ht.le hsmall x).1)
      have hpow := pow_le_pow_left₀ (mul_nonneg ht.le hp'.le) htP 4
      have hh := (hH (u j) (hi j)).trans (mul_le_mul_of_nonneg_left hvol (by norm_num))
      have halg : (1/16:ℝ)*(V₁*(6*L)^3*(C*(t/L)^4)) = B*t^4/(16*L) := by
        dsimp only [V₁,B]; field_simp
      change _ ≤ (1/16:ℝ)*(V₁*(6*L)^3*(C*(t/L)^4)) at hh
      rw [halg] at hh
      have h1 := (le_div_iff₀ (by positivity : 0<16*L)).mp hh
      have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg hp'.le 4)
      have h3 := mul_le_mul_of_nonneg_left hpow hb
      rw [mul_pow] at h3
      rw [le_div_iff₀ (pow_pos hp' _)]
      dsimp only [K]; nlinarith only [h2,h3,hb]
    · have hLp : L*‖p‖ ≤ K := by
        have hh := mul_le_mul_of_nonneg_right (le_of_not_ge hsmall) hp'.le
        dsimp [K]; linarith
      have hpow := pow_le_pow_left₀ (mul_nonneg hL.le hp'.le) hLp 4
      rw [mul_pow] at hpow
      have hBpow := mul_le_mul_of_nonneg_left hpow hb
      have hlow := mul_le_mul_of_nonneg_right (low j p) (mul_nonneg hL.le (pow_nonneg hp'.le 4))
      rw [le_div_iff₀ (pow_pos hp' _)]
      change ‖𝓕 (u j) p‖*(L*‖p‖^4) ≤ B*L^3*(L*‖p‖^4) at hlow
      nlinarith only [hBpow,hlow]

private theorem one_physical_piece {g : Site → ℝ} {R : ℕ → ℕ}
    {delay : ℕ} (src : Packet.NormalizedPacketSource g R delay) (hR : Tendsto R atTop atTop) {f : Space → ℝ}
    (hf : ContinuousOn f {0}ᶜ) (hsp : Packet.OffOriginLimit g R f) (hBnd : BoundedAwayFromOrigin f)
    (q : Chart) (γ : Space→ℝ) (hs : ContDiff ℝ ∞ γ) (hk : HasCompactSupport γ)
    (hcone : tsupport γ ⊆ patch 1 4 q) :
    ∃ A, VolumeShellBounds (fun j x => ((γ (((2:ℝ)^j)⁻¹ • x)*f x:ℝ):ℂ)) A := by
  let u (j : ℕ) (x : V) : ℂ := ((γ (((2:ℝ)^j)⁻¹ • x)*f x:ℝ):ℂ)
  have hcut (i : Fin 3) := physical_cutoff_input src hR hf hsp hBnd q i
  have hD (i : Fin 3) : ∃ C : ℝ, 0≤C ∧ ∀ {L t : ℝ}, 1≤L → 0≤t → t≤L/256 → ∀ x,
      let D := (Cutoff.diff (t • normal q i))^[4] (fun z => γ (L⁻¹ • z)*f z)
      ‖D x‖ ≤ C*(t/L)^4 ∧ (6*L≤‖x‖ → D x=0) := by
    obtain ⟨B,hB,HB⟩ := hcut i
    apply Cutoff.localized_fourth _ (norm_normal_le q i) _ _ hs hk _ hB HB
    intro y hy
    exact ⟨((hcone hy).2 i).le,by linarith [(hcone hy).1]⟩
  choose C hC hCbound using hD
  obtain ⟨D,hD₀,hγ⟩ := Cutoff.smooth_difference_bound 0 γ hs hk
  obtain ⟨F,hF⟩ := hBnd (1/8) (by norm_num)
  let M := max (D*F) 0 + ∑ i, C i
  have hM : 0≤M := add_nonneg (le_max_right ..) (Finset.sum_nonneg (fun i _=>hC i))
  have hMC (i : Fin 3) : C i≤M := by
    apply (Finset.single_le_sum (fun j _ => hC j) (Finset.mem_univ i)).trans
    exact le_add_of_nonneg_left (le_max_right ..)
  have hMF : D*F≤M := (le_max_left ..).trans (le_add_of_nonneg_right (Finset.sum_nonneg (fun i _=>hC i)))
  have hgeometry (j : ℕ) (x : Space) (hx : ((2:ℝ)^j)⁻¹ • x ∈ tsupport γ) :
      1/8≤‖x‖ ∧ ‖x‖<6*2^j := by
    let L := (2:ℝ)^j
    have hL : 0<L := by dsimp [L]; positivity
    have hL1 : 1≤L := one_le_pow₀ (by norm_num)
    have hcut := hcone hx
    obtain ⟨hu,hl⟩ := hcut
    have hh := (hl 0).trans_le (real_inner_le_norm _ _)
    have he := mul_le_mul_of_nonneg_right (norm_normal_le q 0) (norm_nonneg (L⁻¹ • x))
    change ‖L⁻¹ • x‖ < 4+1 at hu
    change 1/4 < ‖normal q 0‖*‖L⁻¹ • x‖ at hh
    have hnorm : ‖L⁻¹ • x‖=‖x‖/L := by
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hL.le),inv_mul_eq_div]
    rw [hnorm] at hh hu he
    have hlow : 1/8<‖x‖/L := by linarith
    have hlow' := (lt_div_iff₀ hL).mp hlow
    have hu' := (div_lt_iff₀ hL).mp hu
    change _ ∧ ‖x‖ < 6*L
    constructor <;> linarith
  have hm (j x) : ‖u j x‖ ≤ M := by
    by_cases hx : ((2:ℝ)^j)⁻¹ • x ∈ tsupport γ
    · have hα : ‖γ (((2:ℝ)^j)⁻¹ • x)‖ ≤ D := by simpa using hγ 0 (((2:ℝ)^j)⁻¹ • x)
      have hξ := hF x (hgeometry j x hx).1
      have hv := mul_le_mul hα hξ (norm_nonneg _) hD₀
      simpa only [u,Complex.norm_real,norm_mul] using hv.trans hMF
    · simp [u,image_eq_zero_of_notMem_tsupport hx,hM]
  have hsupp (j x) (hx : 6*(2:ℝ)^j≤‖x‖) : u j x=0 := by
    have hz : ((2:ℝ)^j)⁻¹ • x ∉ tsupport γ := fun h => (not_lt_of_ge hx) (hgeometry j x h).2
    simp [u,image_eq_zero_of_notMem_tsupport hz]
  have hmeas := measurable_of_continuousOn_compl_singleton 0 hf
  have hi (j : ℕ) : Integrable (u j) := by
    let W := Metric.ball (0:V) (6*(2:ℝ)^j)
    apply (integrableOn_iff_integrable_of_support_subset (s:=W) ?_).mp
    · apply volume.integrableOn_of_bounded measure_ball_lt_top.ne
          (f:=u j) (M:=M) _ (Eventually.of_forall (hm j))
      dsimp only [u]
      have Hsc : Measurable (fun x : V => ((2:ℝ)^j)⁻¹ • x) := by fun_prop
      exact (Complex.continuous_ofReal.measurable.comp ((hs.continuous.measurable.comp Hsc).mul hmeas)).aestronglyMeasurable
    · intro x hx
      by_contra h
      exact hx (hsupp j x (by simpa [W, Metric.mem_ball, not_lt] using h))
  apply piece_vol_bounds q u hM hi hm hsupp _ (fun p hp => exists_halfPeriod q hp)
  intro j i t ht hT x
  have H := hCbound i (L := (2:ℝ)^j) (one_le_pow₀ (by norm_num)) ht hT x
  change _ ∧ _ at H
  dsimp only
  have he (a : V) : ((translateDifference (t • normal q i))^[4] (u j)) a =
      (((Cutoff.diff (t • normal q i))^[4] (fun z => γ (((2:ℝ)^j)⁻¹ • z)*f z)) a : ℝ) :=
    iter_real_complex ..
  rw [he,Complex.norm_real]
  exact ⟨H.1.trans (mul_le_mul_of_nonneg_right (hMC i) (by positivity)),
    fun hx => by rw [H.2 hx,Complex.ofReal_zero]⟩

end IsingScaling.ShellCone

namespace IsingScaling.Packet
open IsingRotation IsingRotation.FourierShell ShellCone

/-- The dyadic mother annulus of every actual spatial tangent has summable
Fourier amplitudes away from frequency zero. The constants depend on the
cutoff and the finite cone covering; no scale-ratio input is used. -/
theorem OffOriginLimit.exists_volume_shell_bounds_of_source {g : Site → ℝ} {R : ℕ → ℕ}
    {delay : ℕ} (src : NormalizedPacketSource g R delay) (hR : Tendsto R atTop atTop) {f : Space → ℝ}
    (hf : ContinuousOn f {0}ᶜ) (hsp : OffOriginLimit g R f) (hBnd : BoundedAwayFromOrigin f) :
    ∃ A : ℝ, VolumeShellBounds (fun j x => (spatialShell f j x:ℂ)) A := by
  classical
  obtain ⟨γ,hγ,hsum⟩ := exists_shell_pieces spatialShellMother spatialShellMother_smooth spatialShellMother_tsupport
  have H (q : Chart) := one_physical_piece src hR hf hsp hBnd q (γ q) (hγ q).1 (hγ q).2.1 (hγ q).2.2
  choose A hA using H
  refine ⟨∑ q, A q,?_⟩
  have hh := sum_volume hA
  convert hh using 1
  funext j x
  change ((spatialShellMother (((2:ℝ)^j)⁻¹ • x)*f x:ℝ):ℂ) =
    ∑ q, ((γ q (((2:ℝ)^j)⁻¹ • x)*f x:ℝ):ℂ)
  rw [←Complex.ofReal_sum,←Finset.sum_mul,hsum]

theorem OffOriginLimit.exists_volume_shell_bounds {β g} (hg : IsFreeTwoPoint β g) (hβ : 0≤β)
    {R : ℕ → ℕ} (hR : Tendsto R atTop atTop) {f : Space → ℝ}
    (hf : ContinuousOn f {0}ᶜ) (hsp : OffOriginLimit g R f) :
    ∃ A : ℝ, VolumeShellBounds (fun j x => (spatialShell f j x:ℂ)) A :=
  hsp.exists_volume_shell_bounds_of_source (normalizedPacketSource_of_free hβ hg R) hR hf
    (hsp.boundedAwayFromOrigin_of_free hg hβ hR)

end IsingScaling.Packet
end
end

/-! Source 65 · MathlibProbe.ModelSpatialPacketRotation. -/
section
/-! # From lattice packets to rotation on the same sequence

Fix a scalar lattice function g, divergent integer scales R and their positive
cube susceptibilities. The lattice reflection form on the coordinate plane
and on the face-diagonal plane gives positive moment measures for packets
built from g. At positive macroscopic time the rounded packet displacements
stay off the origin. The spatial convergence along R therefore identifies
their limits after multiplying each coefficient by the square root of
R³/χ(R). Rescaling lattice eigenvalues gives one positive energy measure
for all positive times. Transverse quadrature and the exact lengths of the
two lattice normals identify its Fourier slice in an orthonormal frame.

For a locally finite vague limit μ of these same lattice measures, discrete
signed permutations pass to μ. The spatial annulus bounds give its punctured
Fourier density. Localizing the two actual packet slices and gluing the
angular continuations proves that μ is invariant under all real orthogonal
maps, including reflections. The proof keeps the atom at zero.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped CompactlySupported Topology NNReal ENNReal FourierTransform SchwartzMap
namespace IsingScaling.ModelPackets
open IsingRotation Packet FourierShell

/-- Package the two reflection forms of the actual scalar displacement kernel
with its cubic group action and the susceptibility used on this sequence. -/
theorem source_of_site_reflection {g : Site → ℝ} {R : ℕ → ℕ}
    (hb : ∀ z, |g z| ≤ 1) (hc : CubicKernel g)
    (hχ : ∀ n, 0 < susceptibility g (R n))
    (ha : SiteReflectedPositive g (fun v => v 0)
      (signedPerm (Equiv.refl _) (fun l => decide (l = 0))))
    (hd : SiteReflectedPositive g (fun v => v 0-v 1)
      (signedPerm (Equiv.swap 0 1) (fun _ => false))) :
    NormalizedPacketSource g R :=
  ⟨fun d {_} _ c x y => gridPacket_spectrum_of_site_reflection hb ha hd d c x y, hc, hχ⟩

private theorem cubic_at_scale {g : Site → ℝ} (hc : CubicKernel g)
    (R : ℕ) (p : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) :
    (twoPointMeasure g R).map (cubicMotion p s) = twoPointMeasure g R := by
  classical
  let T := cubicMotion p s
  unfold twoPointMeasure
  rw [Measure.map_sum T.continuous.measurable.aemeasurable]
  ext B hB
  simp only [Measure.sum_apply _ hB, Measure.map_smul,
    Measure.map_dirac' T.continuous.measurable]
  let b (x : Site) := (ENNReal.ofReal (g x / susceptibility g R) •
    Measure.dirac (scaledSite R x)) B
  calc
    _ = ∑' x, b (signedPerm p s x) := by
      apply tsum_congr
      intro x
      change (ENNReal.ofReal (g x / susceptibility g R) •
        Measure.dirac (T (scaledSite R x))) B =
        (ENNReal.ofReal (g (signedPerm p s x) / susceptibility g R) •
          Measure.dirac (scaledSite R (signedPerm p s x))) B
      rw [cubicMotion_scaledSite, hc p s]
    _ = _ := Equiv.tsum_eq (signedPerm p s) b

/-- Only the finite cubic group is transported across vague convergence. -/
theorem cubic_of_vague_limit {g : Site → ℝ} (hc : CubicKernel g)
    {R : ℕ → ℕ} {μ : Measure Space} [μ.Regular]
    (hv : ∀ φ : C_c(Space,ℝ), Tendsto (fun n => ∫ v, φ v ∂twoPointMeasure g (R n))
      atTop (𝓝 (∫ v, φ v ∂μ))) : CubicMeasureInvariant μ := by
  intro p s
  let T := (cubicMotion p s).toHomeomorph
  have : (μ.map T).Regular := Measure.Regular.map T
  change μ.map T = μ
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  let fT := f.comp T.toCocompactMap
  have hc' (ν : Measure Space) : ∫ x, f x ∂ν.map T = ∫ x, fT x ∂ν :=
    integral_map T.continuous.measurable.aemeasurable f.continuous.aestronglyMeasurable
  rw [hc']
  apply tendsto_nhds_unique (hv fT)
  have heq (j : ℕ) : ∫ x, fT x ∂twoPointMeasure g (R j) =
      ∫ x, f x ∂twoPointMeasure g (R j) := by
    rw [← hc']
    exact congrArg (fun m : Measure Space => ∫ x, f x ∂m) (cubic_at_scale hc (R j) p s)
  simpa only [heq] using hv f

private theorem spatial_even {g : Site → ℝ} (hc : CubicKernel g) {R : ℕ → ℕ}
    (hR : Tendsto R atTop atTop) {f : Space → ℝ} (hsp : OffOriginLimit g R f) (x : Space) :
    f (-x) = f x := by
  by_cases hx : x = 0
  · simp [hx]
  let q (n : ℕ) := gridIndex (R n) x
  have hq : Tendsto (fun n => scaledSite (R n) (q n)) atTop (𝓝 x) :=
    gridIndex_scaled_tendsto hR tendsto_const_nhds
  have hneg (r : ℕ) (a : Site) : scaledSite r (-a) = -scaledSite r a := by
    ext i
    change (((-(a i):ℤ):ℝ)/(r:ℝ)) = -((a i:ℝ)/(r:ℝ))
    simp only [Int.cast_neg,neg_div]
  have hgn (a : Site) : g (-a) = g a := hc (Equiv.refl _) (fun _ => true) a
  have hq' := hsp (-x) (neg_ne_zero.mpr hx) (fun n => -q n) (by simpa only [hneg] using hq.neg)
  exact tendsto_nhds_unique (by simpa only [hgn] using hq') (hsp x hx q hq)

/-- Transverse displacements in the positive time half-space are bounded by
the one-site packet at any earlier positive time. Both sides use the one
spatial profile, including when its normalization vanishes off the origin. -/
private theorem coordinate_packet_majorant {g : Site → ℝ} {R : ℕ → ℕ}
    {delay : ℕ} (src : NormalizedPacketSource g R delay) (hR : Tendsto R atTop atTop) {f : Space → ℝ}
    (hsp : OffOriginLimit g R f) {a t : ℝ} (ha : 0 < a) (ht : a ≤ t) (x y : ℝ) :
    |f (xyz (2*t) x y)| ≤ f (xyz (2*a) 0 0) := by
  have htp := ha.trans_le ht
  have hf := hsp.continuousOn hR
  have quad (b : ℝ) : 0 ≤ (1+b*b)*f (xyz (2*t) 0 0)+(2*b)*f (xyz (2*t) x y) := by
    let c : Fin 2 → ℝ := ![1,b]
    let X : Fin 2 → ℝ := ![x,0]
    let Y : Fin 2 → ℝ := ![y,0]
    obtain ⟨ρ,H⟩ := finiteTimePacket_laplace_of_moments src.moments src.cube_pos
      hR hf hsp false c X Y
    have hnon : 0 ≤ ∫ E : ℝ≥0, Real.exp (-t*(E:ℝ)) ∂ρ :=
      integral_nonneg (fun E => (Real.exp_pos (-t*(E:ℝ))).le)
    have hn : 0 ≤ finiteTimePacket f false c X Y t := (H t htp).2 ▸ hnon
    have hswap := packet_transverse_swap_of_cubic src.cubic hR hsp false htp x 0 y 0
    simp only [sub_zero,zero_sub] at hswap
    simp only [finiteTimePacket,Fin.sum_univ_two,c,X,Y,Matrix.cons_val_zero,Matrix.cons_val_one,
      sub_self,sub_zero,zero_sub,one_mul,mul_one] at hn
    rw [← hswap] at hn
    change 0 ≤ f (xyz (2*t) 0 0) + b * f (xyz (2*t) x y) +
      (b * f (xyz (2*t) x y) + b * b * f (xyz (2*t) 0 0)) at hn
    linarith only [hn]
  have hbounded : |f (xyz (2*t) x y)| ≤ f (xyz (2*t) 0 0) :=
    abs_le.mpr ⟨by linarith [quad 1], by linarith [quad (-1)]⟩
  obtain ⟨ρ,H'⟩ := finiteTimePacket_laplace_of_moments src.moments src.cube_pos
    hR hf hsp false (fun _ : Unit => (1:ℝ)) (fun _ => (0:ℝ)) (fun _ => (0:ℝ))
  have H (u : ℝ) (hu : 0 < u) : Integrable (fun E : ℝ≥0 => Real.exp (-u*(E:ℝ))) ρ ∧
      (∫ E : ℝ≥0, Real.exp (-u*(E:ℝ)) ∂ρ) = f (xyz (2*u) 0 0) := by
    simpa [finiteTimePacket,packetVector] using H' u hu
  refine hbounded.trans ?_
  rw [← (H t htp).2, ← (H a ha).2]
  exact integral_mono (H t htp).1 (H a ha).1 (fun E =>
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg ht) E.2))

/-- Once the off-origin profile is realized, positive normal-time packets
already give its uniform bounds on the full complement of every ball. -/
theorem boundedAwayFromOrigin_of_source {g : Site → ℝ} {R : ℕ → ℕ}
    {delay : ℕ} (src : NormalizedPacketSource g R delay) (hR : Tendsto R atTop atTop) {f : Space → ℝ}
    (hsp : OffOriginLimit g R f) : BoundedAwayFromOrigin f := by
  intro ε hε
  refine ⟨f (xyz (2*(ε/6)) 0 0), fun x hx => ?_⟩
  have hi : ∃ i, ε/3 ≤ |x i| := by
    by_contra! hh
    have hsq (i : Fin 3) : (x i)^2 < (ε/3)^2 := sq_lt_sq.mpr
      (by simpa only [abs_of_pos (by positivity : 0<ε/3)] using hh i)
    have hnorm := EuclideanSpace.real_norm_sq_eq x
    rw [Fin.sum_univ_three] at hnorm
    have he := pow_le_pow_left₀ hε.le hx 2
    nlinarith only [he,hnorm,hsq 0,hsq 1,hsq 2,sq_pos_of_pos hε]
  obtain ⟨i,hi⟩ := hi
  let p : Equiv.Perm (Fin 3) := Equiv.swap 0 i
  let s := fun _: Fin 3 => decide (x i < 0)
  let T := cubicMotion p s
  let w := T x
  have hx0 : x ≠ 0 := norm_pos_iff.mp (hε.trans_le hx)
  have hq := gridIndex_scaled_tendsto (v := fun _ => x) hR tendsto_const_nhds
  let q (n : ℕ) := gridIndex (R n) x
  have hq' : Tendsto (fun n => scaledSite (R n) (signedPerm p s (q n))) atTop (𝓝 w) := by
    simpa only [Function.comp_def,w,T,cubicMotion_scaledSite,q] using
      T.continuous.continuousAt.tendsto.comp hq
  have hw0 : w ≠ 0 := fun h => hx0 (T.injective (h.trans T.map_zero.symm))
  have heq : f w = f x := by
    apply tendsto_nhds_unique (hsp w hw0 _ hq')
    simpa only [src.cubic p s] using hsp x hx0 q hq
  have hfirst : w 0 = |x i| := by
    change (if decide (x i < 0) then -(x (p 0)) else x (p 0)) = |x i|
    rw [show p 0 = i from Equiv.swap_apply_left _ _]
    by_cases hn : x i < 0
    · simp [hn,abs_of_neg hn]
    · simp [hn,abs_of_nonneg (le_of_not_gt hn)]
  have hrepr : w = xyz (2*(w 0/2)) (w 1) (w 2) := by
    ext j
    fin_cases j
    · change w 0 = 2*(w 0/2)
      ring
    · rfl
    · rfl
  rw [Real.norm_eq_abs,← heq]
  conv_lhs => rw [hrepr]
  exact coordinate_packet_majorant src hR hsp (by positivity) (by linarith [hfirst,hi]) _ _

/-- Every input refers to the same lattice function, scaling sequence and
spatial profile. The two estimates on its concrete large spatial shells
give the Fourier density. The normal packet spectra in the continuum
are consequences. The off-origin representative may take any value at zero. -/
theorem rotation_of_volume_shells {g : Site → ℝ} {R : ℕ → ℕ}
    {delay : ℕ} (src : NormalizedPacketSource g R delay) (hn : ∀ x, 0 ≤ g x)
    (hR : Tendsto R atTop atTop) {μ : Measure Space} [IsLocallyFiniteMeasure μ]
    (hv : ∀ φ : C_c(Space,ℝ), Tendsto (fun n => ∫ v, φ v ∂twoPointMeasure g (R n))
      atTop (𝓝 (∫ v, φ v ∂μ)))
    {f : Space → ℝ} (hsp : OffOriginLimit g R f) (hB : BoundedAwayFromOrigin f)
    {A : ℝ} (hsh : VolumeShellBounds (fun j x => (spatialShell f j x : ℂ)) A)
    (O : Space ≃ₗᵢ[ℝ] Space) : μ.map O = μ ∧ ∀ x ≠ 0, f (O x) = f x := by
  let F (x : Space) := max (f x) 0
  have hF (x : Space) (hx : x ≠ 0) : F x = f x := by
    apply max_eq_left
    apply ge_of_tendsto' (hsp x hx _ (gridIndex_scaled_tendsto (v := fun _ => x) hR tendsto_const_nhds))
    exact fun n => mul_nonneg (div_nonneg (by positivity) (src.cube_pos n).le) (hn _)
  have hnF (x : Space) : 0 ≤ F x := le_max_right _ _
  have hspF : OffOriginLimit g R F := fun x hx q hq => hF x hx ▸ hsp x hx q hq
  have hBF : BoundedAwayFromOrigin F := by
    intro ε hε
    obtain ⟨B,h⟩ := hB ε hε
    exact ⟨B,fun x hx => (hF x (norm_pos_iff.mp (hε.trans_le hx))) ▸ h x hx⟩
  have hsc (j : ℕ) (x : Space) : spatialShell F j x = spatialShell f j x := by
    by_cases hx : x = 0
    · simp [hx,spatialShell,spatialShellMother]
    · simp only [spatialShell,hF x hx]
  have hsF : VolumeShellBounds (fun j x => (spatialShell F j x : ℂ)) A := by
    simpa only [hsc] using hsh
  have hf := hspF.continuousOn hR
  have hL := offOrigin_locallyIntegrable hn hR src.cube_pos hf hspF
  have hμ := tangent_eq_contact_add_density hn hR src.cube_pos hspF hv
  have hp := spatialShell_test_partition hL hBF (measurable_of_continuousOn_compl_singleton 0 hf)
    hnF hμ
  have he := spatial_even src.cubic hR hspF
  obtain ⟨C,hFourier,hcont,hbound⟩ := exists_puncturedFourierDensity_of_volume_shells μ
    (μ {0}).toReal (spatialShellInner F) (spatialShell F) (spatialShellInner_integrable hL)
    (spatialShellInner_even he) hsF (spatialShell_even he) (fun ψ => (hp ψ).2)
  let c := (μ {0}).toNNReal
  have hce : (c:ℝ≥0∞) = μ {0} := ENNReal.coe_toNNReal measure_singleton_lt_top.ne
  rw [← hce] at hμ
  have hspec : HasPhysicalPacketProfiles C :=
    physical_spectralSlice_profile_of_source src hR hf hspF hL hBF hnF c hμ hFourier hcont hbound
  obtain ⟨hmap,hd⟩ := rotation_of_cubic_punctured_physical_profiles (cubic_of_vague_limit src.cubic hv)
    hFourier hcont hbound (fun ψ => (hp ψ).1) hspec O
  refine ⟨hmap,fun x hx => ?_⟩
  have hOF := (ENNReal.ofReal_eq_ofReal_iff (hnF _) (hnF _)).1
    (hd c (by simp) _ (measurable_of_continuousOn_compl_singleton 0 hf).ennreal_ofReal
      (ENNReal.continuous_ofReal.comp_continuousOn hf) hμ x hx)
  simpa only [hF x hx,hF (O x) ((map_ne_zero_iff O O.injective).2 hx)] using hOF




/-- Every moving-site spatial limit of the same susceptibility-normalized
lattice kernel is orthogonally invariant, including its contact measure.
Both the size and the Fourier estimates for its expanding annuli follow
from the two reflected lattice packets. -/
theorem rotation_of_spatial_limit {g : Site → ℝ} {R : ℕ → ℕ}
    {delay : ℕ} (src : NormalizedPacketSource g R delay) (hn : ∀ x, 0 ≤ g x)
    (hR : Tendsto R atTop atTop) {μ : Measure Space} [IsLocallyFiniteMeasure μ]
    (hv : ∀ φ : C_c(Space,ℝ), Tendsto (fun n => ∫ v, φ v ∂twoPointMeasure g (R n))
      atTop (𝓝 (∫ v, φ v ∂μ)))
    {f : Space → ℝ} (hsp : OffOriginLimit g R f) (O : Space ≃ₗᵢ[ℝ] Space) :
    μ.map O = μ ∧ ∀ x ≠ 0, f (O x) = f x := by
  have hB := boundedAwayFromOrigin_of_source src hR hsp
  obtain ⟨A,hsh⟩ := hsp.exists_volume_shell_bounds_of_source src hR (hsp.continuousOn hR) hB
  exact rotation_of_volume_shells src hn hR hv hsp hB hsh O

/-- Lattice estimates at rounded sites and in their neighborhoods suffice
for every given vague limit. One subsequence and its spatial profile work
for all orthogonal transformations. -/
theorem rotation_of_site_oscillation {g : Site → ℝ} {R : ℕ → ℕ}
    {delay : ℕ} (src : NormalizedPacketSource g R delay) (hn : ∀ x, 0 ≤ g x)
    (hR : Tendsto R atTop atTop) {μ : Measure Space} [IsLocallyFiniteMeasure μ]
    (hv : ∀ φ : C_c(Space,ℝ), Tendsto (fun n => ∫ v, φ v ∂twoPointMeasure g (R n))
      atTop (𝓝 (∫ v, φ v ∂μ)))
    (hval : ∀ x : Space, x ≠ 0 → ∃ B : ℝ, ∀ᶠ n in atTop,
      ‖normalization g (R n)*g (gridIndex (R n) x)‖ ≤ B)
    (hosc : ∀ x : Space, x ≠ 0 → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      ∀ k l : Site, dist (scaledSite (R n) k) x < δ → dist (scaledSite (R n) l) x < δ →
      dist (normalization g (R n)*g k) (normalization g (R n)*g l) < ε) :
    ∃ (u : ℕ → ℕ) (f : Space → ℝ), StrictMono u ∧ OffOriginLimit g (R ∘ u) f ∧
      ∀ O : Space ≃ₗᵢ[ℝ] Space, μ.map O = μ ∧ ∀ x ≠ 0, f (O x) = f x := by
  obtain ⟨u,f,hu,hs⟩ := extract_of_site_oscillation hR hval hosc
  let src' : NormalizedPacketSource g (R ∘ u) delay :=
    ⟨src.moments,src.cubic,fun j => src.cube_pos (u j)⟩
  exact ⟨u,f,hu,hs,fun O => rotation_of_spatial_limit src' hn (hR.comp hu.tendsto_atTop)
    (fun φ => (hv φ).comp hu.tendsto_atTop) hs O⟩




end IsingScaling.ModelPackets
end
end

/-! Source 66 · MathlibProbe.ModelPacketLatticeCompactness. -/
section
/-! # Local oscillation of a stationary covariance and its spatial tangent

On an annulus choose one nonzero limiting coordinate and a fixed fraction
of its size. At resolution R take an integer l proportional to R, small
enough that all sites in this coordinate neighborhood are outside the cube
of radius D l. The susceptibility envelope bounds U(l) by B χ(R)/l³.
The one-edge case of the lattice oscillation inequality gives increments
bounded by C U(l)/(D l). Multiplication by R³/χ(R) yields bounded values
and increments of order 1/R. Coordinate paths and a diagonal extraction
produce a common moving-site limit on every compact punctured annulus.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped CompactlySupported Topology

namespace IsingScaling.ModelPackets
open IsingRotation Packet SpatialEnvelope

private theorem cube_mass_mono {g : Site → ℝ} (hn : ∀ x, 0 ≤ g x)
    {k r : ℕ} (hkr : k ≤ r) : susceptibility g k ≤ susceptibility g r := by
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun z _ _ => hn z)
  intro z hz
  simp only [cube,Fintype.mem_piFinset,Finset.mem_Icc] at hz ⊢
  intro j
  have := hz j
  omega

private theorem coordinate_neighborhood {g : Site → ℝ} {C : ℝ} {D r₀ : ℕ}
    (hn : ∀ z, 0 ≤ g z) (hb : ∀ z, g z ≤ 1) (h0 : 0 < g 0)
    (hsym : ∀ z, g (-z) = g z) (hpos : StationaryPositive g)
    (hC : 0 ≤ C) (hD : 2 ≤ D) (hosc : LocalOscillation g C D r₀)
    {R : ℕ → ℕ} (hR : Tendsto R atTop atTop) {x : Space} (hx : x ≠ 0) :
    ∃ (j : Fin 3) (t B C' : ℝ), 0<t ∧ 0≤C' ∧ ∀ᶠ n in atTop, ∀ z : Site,
      |(scaledSite (R n) z) j-x j| < t →
      ‖normalization g (R n)*g z‖ ≤ B ∧ ∀ i : Fin 3,
        dist (normalization g (R n)*g z)
          (normalization g (R n)*g (Function.update z i (z i+1))) ≤ C'/(R n:ℝ) := by
  obtain ⟨B,hB,henv⟩ := pointwise_envelope_of_stationary hn hb hsym hpos hC hD hosc
  obtain ⟨j,hj⟩ : ∃ j : Fin 3, x j ≠ 0 := by
    by_contra! h
    apply hx
    ext j
    exact h j
  let t := min (|x j|/2) 1
  let s := t/(4*(D:ℝ))
  have ht : 0 < t := lt_min (half_pos (abs_pos.mpr hj)) zero_lt_one
  have ht₁ : t ≤ 1 := min_le_right ..
  have ht₂ : t ≤ |x j|/2 := min_le_left ..
  have hDp : 0 < D := by omega
  have hDr : 0 < (D:ℝ) := by exact_mod_cast hDp
  have hs : 0 < s := div_pos ht (by positivity)
  have hsD : 4 * (D:ℝ) * s = t := by dsimp [s]; field_simp
  refine ⟨j,t,B/s^3,C*B/s^4,ht,by positivity,?_⟩
  let k₀ := max 40 r₀
  have hrr := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp hR
  filter_upwards [hrr.eventually_ge_atTop (((k₀:ℝ)+1)/s),hR.eventually_ge_atTop 1] with n hbig hR₁
  intro z hz
  let r := R n
  have hr : 0 < (r:ℝ) := by exact_mod_cast (show 0<r by omega)
  let l := ⌊2*s*(r:ℝ)⌋₊
  have hlo : (k₀:ℝ)+1 ≤ s*(r:ℝ) := by
    exact ((div_le_iff₀ hs).mp hbig).trans_eq (mul_comm _ _)
  have hfk : (l:ℝ) ≤ 2*s*(r:ℝ) := Nat.floor_le (by positivity)
  have hlk : 2*s*(r:ℝ) < (l:ℝ)+1 := Nat.lt_floor_add_one _
  have hl : s*(r:ℝ) ≤ (l:ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) k₀]
  have hl₀ : k₀ ≤ l := by exact_mod_cast (show (k₀:ℝ) ≤ l by linarith)
  have h40 : 40 ≤ l := (le_max_left ..).trans hl₀
  have hlp : 0 < (l:ℝ) := by exact_mod_cast (show 0<l by omega)
  have hDl : (D:ℝ)*(l:ℝ) ≤ t * (r:ℝ) := by
    have h := mul_le_mul_of_nonneg_left hfk hDr.le
    nlinarith only [h,congrArg (fun x : ℝ => x*(r:ℝ)) hsD,
      mul_nonneg (mul_nonneg hDr.le hs.le) hr.le]
  have hll : l ≤ D*l := by
    simpa only [one_mul] using Nat.mul_le_mul_right l (show 1 ≤ D by omega)
  have hkr : l ≤ r := by
    have htR := mul_le_mul_of_nonneg_right ht₁ hr.le
    have hcast : (l:ℝ) ≤ (D:ℝ)*l := by exact_mod_cast hll
    exact_mod_cast (show (l:ℝ) ≤ r by linarith)
  have hχ : 0 < susceptibility g r := by
    have hχ' := Finset.single_le_sum (s:=cube r) (f:=g) (fun x _ => hn x)
      (show (0:Site) ∈ cube r by simp [cube,Fintype.mem_piFinset])
    change g 0 ≤ susceptibility g r at hχ'
    exact h0.trans_le hχ'
  have habs : |(scaledSite r z) j| = ((z j).natAbs:ℝ)/(r:ℝ) := by
    change |(z j:ℝ)/(r:ℝ)| = _
    simp only [Nat.cast_natAbs,Int.cast_abs,abs_div,abs_of_pos hr]
  have hfar : outside (D*l) z := by
    have hne := abs_sub_le (x j) ((scaledSite r z) j) 0
    simp only [sub_zero,abs_sub_comm (x j)] at hne
    have hh : t < |(scaledSite r z) j| := by linarith only [hne,hz,ht₂]
    rw [habs,lt_div_iff₀ hr] at hh
    exact ⟨j,by exact_mod_cast hDl.trans hh.le⟩
  have hfa : outside l z := by
    obtain ⟨i,hi⟩ := hfar
    exact ⟨i,hll.trans hi⟩
  have hTail : tail g l ≤ B*susceptibility g r/(l:ℝ)^3 := by
    apply tail_le (by positivity)
    intro u hu
    obtain ⟨i,hi⟩ := hu
    have H := henv (l:ℝ) (by exact_mod_cast (show 1≤l by omega)) u ⟨i,by exact_mod_cast hi⟩
    rw [Nat.floor_natCast] at H
    exact H.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (cube_mass_mono hn hkr) hB.le) (by positivity))
  have hval := (le_tail hb hfa).trans hTail
  have hval' := (le_div_iff₀ (pow_pos hlp 3)).mp hval
  have hcube := pow_le_pow_left₀ (mul_nonneg hs.le hr.le) hl 3
  rw [mul_pow] at hcube
  constructor
  · change ‖(r:ℝ)^3/susceptibility g r*g z‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (div_nonneg (by positivity) hχ.le) (hn z))]
    field_simp [hχ.ne',hs.ne']
    nlinarith only [mul_le_mul_of_nonneg_right hcube (hn z),hval']
  · intro i
    let e : Site := Pi.single i 1
    let y := Function.update z i (z i+1)
    have he : e ∈ cube 1 := by
      simp only [cube,Fintype.mem_piFinset,Finset.mem_Icc]
      intro a
      by_cases ha : a=i <;> simp [e,ha]
    have hz' : z+e = y := by
      ext a
      by_cases ha : a=i <;> simp [e,y,ha]
    have h₀ : r₀ ≤ D*l := (le_max_right 40 r₀).trans (hl₀.trans hll)
    have hosc' := hosc (D*l) h₀ (by positivity) z hfar 1 (by omega) e he
    rw [hz',Nat.mul_div_cancel_left _ hDp] at hosc'
    simp only [Nat.cast_one,mul_one,Nat.cast_mul] at hosc'
    rw [abs_sub_comm] at hosc'
    have hsmall : C/((D:ℝ)*l) ≤ C/l := div_le_div_of_nonneg_left hC hlp (by exact_mod_cast hll)
    have HD := hosc'.trans (mul_le_mul hsmall hTail (tail_nonneg hb _) (div_nonneg hC hlp.le))
    have HD' : |g z-g y| * (l:ℝ)^4 ≤ C*B*susceptibility g r := by
      field_simp [hlp.ne'] at HD
      linarith only [HD]
    have hpow := pow_le_pow_left₀ (mul_nonneg hs.le hr.le) hl 4
    rw [mul_pow] at hpow
    change dist ((r:ℝ)^3/susceptibility g r*g z) ((r:ℝ)^3/susceptibility g r*g y) ≤ _
    rw [Real.dist_eq,←mul_sub,abs_mul,abs_of_nonneg (div_nonneg (by positivity) hχ.le)]
    field_simp [hχ.ne',hs.ne',hr.ne']
    nlinarith only [mul_le_mul_of_nonneg_right hpow (abs_nonneg (g z-g y)),HD']

/-- Extraction uses the physical integer-radius oscillation inequality,
stationary positive definiteness and the same susceptibility at the original
scales. -/
theorem exists_spatial_limit_of_localOscillation {g : Site → ℝ} {C : ℝ} {D r₀ : ℕ}
    (hn : ∀ z, 0 ≤ g z) (hb : ∀ z, g z ≤ 1) (h0 : 0 < g 0)
    (hsym : ∀ z, g (-z)=g z) (hpos : StationaryPositive g)
    (hC : 0≤C) (hD : 2≤D) (hosc : LocalOscillation g C D r₀)
    {R : ℕ → ℕ} (hR : Tendsto R atTop atTop) :
    ∃ (u : ℕ → ℕ) (f : Space → ℝ), StrictMono u ∧ OffOriginLimit g (R ∘ u) f := by
  apply extract_of_coordinate_bounds hR
  · intro x hx
    obtain ⟨j,t,B,C',ht,_,h⟩ := coordinate_neighborhood hn hb h0 hsym hpos hC hD hosc hR hx
    have H := gridIndex_scaled_tendsto (v:=fun _ => x) hR tendsto_const_nhds
    have H' := (EuclideanSpace.proj (𝕜:=ℝ) j).continuous.continuousAt.tendsto.comp H
    refine ⟨B,?_⟩
    filter_upwards [h,(Metric.tendsto_nhds.1 H') t ht] with n hn' hx'
    exact (hn' _ (by simpa [Real.dist_eq] using hx')).1
  · intro x hx
    obtain ⟨j,t,B,C',ht,hC',h⟩ := coordinate_neighborhood hn hb h0 hsym hpos hC hD hosc hR hx
    exact ⟨t,C',ht,hC',h.mono (fun _ hh z hz => (hh z (hz j)).2)⟩



/-- The microscopic oscillation estimate and the positive lattice packets
imply orthogonal invariance for every locally finite vague limit. The
finite inward shift of the packet is retained up to the macroscopic limit. -/
theorem rotation_of_localOscillation {g : Site → ℝ} {R : ℕ → ℕ} {delay : ℕ}
    (src : NormalizedPacketSource g R delay) (hn : ∀ z, 0 ≤ g z) (hb : ∀ z, g z ≤ 1)
    (hpos : StationaryPositive g) {C : ℝ} {D r₀ : ℕ}
    (hC : 0≤C) (hD : 2≤D) (hosc : LocalOscillation g C D r₀)
    (hR : Tendsto R atTop atTop) {μ : Measure Space} [IsLocallyFiniteMeasure μ]
    (hv : ∀ φ : C_c(Space,ℝ), Tendsto (fun n => ∫ v, φ v ∂twoPointMeasure g (R n))
      atTop (𝓝 (∫ v, φ v ∂μ))) :
    ∃ (u : ℕ → ℕ) (f : Space → ℝ), StrictMono u ∧ OffOriginLimit g (R ∘ u) f ∧
      ∀ O : Space ≃ₗᵢ[ℝ] Space, μ.map O = μ ∧ ∀ x ≠ 0, f (O x) = f x := by
  have hsym (z : Site) : g (-z) = g z := src.cubic (Equiv.refl _) (fun _ => true) z
  have h0 : 0 < g 0 := by
    by_contra! h
    have hz (z : Site) : g z = 0 := le_antisymm ((le_origin_of_stationary hsym hpos z).trans h) (hn z)
    have H := src.cube_pos 0
    simp only [susceptibility,hz,Finset.sum_const_zero,lt_self_iff_false] at H
  obtain ⟨u,f,hu,hs⟩ := exists_spatial_limit_of_localOscillation hn hb h0 hsym hpos hC hD hosc hR
  let src' : NormalizedPacketSource g (R ∘ u) delay :=
    ⟨src.moments,src.cubic,fun j => src.cube_pos (u j)⟩
  exact ⟨u,f,hu,hs,fun O => rotation_of_spatial_limit src' hn (hR.comp hu.tendsto_atTop)
    (fun φ => (hv φ).comp hu.tendsto_atTop) hs O⟩



end IsingScaling.ModelPackets
end
end

/-! Source 67 · MathlibProbe.IsingTangentNonzero. -/
section
/-! The mass in a fixed compact observation survives every tangent. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology CompactlySupported
namespace IsingScaling

private def testBump : ContDiffBump (0:Space) := ⟨2,3,by norm_num,by norm_num⟩

private theorem scaled_cube_norm {r : ℕ} (hr : 0<r) {x : Site} (hx : x ∈ cube r) :
    ‖scaledSite r x‖ ≤ 2 := by
  have hr' : 0<(r:ℝ) := by exact_mod_cast hr
  have h (i : Fin 3) : |scaledSite r x i| ≤ 1 := by
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hx i)
    change |(x i:ℝ)/(r:ℝ)| ≤ 1
    rw [abs_div,abs_of_pos hr',div_le_one hr',abs_le]
    exact ⟨by exact_mod_cast hl,by exact_mod_cast hu⟩
  have hq (i : Fin 3) : (scaledSite r x i)^2 ≤ 1 := by
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (h i) 2
  nlinarith [EuclideanSpace.real_norm_sq_eq (scaledSite r x), Fin.sum_univ_three
    (fun i => (scaledSite r x i)^2),hq 0,hq 1,hq 2]

/-- A compact bump covering the whole normalization cube retains at least
unit mass in every vague limit of a nonnegative pair kernel. -/
theorem twoPointMeasure_vague_ne_zero {g : Site → ℝ} {R : ℕ → ℕ} {μ : Measure Space}
    (gn : ∀ k, 0 ≤ g k) (hχ : ∀ n, 0 < susceptibility g (R n))
    (hR : Tendsto R atTop atTop)
    (hm : ∀ φ : C_c(Space, ℝ), Tendsto (fun n => ∫ x, φ x ∂twoPointMeasure g (R n))
      atTop (𝓝 (∫ x, φ x ∂μ))) : μ ≠ 0 := by
  let ψ : C_c(Space,ℝ) := ⟨⟨testBump,testBump.continuous⟩,testBump.hasCompactSupport⟩
  have hl : 1 ≤ ∫ x, ψ x ∂μ := by
    apply ge_of_tendsto (hm ψ)
    filter_upwards [hR.eventually_ge_atTop 1] with n hr
    let r := R n
    have hr' : 0<(r:ℝ) := by exact_mod_cast hr
    have hσ := hχ n
    let b (k : Site) := g k/susceptibility g r * ψ (scaledSite r k)
    have hb (k : Site) : 0 ≤ b k := mul_nonneg (div_nonneg (gn _) hσ.le) testBump.nonneg
    have hz (k : Site) (hk : k ∉ cube (3*r)) : b k = 0 := by
      change _ * testBump _ = 0
      apply mul_eq_zero_of_right
      apply testBump.zero_of_le_dist
      rw [dist_zero_right]
      change 3 ≤ ‖scaledSite r k‖
      by_contra! h
      apply hk
      apply Fintype.mem_piFinset.2
      intro i
      have hci := (PiLp.norm_apply_le (scaledSite r k) i).trans h.le
      change |(k i:ℝ)/(r:ℝ)| ≤ 3 at hci
      rw [abs_div,abs_of_pos hr',div_le_iff₀ hr',abs_le] at hci
      exact Finset.mem_Icc.2 ⟨by exact_mod_cast hci.1,by exact_mod_cast hci.2⟩
    have he (k : Site) (hk : k ∈ cube r) : b k = g k/susceptibility g r := by
      have h1 : testBump (scaledSite r k) = 1 := testBump.one_of_mem_closedBall
        (by simpa [Metric.mem_closedBall,dist_zero_right,testBump,r] using scaled_cube_norm hr hk)
      change _ * testBump _ = _
      rw [h1, mul_one]
    rw [twoPointMeasure,integral_sum_dirac (fun _ => ENNReal.ofReal_ne_top)]
    simp only [ENNReal.toReal_ofReal (div_nonneg (gn _) hσ.le),smul_eq_mul]
    change 1 ≤ ∑' k, b k
    rw [tsum_eq_sum (s:=cube (3*r)) hz]
    calc
      1 = ∑ k ∈ cube r, b k := by
        rw [Finset.sum_congr rfl he,←Finset.sum_div,←susceptibility,div_self hσ.ne']
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (by
        intro k hk; apply Fintype.mem_piFinset.2
        intro i
        obtain ⟨hl,hu⟩ := Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hk i)
        apply Finset.mem_Icc.2; push_cast; constructor <;> omega)
        (fun k _ _ => hb k)
  intro h
  rw [h] at hl
  norm_num at hl

theorem IsTwoPointTangent.ne_zero {β : ℝ} {μ : Measure Space}
    (ht : IsTwoPointTangent β μ) : μ ≠ 0 := by
  obtain ⟨g,R,_,gn,hχ,hR,hm⟩ := ht.realizes
  exact twoPointMeasure_vague_ne_zero gn hχ hR hm

end IsingScaling
end
end

/-! Source 68 · MathlibProbe.IsingTwoPointRotation. -/
section
/-! Orthogonal invariance of every locally finite, cube-susceptibility
normalized two-point tangent of the nearest-neighbour ferromagnetic
Ising model on the simple cubic lattice, with free boundary and zero field. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace IsingScaling
open IsingRotation Packet

/-- AS-7 for the thermodynamic limit of the actual finite-box spin sums.
The scale sequence and the off-origin profile are extracted from the
tangent itself. This includes both orientations of each orthogonal axis. -/
theorem IsTwoPointTangent.rotation_invariant {β : ℝ} {μ : Measure Space}
    [IsLocallyFiniteMeasure μ] (ht : IsTwoPointTangent β μ) (hβ : 0 ≤ β)
    (O : Space ≃ₗᵢ[ℝ] Space) : μ.map O = μ := by
  obtain ⟨g,R,f,hg,hR,_,hsp,hf,hL,hB,hn,hμ⟩ := ht.exists_spatial_profile hβ
  obtain ⟨A,hs⟩ := OffOriginLimit.exists_volume_shell_bounds hg hβ hR hf hsp
  exact (gibbs_rotation_of_volume_annuli ht hβ hg hR hsp hf hL hB hn hμ hs O).1

/-- Every such tangent has a nonnegative real density continuous away
from zero, invariant pointwise there, plus its actual atom at zero. -/
theorem IsTwoPointTangent.exists_rotation_invariant_density {β : ℝ} {μ : Measure Space}
    [IsLocallyFiniteMeasure μ] (ht : IsTwoPointTangent β μ) (hβ : 0 ≤ β) :
    ∃ f : Space → ℝ, (∀ x, 0 ≤ f x) ∧ ContinuousOn f {0}ᶜ ∧
      LocallyIntegrable f ∧
      μ = μ {0} • Measure.dirac 0 + volume.withDensity (fun x => ENNReal.ofReal (f x)) ∧
      ∀ (O : Space ≃ₗᵢ[ℝ] Space) (x : Space), x ≠ 0 → f (O x) = f x := by
  obtain ⟨_,_,f,_,_,_,_,hf,hL,_,hn,hμ⟩ := ht.exists_spatial_profile hβ
  refine ⟨f,hn,hf,hL,hμ,fun O x hx => (ENNReal.ofReal_eq_ofReal_iff (hn _) (hn _)).1 ?_⟩
  exact spatialDensity_invariant_of_map_eq μ (μ {0}) measure_singleton_lt_top.ne _
    (measurable_of_continuousOn_compl_singleton 0 hf).ennreal_ofReal
    (ENNReal.continuous_ofReal.comp_continuousOn hf) hμ O (ht.rotation_invariant hβ O) x hx




/-- The off-origin density of every tangent is radial. The orthogonal map
used here is the reflection in the hyperplane perpendicular to x-y. -/
theorem IsTwoPointTangent.exists_radial_density {β : ℝ} {μ : Measure Space}
    [IsLocallyFiniteMeasure μ] (ht : IsTwoPointTangent β μ) (hβ : 0 ≤ β) :
    ∃ f : Space → ℝ, (∀ x, 0 ≤ f x) ∧ ContinuousOn f {0}ᶜ ∧
      LocallyIntegrable f ∧
      μ = μ {0} • Measure.dirac 0 + volume.withDensity (fun x => ENNReal.ofReal (f x)) ∧
      ∀ x y : Space, x ≠ 0 → y ≠ 0 → ‖x‖ = ‖y‖ → f x = f y := by
  obtain ⟨f,hf0,hfc,hfi,hdecomp,hinv⟩ := ht.exists_rotation_invariant_density hβ
  refine ⟨f,hf0,hfc,hfi,hdecomp,?_⟩
  intro x y hx hy hxy
  let O : Space ≃ₗᵢ[ℝ] Space :=
    (Submodule.span ℝ ({x-y} : Set Space))ᗮ.reflection
  have hOx : O x = y := by
    exact Submodule.reflection_sub hxy
  have hfx : f (O x) = f x := hinv O x hx
  have hfyx : f y = f x := by
    simpa only [hOx] using hfx
  exact hfyx.symm



end IsingScaling
end
end

/-! Source 69 · MathlibProbe.IsingTangentExistence. -/
section
/-! Compactness of the original untruncated lattice measures. Keeping the
entire unit-ball restriction as a finite measure accounts for any mass
concentrating at the origin. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal CompactlySupported
namespace IsingScaling.Packet

private theorem in_cube_of_scaled {r N : ℕ} (hr : 0<r) {D : ℝ} {x : Site}
    (h : ‖scaledSite r x‖ ≤ D) (hN : D*(r:ℝ) ≤ N) : x ∈ cube N := by
  apply Fintype.mem_piFinset.2
  intro i
  have hi := (PiLp.norm_apply_le (scaledSite r x) i).trans h
  change |(x i:ℝ)/(r:ℝ)| ≤ D at hi
  have hp : 0<(r:ℝ) := by exact_mod_cast hr
  rw [abs_div,abs_of_pos hp] at hi
  have hlt := abs_le.mp (((div_le_iff₀ hp).1 hi).trans hN)
  exact Finset.mem_Icc.2 ⟨by exact_mod_cast hlt.1,by exact_mod_cast hlt.2⟩

private theorem ball_mass_bound {g : Site → ℝ} {r N : ℕ} (hr : 0<r)
    {D : ℝ} (hN : D*(r:ℝ) ≤ N) :
    twoPointMeasure g r (Metric.closedBall 0 D) ≤
      ∑ k ∈ cube N, ENNReal.ofReal (g k/susceptibility g r) := by
  let S := Metric.closedBall (0:Space) D
  let a (k : Site) := ENNReal.ofReal (g k/susceptibility g r)
  have he : (twoPointMeasure g r) S = ∑' k : Site, a k * (Measure.dirac (scaledSite r k)) S := by
    rw [twoPointMeasure,Measure.sum_apply _ Metric.isClosed_closedBall.measurableSet]
    rfl
  rw [he,tsum_eq_sum (s:=cube N) (fun k hk => ?_)]
  · apply Finset.sum_le_sum
    intro k _
    by_cases hx : scaledSite r k ∈ S <;>
      simp [hx,a]
  · have hx : scaledSite r k ∉ S := fun h =>
      hk (in_cube_of_scaled hr (by simpa [S,Metric.mem_closedBall] using h) hN)
    simp [hx]

theorem finite_on_compacts_twoPointMeasure (g : Site → ℝ) {r : ℕ} (hr : 0<r) :
    IsFiniteMeasureOnCompacts (twoPointMeasure g r) := by
  constructor
  intro K hK
  obtain ⟨D,hD⟩ := hK.exists_bound_of_continuousOn (f:=id) continuous_id.continuousOn
  have hs : K ⊆ Metric.closedBall 0 D := fun v hv => by simpa [Metric.mem_closedBall] using hD v hv
  have h := ball_mass_bound (g:=g) (N:=⌈D*(r:ℝ)⌉₊) hr (Nat.le_ceil _)
  exact ((measure_mono hs).trans h).trans_lt (ENNReal.sum_lt_top.mpr (fun _ _ => ENNReal.ofReal_lt_top))

theorem unitBall_mass_twoPointMeasure {g : Site → ℝ} (hg : ∀ x,0≤g x) {r : ℕ}
    (hr : 0<r) (hχ : 0<susceptibility g r) :
    twoPointMeasure g r (Metric.closedBall 0 1) ≤ 1 := by
  have h := ball_mass_bound (g:=g) (N:=r) hr (D:=1) (by simp)
  refine h.trans ?_
  rw [←ENNReal.ofReal_sum_of_nonneg (fun k _ => div_nonneg (hg k) hχ.le),←Finset.sum_div]
  change ENNReal.ofReal (susceptibility g r/susceptibility g r) ≤ 1
  simp [hχ.ne']

private def innerBump : ContDiffBump (0:Space) := ⟨1/2,1,by norm_num,by norm_num⟩
private def coreLaw (g : Site → ℝ) (r : ℕ) : Measure Space :=
  (twoPointMeasure g r).withDensity (fun x => ENNReal.ofReal (innerBump x))

private theorem coreLaw_le (g : Site → ℝ) (r : ℕ) :
    coreLaw g r ≤ (twoPointMeasure g r).restrict (Metric.closedBall 0 1) := by
  rw [←withDensity_indicator_one Metric.isClosed_closedBall.measurableSet]
  apply withDensity_mono (.of_forall (fun x => ?_))
  by_cases hx : x ∈ Metric.closedBall (0:Space) 1
  · simp only [indicator_of_mem hx,Pi.one_apply]
    exact ENNReal.ofReal_le_one.mpr innerBump.le_one
  · have he : innerBump x = 0 := innerBump.zero_of_le_dist (by
      change 1 ≤ dist x 0; exact le_of_lt (not_le.mp hx))
    simp [hx,he]

private theorem coreLaw_compact {g : Site → ℝ} (hg : ∀ x,0≤g x) {r : ℕ}
    (hr : 0<r) (hχ : 0<susceptibility g r) :
    coreLaw g r univ ≤ 1 ∧ coreLaw g r (Metric.closedBall 0 1)ᶜ = 0 := by
  constructor
  · exact ((coreLaw_le g r) univ).trans (by simpa using unitBall_mass_twoPointMeasure hg hr hχ)
  · apply le_antisymm _ bot_le
    exact ((coreLaw_le g r) _).trans (by rw [Measure.restrict_apply Metric.isClosed_closedBall.measurableSet.compl]; simp)

private def outsideTest (φ : C_c(Space,ℝ)) : C_c(Space,ℝ) :=
  ⟨⟨fun x => φ x*(1-innerBump x),φ.continuous.mul (continuous_const.sub innerBump.continuous)⟩,
    φ.hasCompactSupport.mul_right⟩

private theorem outsideTest_away (φ : C_c(Space,ℝ)) : 0 ∉ tsupport (outsideTest φ) := by
  rw [notMem_tsupport_iff_eventuallyEq]
  filter_upwards [innerBump.eventuallyEq_one] with x hx
  change φ x * (1-innerBump x) = 0
  change innerBump x=1 at hx
  simp [hx]

/-- The core part is a finite, tight family on the *entire* unit ball.
The exterior part converges by the off-origin grid limit. -/
theorem OffOriginLimit.extract_vague {g : Site → ℝ} (hg : ∀ x,0≤g x)
    {R : ℕ → ℕ} (hR : Tendsto R atTop atTop) (hpos : ∀ n,0<R n) (hχ : ∀ n,0<susceptibility g (R n))
    {f : Space → ℝ} (hsp : OffOriginLimit g R f) :
    ∃ (u : ℕ → ℕ) (μ : Measure Space), StrictMono u ∧ IsLocallyFiniteMeasure μ ∧
      ∀ φ : C_c(Space,ℝ), Tendsto (fun n => ∫ x, φ x ∂twoPointMeasure g (R (u n)))
        atTop (𝓝 (∫ x, φ x ∂μ)) := by
  classical
  let K := Metric.closedBall (0:Space) 1
  have H n := coreLaw_compact hg (hpos n) (hχ n)
  let η (n : ℕ) : FiniteMeasure Space :=
    ⟨coreLaw g (R n),⟨(H n).1.trans_lt (by simp)⟩⟩
  have hmem n : (η n).mass ≤ 1 ∧ (η n) Kᶜ = 0 := by
    constructor
    · change (coreLaw g (R n) univ).toNNReal ≤ 1
      exact_mod_cast ENNReal.toNNReal_mono (by simp : (1:ℝ≥0∞)≠⊤) (H n).1
    · change (coreLaw g (R n) Kᶜ).toNNReal = 0
      rw [(H n).2]; rfl
  let p (n : ℕ) : ProbabilityMeasure Space := if η n = 0 then
    ⟨Measure.dirac (0:Space),inferInstance⟩ else (η n).normalize
  have hp (n) : p n Kᶜ = 0 := by
    by_cases h : η n = 0
    · have he : p n = ⟨Measure.dirac (0:Space),inferInstance⟩ := if_pos h
      rw [he]
      change ((Measure.dirac (0:Space)) Kᶜ).toNNReal = 0
      simp [K]
    · have he : p n = (η n).normalize := if_neg h
      rw [he,FiniteMeasure.normalize_eq_of_nonzero _ h, (hmem n).2,mul_zero]
  have he (n) : (η n).mass • (p n).toFiniteMeasure = η n := by
    by_cases h : η n = 0
    · simp [h]
    · have he : p n = (η n).normalize := if_neg h
      rw [he]
      exact (η n).self_eq_mass_smul_normalize.symm
  have hK := isCompact_setOf_probabilityMeasure_mass_eq_compl_isCompact_le
    (E:=Space) (u:=fun _ => 0) (K:=fun _ => K) tendsto_const_nhds
    (fun _ => isCompact_closedBall (0:Space) 1) (Or.inl inferInstance)
  obtain ⟨p₀,_,v,hv,hp₀⟩ := hK.tendsto_subseq (x:=p) (fun n _ => (hp n).le)
  obtain ⟨a,_,s,hs,ha⟩ := (isCompact_Icc (a:=(0:ℝ≥0)) (b:=1)).tendsto_subseq
    (x:=fun n => (η (v n)).mass) (fun n => ⟨bot_le,(hmem _).1⟩)
  let u := v ∘ s
  have hu := hv.comp hs
  let ν := a • p₀.toFiniteMeasure
  have hweak : Tendsto (fun n => η (u n)) atTop (𝓝 ν) := by
    have hp₁ := ProbabilityMeasure.toFiniteMeasure_continuous.continuousAt.tendsto.comp
      (hp₀.comp hs.tendsto_atTop)
    exact (ha.smul hp₁).congr (fun n => he (u n))
  let F x := max (f x) 0
  have hspF : OffOriginLimit g R F := by
    intro x hx q hq
    have hl := hsp x hx q hq
    have hp : 0 ≤ f x := ge_of_tendsto hl (Eventually.of_forall fun n =>
      mul_nonneg (div_nonneg (by positivity) (hχ n).le) (hg _))
    simpa only [F,max_eq_left hp] using hl
  let L x := (1-innerBump x)*F x
  have hfc := hspF.continuousOn hR
  have hfm := measurable_of_continuousOn_compl_singleton 0 hfc
  have hL : Measurable L := (measurable_const.sub innerBump.continuous.measurable).mul hfm
  have hLn (x) : 0 ≤ L x := mul_nonneg (sub_nonneg.mpr innerBump.le_one) (le_max_right ..)
  let ζ := volume.withDensity (fun x => ENNReal.ofReal (L x))
  have hloc := offOrigin_locallyIntegrable hg hR hχ hfc hspF
  let : IsFiniteMeasureOnCompacts ζ := ⟨fun T hT => by
    change volume.withDensity _ T < ⊤
    rw [withDensity_apply _ hT.measurableSet]
    apply lt_of_le_of_lt (lintegral_mono (f:=fun x=>ENNReal.ofReal (L x))
      (g:=fun x=>‖F x‖ₑ) (fun x => ?_)) (hloc.integrableOn_isCompact hT).hasFiniteIntegral
    exact (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (le_max_right ..) (sub_le_self _ innerBump.nonneg))).trans
      (Real.ofReal_le_enorm _)⟩
  let : IsFiniteMeasureOnCompacts ((ν : Measure Space)+ζ) := ⟨fun T hT => by
    rw [Measure.add_apply]; exact ENNReal.add_lt_top.mpr ⟨measure_lt_top _ _,hT.measure_lt_top⟩⟩
  refine ⟨u,(ν : Measure Space)+ζ,hu,inferInstance,?_⟩
  intro φ
  have hin : Tendsto (fun n => ∫ x, φ x ∂coreLaw g (R (u n))) atTop (𝓝 (∫ x, φ x ∂ν)) :=
    (FiniteMeasure.continuous_integral_boundedContinuousFunction φ.toBoundedContinuousFunction).continuousAt.tendsto.comp hweak
  have hout := (offOrigin_test_tendsto hg hR hχ hfc hspF (outsideTest φ) (outsideTest_away φ)).comp hu.tendsto_atTop
  have hiζ : Integrable φ ζ := φ.integrable
  have hz : (∫ x, φ x ∂ζ) = ∫ x, F x * (outsideTest φ) x := by
    change (∫ x, φ x ∂volume.withDensity _) = _
    rw [integral_withDensity_eq_integral_toReal_smul hL.ennreal_ofReal (.of_forall (fun _ => ENNReal.ofReal_lt_top))]
    simp only [ENNReal.toReal_ofReal (hLn _),smul_eq_mul]
    apply integral_congr_ae (.of_forall (fun x => ?_))
    change (1-innerBump x)*F x*φ x = F x*(φ x*(1-innerBump x))
    ring
  rw [integral_add_measure φ.integrable hiζ,hz]
  apply (hin.add hout).congr
  intro n
  let r := R (u n)
  let m := twoPointMeasure g r
  let : IsFiniteMeasureOnCompacts m := finite_on_compacts_twoPointMeasure g (hpos (u n))
  change (∫ x, φ x ∂m.withDensity _) + (∫ x, outsideTest φ x ∂m) = _
  rw [integral_withDensity_eq_integral_toReal_smul innerBump.continuous.measurable.ennreal_ofReal
    (.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal innerBump.nonneg,smul_eq_mul]
  have hb : Integrable (fun x => innerBump x * φ x) m := φ.integrable.bdd_mul
    innerBump.continuous.aestronglyMeasurable (.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg innerBump.nonneg]; exact innerBump.le_one)
  rw [←integral_add hb (outsideTest φ).integrable]
  apply integral_congr_ae (.of_forall (fun x => ?_))
  change innerBump x*φ x+φ x*(1-innerBump x)=φ x
  ring

/-- Every diverging physical scale sequence admits a locally finite
two-point tangent with a common convergent off-origin profile. -/
theorem extract_physical_tangent {β g} (hg : IsFreeTwoPoint β g) (hβ : 0≤β)
    {R : ℕ → ℕ} (hR : Tendsto R atTop atTop) :
    ∃ (u : ℕ → ℕ) (μ : Measure Space) (f : Space → ℝ), StrictMono u ∧
      IsLocallyFiniteMeasure μ ∧ OffOriginLimit g (R ∘ u) f ∧
      ∀ φ : C_c(Space,ℝ), Tendsto (fun n => ∫ x, φ x ∂twoPointMeasure g (R (u n)))
        atTop (𝓝 (∫ x, φ x ∂μ)) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hR.eventually_ge_atTop 1)
  let v (n : ℕ) := N+n
  have hv : StrictMono v := fun _ _ h => Nat.add_lt_add_left h _
  have hRv := hR.comp hv.tendsto_atTop
  obtain ⟨u,f,hu,hsp⟩ := exists_offOriginLimit hg hβ hRv
  have H : Tendsto ((R ∘ v) ∘ u) atTop atTop := hRv.comp hu.tendsto_atTop
  obtain ⟨hn,hχ⟩ := hg.positive_cube_mass hβ
  obtain ⟨w,μ,hw,hm,hlim⟩ := hsp.extract_vague hn H
    (fun n => hN _ (Nat.le_add_right N (u n))) (fun n => hχ _)
  exact ⟨(v ∘ u) ∘ w,μ,f,(hv.comp hu).comp hw,hm,hsp.subseq H hw,hlim⟩


end IsingScaling.Packet

namespace IsingScaling

/-- Every prescribed sequence of diverging scales for the free cubic Ising
two-point function has a nonzero, orthogonally invariant vague limit along
a subsequence. All orthogonal maps act on the same limit measure. -/
theorem exists_rotation_invariant_tangent {β : ℝ} (hβ : 0 ≤ β)
    {R : ℕ → ℕ} (hR : Tendsto R atTop atTop) :
    ∃ (u : ℕ → ℕ) (μ : Measure Space), StrictMono u ∧ IsLocallyFiniteMeasure μ ∧ μ ≠ 0 ∧
      (∀ φ : C_c(Space, ℝ),
        Tendsto (fun n => ∫ x, φ x ∂twoPointMeasure (thermodynamicTwoPoint β) (R (u n)))
          atTop (𝓝 (∫ x, φ x ∂μ))) ∧
      (∀ O : Space ≃ₗᵢ[ℝ] Space, μ.map O = μ) := by
  have hg := thermodynamicTwoPoint_isLimit hβ
  obtain ⟨u, μ, _, hu, hfin, _, hlim⟩ := Packet.extract_physical_tangent hg hβ hR
  let : IsLocallyFiniteMeasure μ := hfin
  obtain ⟨hn, hχ⟩ := hg.positive_cube_mass hβ
  have ht : IsTwoPointTangent β μ :=
    ⟨thermodynamicTwoPoint β, R ∘ u, hg, hn, fun n => hχ (R (u n)),
      hR.comp hu.tendsto_atTop, hlim⟩
  exact ⟨u, μ, hu, hfin, ht.ne_zero, hlim, ht.rotation_invariant hβ⟩



/-- For every fixed compactly supported continuous test, rotating the
argument changes its susceptibility-normalized thermodynamic two-point
integral by a quantity tending to zero along all integer scales. -/
theorem thermodynamicTwoPoint_rotated_test_difference {β : ℝ} (hβ : 0 ≤ β)
    (φ : C_c(Space, ℝ)) (O : Space ≃ₗᵢ[ℝ] Space) :
    Tendsto (fun r : ℕ =>
      (∫ x, φ (O x) ∂twoPointMeasure (thermodynamicTwoPoint β) r) -
      (∫ x, φ x ∂twoPointMeasure (thermodynamicTwoPoint β) r)) atTop (𝓝 0) := by
  apply tendsto_of_subseq_tendsto
  intro R hR
  obtain ⟨u, μ, _, _, _, hlim, hrot⟩ := exists_rotation_invariant_tangent hβ hR
  let φO := φ.comp O.toHomeomorph.toCocompactMap
  have heq : (∫ x, φ (O x) ∂μ) = ∫ x, φ x ∂μ := by
    calc _ = ∫ x, φ x ∂μ.map O :=
          (integral_map O.continuous.aemeasurable φ.continuous.aestronglyMeasurable).symm
         _ = _ := by rw [hrot O]
  have hlimO := hlim φO
  change Tendsto (fun n =>
      ∫ x, φ (O x) ∂twoPointMeasure (thermodynamicTwoPoint β) (R (u n)))
      atTop (𝓝 (∫ x, φ (O x) ∂μ)) at hlimO
  refine ⟨u, ?_⟩
  have hd := hlimO.sub (hlim φ)
  rw [heq] at hd
  simpa only [sub_self] using hd



/-- Bilinear two-point test functional obtained by evaluating two compact
tests on the same displacement variable is asymptotically orthogonally
invariant. This is a direct corollary of the kernel test statement above. -/
theorem thermodynamicTwoPoint_bilinear_test_difference {β : ℝ} (hβ : 0 ≤ β)
    (φ ψ : C_c(Space, ℝ)) (O : Space ≃ₗᵢ[ℝ] Space) :
    Tendsto (fun r : ℕ =>
      (∫ x, φ (O x) * ψ (O x) ∂twoPointMeasure (thermodynamicTwoPoint β) r) -
      (∫ x, φ x * ψ x ∂twoPointMeasure (thermodynamicTwoPoint β) r)) atTop (𝓝 0) := by
  let η : C_c(Space, ℝ) := φ * ψ
  have hη := thermodynamicTwoPoint_rotated_test_difference hβ η O
  change Tendsto (fun r : ℕ =>
      (∫ x, φ (O x) * ψ (O x) ∂twoPointMeasure (thermodynamicTwoPoint β) r) -
      (∫ x, φ x * ψ x ∂twoPointMeasure (thermodynamicTwoPoint β) r)) atTop (𝓝 0) at hη
  exact hη



end IsingScaling
end
end

/-! Source 70 · MathlibProbe.ModelPacketTangentExistence. -/
section
/-! Start from any sequence of diverging radii. Passing to a tail ensures
positive mesh sizes. The microscopic oscillation estimate produces a common
off-origin spatial profile, and tightness of the mass in the closed unit
ball retains its possible contact at zero. Taking a further subsequence
therefore gives a nonzero locally finite measure. The lattice packet and
angular proof applies to this very measure, including its contact mass.
-/

noncomputable section
open Filter MeasureTheory
open scoped Topology CompactlySupported
namespace IsingScaling.ModelPackets
open IsingRotation Packet SpatialEnvelope

theorem exists_rotational_tangent_of_localOscillation {g : Site → ℝ} {R : ℕ → ℕ} {delay : ℕ}
    (src : NormalizedPacketSource g R delay) (hn : ∀ z, 0 ≤ g z) (hb : ∀ z, g z ≤ 1)
    (hpos : StationaryPositive g) {C : ℝ} {D r₀ : ℕ}
    (hC : 0 ≤ C) (hD : 2 ≤ D) (hosc : LocalOscillation g C D r₀)
    (hR : Tendsto R atTop atTop) :
    ∃ (u : ℕ → ℕ) (μ : Measure Space) (f : Space → ℝ),
      StrictMono u ∧ IsLocallyFiniteMeasure μ ∧ μ ≠ 0 ∧ OffOriginLimit g (R ∘ u) f ∧
      (∀ φ : C_c(Space, ℝ), Tendsto (fun n => ∫ x, φ x ∂twoPointMeasure g (R (u n)))
        atTop (𝓝 (∫ x, φ x ∂μ))) ∧
      ∀ O : Space ≃ₗᵢ[ℝ] Space, μ.map O = μ ∧ ∀ x ≠ 0, f (O x) = f x := by
  have hsym (z : Site) : g (-z) = g z := src.cubic (Equiv.refl _) (fun _ => true) z
  have h0 : 0 < g 0 := by
    by_contra! h
    have hz (z : Site) : g z = 0 := le_antisymm ((le_origin_of_stationary hsym hpos z).trans h) (hn z)
    have H := src.cube_pos 0
    simp only [susceptibility,hz,Finset.sum_const_zero,lt_self_iff_false] at H
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hR.eventually_ge_atTop 1)
  let v (n : ℕ) := N+n
  have hv : StrictMono v := fun _ _ h => Nat.add_lt_add_left h _
  have hRv := hR.comp hv.tendsto_atTop
  obtain ⟨u,f,hu,hs⟩ := exists_spatial_limit_of_localOscillation hn hb h0 hsym hpos hC hD hosc hRv
  have hRu : Tendsto (R ∘ v ∘ u) atTop atTop := hRv.comp hu.tendsto_atTop
  obtain ⟨w,μ,hw,hm,hlim⟩ := hs.extract_vague hn hRu
    (fun n => hN _ (Nat.le_add_right N (u n))) (fun n => src.cube_pos _)
  let σ := (v ∘ u) ∘ w
  have hσ : StrictMono σ := (hv.comp hu).comp hw
  have hRσ := hR.comp hσ.tendsto_atTop
  let src' : NormalizedPacketSource g (R ∘ σ) delay :=
    ⟨src.moments,src.cubic,fun j => src.cube_pos (σ j)⟩
  have hs' : OffOriginLimit g (R ∘ σ) f := hs.subseq hRu hw
  letI : IsLocallyFiniteMeasure μ := hm
  exact ⟨σ,μ,f,hσ,hm,twoPointMeasure_vague_ne_zero hn src'.cube_pos hRσ hlim,hs',hlim,
    fun O => rotation_of_spatial_limit src' hn hRσ hlim hs' O⟩


end IsingScaling.ModelPackets
end
end

/-! Source 79 · MathlibProbe.RawLatticeAngularReadout. -/
section
/-! # Rotating two independently rounded original lattice points

For each subsequence extract the same off-origin spatial density and measure.
Their radiality identifies the limits at two rotated positions. Compactness of
a Euclidean annulus also allows both directions to move without converging.
The canonical free Potts kernel supplies the physical bond and site forms.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace IsingScaling.RawLatticeOscillation
open IsingRotation Packet SpatialEnvelope

/-- Direct comparison along the whole input sequence of scales with
independent rounding at the two nonzero macroscopic positions. -/
theorem angular_of_localOscillation {g : Site → ℝ} {R : ℕ → ℕ} {delay : ℕ}
    (src : NormalizedPacketSource g R delay) (hn : ∀ z, 0 ≤ g z) (hb : ∀ z, g z ≤ 1)
    (hpos : StationaryPositive g) {C : ℝ} {D r₀ : ℕ}
    (hC : 0 ≤ C) (hD : 2 ≤ D) (hosc : LocalOscillation g C D r₀)
    (hR : Tendsto R atTop atTop) (O : Space ≃ₗᵢ[ℝ] Space)
    {x : Space} (hx : x ≠ 0) {k l : ℕ → Site}
    (hk : Tendsto (fun n => scaledSite (R n) (k n)) atTop (𝓝 x))
    (hl : Tendsto (fun n => scaledSite (R n) (l n)) atTop (𝓝 (O x))) :
    Tendsto (fun n => normalization g (R n) * (g (k n)-g (l n))) atTop (𝓝 0) := by
  apply tendsto_of_subseq_tendsto
  intro a ha
  let src' : NormalizedPacketSource g (R ∘ a) delay :=
    ⟨src.moments,src.cubic,fun j => src.cube_pos (a j)⟩
  obtain ⟨b,μ,f,hb',_,_,hsp,_,rot⟩ := ModelPackets.exists_rotational_tangent_of_localOscillation
    src' hn hb hpos hC hD hosc (hR.comp ha)
  have hK := hsp x hx _ ((hk.comp ha).comp hb'.tendsto_atTop)
  have hOx := (map_ne_zero_iff O O.injective).2 hx
  have hL := hsp (O x) hOx _ ((hl.comp ha).comp hb'.tendsto_atTop)
  refine ⟨b,?_⟩
  simpa only [Function.comp_apply,mul_sub,(rot O).2 x hx,sub_self] using hK.sub hL

/-- Uniform annular readout. The two directions may vary; their Euclidean
radii differ by o(1) and the first stays away from the origin. -/
theorem annular_of_localOscillation {g : Site → ℝ} {R : ℕ → ℕ} {delay : ℕ}
    (src : NormalizedPacketSource g R delay) (hn : ∀ z, 0 ≤ g z) (hb : ∀ z, g z ≤ 1)
    (hpos : StationaryPositive g) {C : ℝ} {D r₀ : ℕ}
    (hC : 0 ≤ C) (hD : 2 ≤ D) (hosc : LocalOscillation g C D r₀)
    (hR : Tendsto R atTop atTop) {k l : ℕ → Site} {a B : ℝ} (ha : 0 < a)
    (hk : ∀ n, a ≤ ‖scaledSite (R n) (k n)‖ ∧ ‖scaledSite (R n) (k n)‖ ≤ B)
    (hl : ∀ n, ‖scaledSite (R n) (l n)‖ ≤ B)
    (hrad : Tendsto (fun n => ‖scaledSite (R n) (k n)‖ - ‖scaledSite (R n) (l n)‖)
      atTop (𝓝 0)) :
    Tendsto (fun n => normalization g (R n) * (g (k n) - g (l n))) atTop (𝓝 0) := by
  let K := Metric.closedBall (0:Space) B
  let V (n : ℕ) := (scaledSite (R n) (k n),scaledSite (R n) (l n))
  have hm (n : ℕ) : V n ∈ K ×ˢ K := by
    simpa only [Set.mem_prod,V,K,Metric.mem_closedBall,dist_zero_right] using And.intro (hk n).2 (hl n)
  apply tendsto_of_subseq_tendsto
  intro u hu
  obtain ⟨⟨x,y⟩,_,v,hv,hxy⟩ := ((isCompact_closedBall (0:Space) B).prod
    (isCompact_closedBall (0:Space) B)).tendsto_subseq (x:=V ∘ u) (fun n => hm _)
  have hseq := hu.comp hv.tendsto_atTop
  have hx := (continuous_fst.tendsto (x,y)).comp hxy
  have hy := (continuous_snd.tendsto (x,y)).comp hxy
  have hxpos : a ≤ ‖x‖ := ge_of_tendsto' hx.norm (fun n => (hk _).1)
  have hne : x ≠ 0 := norm_pos_iff.mp (ha.trans_le hxpos)
  have he : ‖x‖ = ‖y‖ := sub_eq_zero.mp (tendsto_nhds_unique (hx.norm.sub hy.norm) (hrad.comp hseq))
  let O := (Submodule.span ℝ ({x-y} : Set Space))ᗮ.reflection
  have hO : O x = y := Submodule.reflection_sub he
  let src' : NormalizedPacketSource g (R ∘ u ∘ v) delay :=
    ⟨src.moments,src.cubic,fun j => src.cube_pos (u (v j))⟩
  refine ⟨v,angular_of_localOscillation src' hn hb hpos hC hD hosc (hR.comp hseq) O hne hx ?_⟩
  rw [hO]
  exact hy

/-- An additive angular readout becomes a genuine quotient statement when
the comparison point has a positive susceptibility-normalized lower bound. -/
theorem quotient_of_normalized_defect {g : Site → ℝ} {R : ℕ → ℕ} {k l : ℕ → Site}
    (h : Tendsto (fun n => normalization g (R n) * (g (k n) - g (l n))) atTop (𝓝 0))
    {c : ℝ} (hc : 0 < c)
    (hf : ∀ᶠ n in atTop, c ≤ normalization g (R n) * g (k n)) :
    Tendsto (fun n => g (l n)/g (k n)) atTop (𝓝 1) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hu : Tendsto (fun n => |normalization g (R n) * (g (k n)-g (l n))| / c) atTop (𝓝 0) := by
    simpa only [abs_zero,zero_div] using h.abs.div_const c
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun _ => dist_nonneg)
  filter_upwards [hf] with n hn
  let A := normalization g (R n)
  let a := g (k n)
  let b := g (l n)
  have hp : 0 < A*a := hc.trans_le hn
  have hA : A ≠ 0 := left_ne_zero_of_mul hp.ne'
  have ha : a ≠ 0 := right_ne_zero_of_mul hp.ne'
  have he : b/a-1 = -(A*(a-b))/(A*a) := by field_simp [hA,ha]; ring
  change dist (b/a) 1 ≤ |A*(a-b)| / c
  rw [Real.dist_eq,he,abs_div,abs_neg,abs_of_pos hp]
  exact div_le_div_of_nonneg_left (abs_nonneg _) hc hn

end IsingScaling.RawLatticeOscillation
end
end

/-! Source 88 · MathlibProbe.AbstractKernelPointwise. -/
section
/-! # Theorem A' : the pointwise lattice comparison for an abstract kernel

Hypotheses: `|g| ≤ 1`, `g ≥ 0`, `g 0 > 0`, cubic symmetry, positive
definiteness, the two site-mirror forms and the axial bond-mirror form.
No Gibbs measure enters.  This is the composition of the package lemmas
`gridPacket_spectrum_of_site_reflection`, `localOscillation_of_site_bond`
and `angular_of_localOscillation`. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace IsingScaling.AbstractKernel
open IsingRotation Packet SpatialEnvelope RawLatticeOscillation

private theorem zero_mem (L : ℕ) : (0 : Site) ∈ cube L := by
  simp [cube, Fintype.mem_piFinset]

theorem susceptibility_pos {g : Site → ℝ} (hn : ∀ z, 0 ≤ g z) (h0 : 0 < g 0) (R : ℕ) :
    0 < susceptibility g R :=
  h0.trans_le (Finset.single_le_sum (fun z _ => hn z) (zero_mem R))

theorem raw_angular {g : Site → ℝ} (hb : ∀ z, |g z| ≤ 1) (hn : ∀ z, 0 ≤ g z)
    (h0 : 0 < g 0) (hc : CubicKernel g) (hpos : StationaryPositive g)
    (haxis : SiteReflectedPositive g (fun v => v 0)
      (signedPerm (Equiv.refl _) (fun l => decide (l = 0))))
    (hdiag : SiteReflectedPositive g (fun v => v 0 - v 1)
      (signedPerm (Equiv.swap 0 1) (fun _ => false)))
    (bond : AxialBondForm g)
    {R : ℕ → ℕ} (hR : Tendsto R atTop atTop) (O : Space ≃ₗᵢ[ℝ] Space)
    {x : Space} (hx : x ≠ 0) {k l : ℕ → Site}
    (hk : Tendsto (fun n => scaledSite (R n) (k n)) atTop (𝓝 x))
    (hl : Tendsto (fun n => scaledSite (R n) (l n)) atTop (𝓝 (O x))) :
    Tendsto (fun n => normalization g (R n) * (g (k n) - g (l n))) atTop (𝓝 0) := by
  have src : NormalizedPacketSource g R :=
    ⟨fun d {_} _ c x y => gridPacket_spectrum_of_site_reflection hb haxis hdiag d c x y,
      hc, fun n => susceptibility_pos hn h0 (R n)⟩
  have forms (d : PacketNormal) :
      SiteReflectedPositive g (NormalDifference.tip d) (NormalDifference.refl d) := by
    cases d with
    | axis =>
      have he : NormalDifference.refl .axis =
          signedPerm (Equiv.refl _) (fun i => decide (i = 0)) := by
        funext z i; fin_cases i <;> rfl
      rw [he]
      intro ι _ x hx c
      exact haxis x hx c
    | faceDiagonal =>
      have he : NormalDifference.refl .faceDiagonal =
          signedPerm (Equiv.swap 0 1) (fun _ => false) := by
        funext z i; fin_cases i <;> rfl
      rw [he]
      intro ι _ x hx c
      exact hdiag x hx c
  exact angular_of_localOscillation src hn (fun z => (le_abs_self _).trans (hb z)) hpos
    (by norm_num : 0 ≤ (96:ℝ)) (by norm_num : 2 ≤ (16:ℕ))
    (localOscillation_of_site_bond hb hc forms bond) hR O hx hk hl

end IsingScaling.AbstractKernel
end
end
