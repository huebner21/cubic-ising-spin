import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Rigidity at a spectral maximum

This module works with the normalized density G(p) = |p|² F(p). On each
admissible line, a is the squared transverse distance and b t² the squared
longitudinal distance. The argument uses a finite difference of two
Stieltjes transforms, so it does not differentiate under the integral.
-/

namespace StrictIsing
open MeasureTheory Set Filter
noncomputable section

def response (a u s : ℝ) : ℝ := (u+a)/(u+s)

private theorem response_integrable (μ : Measure ℝ) [IsFiniteMeasure μ]
    {a u : ℝ} (ha : 0 < a) (hu : 0 < u) (hs : ∀ᵐ s ∂μ, 0 < s) :
    Integrable (response a u) μ := by
  refine (integrable_const ((u+a)/u)).mono' ?_ ?_
  · exact (measurable_const.div (measurable_const.add measurable_id)).aestronglyMeasurable
  · filter_upwards [hs] with s h
    change ‖(u+a)/(u+s)‖ ≤ (u+a)/u
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact div_le_div_of_nonneg_left (by positivity) hu (by linarith)

theorem response_difference {a u v s : ℝ} (ha : 0 < a)
    (hv : 0 < v) (huv : v < u) (hs : 0 < s) :
    response a v s - 1 - (u+a)/(v+a) * (response a u s - 1) =
      (u-v)*(a-s)^2 / ((v+s)*(v+a)*(u+s)) := by
  have hu : 0 < u := hv.trans huv
  unfold response
  field_simp
  ring

/-- At a positive frequency attaining the envelope, a single smaller
frequency suffices to pin the entire measure to the transverse eigenvalue. -/
theorem spectral_support {μ : Measure ℝ} [IsFiniteMeasure μ]
    {a u v M : ℝ} (ha : 0 < a) (hv : 0 < v) (huv : v < u)
    (hs : ∀ᵐ s ∂μ, 0 < s) (hm : μ.real univ ≤ M)
    (hmax : ∫ s, response a u s ∂μ = M)
    (hsmall : ∫ s, response a v s ∂μ ≤ M) :
    μ.real univ = M ∧ ∀ᵐ s ∂μ, s = a := by
  have hu := hv.trans huv
  let d := (u+a)/(v+a)
  have hd : 1 < d := (one_lt_div (by positivity : 0 < v+a)).mpr (by linarith)
  let D := fun s => response a v s - 1 - d * (response a u s - 1)
  have Iu := response_integrable μ ha hu hs
  have Iv := response_integrable μ ha hv hs
  have I1 : Integrable (fun _ : ℝ => (1:ℝ)) μ := integrable_const 1
  have ID : Integrable D μ := (Iv.sub I1).sub ((Iu.sub I1).const_mul d)
  have hD : 0 ≤ᵐ[μ] D := by
    filter_upwards [hs] with s h
    change 0 ≤ response a v s - 1 - (u+a)/(v+a) * (response a u s - 1)
    rw [response_difference ha hv huv h]
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr huv.le) (sq_nonneg _)) (by positivity)
  have IU : Integrable (fun s => response a u s - 1) μ := Iu.sub I1
  have IV : Integrable (fun s => response a v s - 1) μ := Iv.sub I1
  have hInt : (∫ s, D s ∂μ) =
      (∫ s, response a v s ∂μ) - μ.real univ - d * (M - μ.real univ) := by
    unfold D
    rw [integral_sub IV (IU.const_mul d), integral_const_mul,
        integral_sub Iv I1, integral_sub Iu I1, hmax, integral_const, smul_eq_mul, mul_one]
  have hle : (∫ s, D s ∂μ) ≤ 0 := by
    rw [hInt]
    linarith [mul_nonneg (sub_nonneg.mpr hd.le) (sub_nonneg.mpr hm)]
  have heq := (integral_eq_zero_iff_of_nonneg_ae hD ID).mp
    (le_antisymm hle (integral_nonneg_of_ae hD))
  have hsupp : ∀ᵐ s ∂μ, s = a := by
    filter_upwards [hs, heq] with s h he
    change response a v s - 1 - (u+a)/(v+a) * (response a u s - 1) = 0 at he
    rw [response_difference ha hv huv h] at he
    by_contra hne
    have hpos : 0 < (u-v)*(a-s)^2 / ((v+s)*(v+a)*(u+s)) :=
      div_pos (mul_pos (sub_pos.mpr huv)
        (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hne)))) (by positivity)
    exact hpos.ne' he
  refine ⟨?_, hsupp⟩
  have hconst : response a u =ᵐ[μ] fun _ => (1:ℝ) := by
    filter_upwards [hsupp] with s h
    simp [response, h, (by positivity : u+a ≠ 0)]
  rw [integral_congr_ae hconst, integral_const, smul_eq_mul, mul_one] at hmax
  exact hmax

/-- The normalized directional Stieltjes representation, with arbitrary
positive speed squared b. Only continuity is required at the origin. -/
def StieltjesLine (M a b : ℝ) (G : ℝ → ℝ) : Prop :=
  ContinuousAt G 0 ∧ ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ (∀ᵐ s ∂μ, 0 < s) ∧
  μ.real univ ≤ M ∧ ∀ t : ℝ, t ≠ 0 → G t = ∫ s, response a (b*t^2) s ∂μ

/-- Rigidity on a whole line, including its closest point to the origin. -/
theorem StieltjesLine.rigid {M a b t₀ : ℝ} {G : ℝ → ℝ}
    (line : StieltjesLine M a b G) (ha : 0 < a) (hb : 0 < b)
    (bound : ∀ t, G t ≤ M) (ht : t₀ ≠ 0) (hit : G t₀ = M) :
    ∀ t, G t = M := by
  obtain ⟨hc, μ, hfin, hs, hm, repr⟩ := line
  letI : IsFiniteMeasure μ := hfin
  have ht' : t₀ / 2 ≠ 0 := div_ne_zero ht (by norm_num)
  have hv : 0 < b * (t₀ / 2)^2 := mul_pos hb (sq_pos_of_ne_zero ht')
  have huv : b * (t₀ / 2)^2 < b * t₀^2 :=
    mul_lt_mul_of_pos_left (by nlinarith [sq_pos_of_ne_zero ht]) hb
  obtain ⟨mass, supp⟩ := spectral_support ha hv huv hs hm
    ((repr _ ht).symm.trans hit) ((repr _ ht').symm.le.trans (bound _))
  have uniform : ∀ t : ℝ, t ≠ 0 → G t = M := by
    intro t h
    have hconst : response a (b*t^2) =ᵐ[μ] fun _ => (1:ℝ) := by
      filter_upwards [supp] with s hsa
      simp [response, hsa, (by positivity : b*t^2+a ≠ 0)]
    rw [repr _ h, integral_congr_ae hconst, integral_const, smul_eq_mul, mul_one, mass]
  intro t
  by_cases h : t = 0
  · subst t
    haveI : (nhdsWithin (0:ℝ) (Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    have he : (fun _ => M) =ᶠ[nhdsWithin (0:ℝ) (Ioi 0)] G := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact (uniform x (ne_of_gt hx)).symm
    exact tendsto_nhds_unique (tendsto_nhdsWithin_of_tendsto_nhds hc.tendsto)
      (tendsto_const_nhds.congr' he)
  · exact uniform t h

/-- Only one axis and one diagonal family are needed after cubic symmetry.
G is the density multiplied by the squared Euclidean norm. -/
structure CubicSpectrum (G : ℝ → ℝ → ℝ → ℝ) (M : ℝ) : Prop where
  swap12 : ∀ x y z, G x y z = G y x z
  swap23 : ∀ x y z, G x y z = G x z y
  flip1 : ∀ x y z, G x y z = G (-x) y z
  upper : ∀ x y z, G x y z ≤ M
  axis : ∀ y z : ℝ, 0 < y^2+z^2 →
    StieltjesLine M (y^2+z^2) 1 (fun t => G t y z)
  diagonal : ∀ w z : ℝ, 0 < 2*w^2+z^2 →
    StieltjesLine M (2*w^2+z^2) 2 (fun t => G (t+w) (t-w) z)

namespace CubicSpectrum

variable {G : ℝ → ℝ → ℝ → ℝ} {M : ℝ}

theorem axis_hit (S : CubicSpectrum G M) {x y z : ℝ}
    (hne : 0 < x^2+y^2+z^2) (hit : G x y z = M) :
    ∃ a : ℝ, a ≠ 0 ∧ G a 0 0 = M := by
  by_cases hz : z = 0
  · subst z
    by_cases hy : y = 0
    · subst y
      exact ⟨x, fun hx => by subst x; norm_num at hne, hit⟩
    refine ⟨y, hy, ?_⟩
    rw [S.swap12]
    by_cases hx : x = 0
    · exact hx ▸ hit
    have h : 0 < y^2+(0:ℝ)^2 := by simpa using sq_pos_of_ne_zero hy
    exact (S.axis _ _ h).rigid h (by norm_num) (fun _ => S.upper _ _ _) hx hit 0
  · have h : 0 < y^2+z^2 := by positivity
    have h' : G 0 y z = M := by
      by_cases hx : x = 0
      · exact hx ▸ hit
      exact (S.axis _ _ h).rigid h (by norm_num) (fun _ => S.upper _ _ _) hx hit 0
    have h'' : G y 0 z = M := (S.swap12 y 0 z).trans h'
    have h0 : G 0 0 z = M := by
      by_cases hy : y = 0
      · exact hy ▸ h''
      have hp : 0 < (0:ℝ)^2+z^2 := by simpa using sq_pos_of_ne_zero hz
      exact (S.axis _ _ hp).rigid hp (by norm_num) (fun _ => S.upper _ _ _) hy h'' 0
    exact ⟨z, hz, (S.swap12 z 0 0).trans ((S.swap23 0 z 0).trans h0)⟩

theorem along_diagonal (S : CubicSpectrum G M) {a z : ℝ} (ha : a ≠ 0)
    (hit : G a 0 z = M) (t : ℝ) : G (a+t) t z = M := by
  have ha' : a/2 ≠ 0 := div_ne_zero ha (by norm_num)
  have hp : 0 < 2*(a/2)^2+z^2 := by positivity
  have hs : G (a/2+a/2) (a/2-a/2) z = M := by
    rw [add_halves, sub_self, hit]
  have h := (S.diagonal _ _ hp).rigid hp (by norm_num) (fun _ => S.upper _ _ _)
    ha' hs (t+a/2)
  change G (t+a/2+a/2) (t+a/2-a/2) z = M at h
  convert h using 2 <;> ring

theorem plane_hit (S : CubicSpectrum G M) {a : ℝ} (ha : a ≠ 0)
    (hit : G a 0 0 = M) {x : ℝ} (hx : x ≠ 0) (y : ℝ) :
    G x y 0 = M := by
  have hp : 0 < a^2+(0:ℝ)^2 := by simpa using sq_pos_of_ne_zero ha
  have h2 : a+a ≠ 0 := by intro h; apply ha; linarith
  have hxa : G x a 0 = M := (S.axis _ _ hp).rigid hp (by norm_num)
    (fun _ => S.upper _ _ _) h2 (S.along_diagonal ha hit a) x
  have hpx : 0 < x^2+(0:ℝ)^2 := by simpa using sq_pos_of_ne_zero hx
  rw [S.swap12]
  exact (S.axis _ _ hpx).rigid hpx (by norm_num) (fun _ => S.upper _ _ _)
    ha ((S.swap12 a x 0).trans hxa) y

/-- Equality propagates from any one maximizing nonzero frequency to all
nonzero frequencies. There is no assumption of rotational invariance. -/
theorem rigidity (S : CubicSpectrum G M) {x₀ y₀ z₀ : ℝ}
    (hne : 0 < x₀^2+y₀^2+z₀^2) (hit : G x₀ y₀ z₀ = M)
    (x y z : ℝ) (hp : 0 < x^2+y^2+z^2) : G x y z = M := by
  obtain ⟨a, ha, h0⟩ := S.axis_hit hne hit
  have hgen : ∀ u : ℝ, u ≠ z → G u y z = M := by
    intro u hu
    have hd := sub_ne_zero.mpr hu
    have hstart := (S.swap23 (u-z) 0 y).trans (S.plane_hit ha h0 hd y)
    have h := S.along_diagonal hd hstart z
    rw [sub_add_cancel] at h
    exact (S.swap23 u y z).trans h
  by_cases hx : x = z
  · subst x
    by_cases hz : z = 0
    · subst z
      have hy : y ≠ 0 := by intro h; subst y; norm_num at hp
      exact (S.swap12 0 y 0).trans (S.plane_hit ha h0 hy 0)
    exact (S.flip1 z y z).trans (hgen (-z) (fun h => hz (by linarith)))
  exact hgen x hx

end CubicSpectrum

/-- Conclusion in the original Fourier normalization. -/
theorem coulomb_density {F : ℝ → ℝ → ℝ → ℝ} {M x₀ y₀ z₀ : ℝ}
    (S : CubicSpectrum (fun x y z => (x^2+y^2+z^2) * F x y z) M)
    (hne : 0 < x₀^2+y₀^2+z₀^2)
    (hit : (x₀^2+y₀^2+z₀^2) * F x₀ y₀ z₀ = M)
    (x y z : ℝ) (hp : 0 < x^2+y^2+z^2) :
    F x y z = M / (x^2+y^2+z^2) := by
  rw [eq_div_iff hp.ne', mul_comm]
  exact S.rigidity hne hit x y z hp


/-- Unit sphere of the frequency coordinates. -/
def frequencySphere : Set (ℝ × ℝ × ℝ) :=
  {p | p.1^2+p.2.1^2+p.2.2^2 = 1}

theorem frequencySphere_compact : IsCompact frequencySphere := by
  let I : Set ℝ := Icc (-1) 1
  have hc : IsCompact I := isCompact_Icc
  have hs : IsClosed frequencySphere := by
    unfold frequencySphere
    exact isClosed_eq (by fun_prop) continuous_const
  have hb : frequencySphere ⊆ I ×ˢ I ×ˢ I := by
    rintro ⟨x, y, z⟩ h
    change x^2+y^2+z^2 = 1 at h
    have mem : ∀ t : ℝ, t^2 ≤ 1 → t ∈ I := fun t ht =>
      abs_le.mp ((sq_le_one_iff_abs_le_one _).mp ht)
    exact ⟨mem x (by nlinarith [sq_nonneg y, sq_nonneg z]),
      mem y (by nlinarith [sq_nonneg x, sq_nonneg z]),
      mem z (by nlinarith [sq_nonneg x, sq_nonneg y])⟩
  exact (hc.prod (hc.prod hc)).of_isClosed_subset hs hb

/-- Conditions on a nontrivial compact family of Fourier densities, in
the normalization G(p) = |p|² F(p). The dilation action need not be continuous. -/
structure SpectralFamily {ι : Type*} [TopologicalSpace ι]
    (G : ι → ℝ → ℝ → ℝ → ℝ) : Prop where
  continuous : ContinuousOn (fun p : ι × ℝ × ℝ × ℝ => G p.1 p.2.1 p.2.2.1 p.2.2.2)
                (univ ×ˢ frequencySphere)
  pos : ∃ i x y z, 0 < x^2+y^2+z^2 ∧ 0 < G i x y z
  vanish : ∀ i, G i 0 0 0 = 0
  scale : ∀ i (t : ℝ), 0 < t → ∃ j, ∀ x y z, G j x y z = G i (t*x) (t*y) (t*z)

/-- All frequency maxima are controlled by the unit sphere via dilation.
Compactness then yields an actual maximizer with positive height. -/
theorem SpectralFamily.maximum {ι : Type*} [TopologicalSpace ι] [CompactSpace ι]
    {G : ι → ℝ → ℝ → ℝ → ℝ} (H : SpectralFamily G) :
    ∃ i x y z, 0 < x^2+y^2+z^2 ∧ 0 < G i x y z ∧
      ∀ j u v w, G j u v w ≤ G i x y z := by
  obtain ⟨i₀, x₀, y₀, z₀, h₀, hpos⟩ := H.pos
  have hs : ((univ : Set ι) ×ˢ frequencySphere).Nonempty :=
    ⟨(i₀, 1, 0, 0), mem_univ _, by norm_num [frequencySphere]⟩
  obtain ⟨⟨i,x,y,z⟩, hmem, hmax⟩ :=
    (isCompact_univ.prod frequencySphere_compact).exists_isMaxOn hs H.continuous
  have hunit : x^2+y^2+z^2 = 1 := hmem.2
  have hu : ∀ j u v w, 0 < u^2+v^2+w^2 → G j u v w ≤ G i x y z := by
    intro j u v w h
    let r := Real.sqrt (u^2+v^2+w^2)
    have hr : 0 < r := Real.sqrt_pos.mpr h
    have hh : (u/r, v/r, w/r) ∈ frequencySphere := by
      change (u/r)^2+(v/r)^2+(w/r)^2 = 1
      rw [div_pow, div_pow, div_pow, ← add_div, ← add_div]
      exact (div_eq_iff (pow_ne_zero 2 hr.ne')).mpr (by rw [one_mul, Real.sq_sqrt h.le])
    obtain ⟨k, hk⟩ := H.scale j r hr
    have hbound : G k (u/r) (v/r) (w/r) ≤ G i x y z :=
      isMaxOn_iff.mp hmax (k, u/r, v/r, w/r) ⟨mem_univ _, hh⟩
    rw [hk, mul_div_cancel₀ _ hr.ne', mul_div_cancel₀ _ hr.ne', mul_div_cancel₀ _ hr.ne'] at hbound
    exact hbound
  have hm := lt_of_lt_of_le hpos (hu i₀ x₀ y₀ z₀ h₀)
  refine ⟨i,x,y,z, by linarith, hm, ?_⟩
  intro j u v w
  by_cases hp : 0 < u^2+v^2+w^2
  · exact hu j u v w hp
  have hd : u = 0 ∧ v = 0 ∧ w = 0 := by
    constructor
    · nlinarith [sq_nonneg v, sq_nonneg w]
    constructor
    · nlinarith [sq_nonneg u, sq_nonneg w]
    · nlinarith [sq_nonneg u, sq_nonneg v]
  rw [hd.1, hd.2.1, hd.2.2, H.vanish]
  exact hm.le

/-- The measure mass on a line is bounded by the supremum of the normalized
density. This argument uses only finite measure and the integral formula for
nonzero longitudinal frequency. -/
theorem line_mass_bound {a b M : ℝ} (ha : 0 < a) (hb : 0 < b)
    {μ : Measure ℝ} [IsFiniteMeasure μ] (hs : ∀ᵐ s ∂μ, 0 < s)
    (bound : ∀ t : ℝ, t ≠ 0 → ∫ s, response a (b*t^2) s ∂μ ≤ M) :
    μ.real univ ≤ M := by
  let T := fun n : ℕ => (n:ℝ)+1
  let U := fun n : ℕ => b * (T n)^2
  have ht (n : ℕ) : 0 < T n := by unfold T; positivity
  have hu (n : ℕ) : 0 < U n := mul_pos hb (sq_pos_of_ne_zero (ht n).ne')
  have hu' (n : ℕ) : b ≤ U n := by
    refine le_mul_of_one_le_right hb.le ?_
    unfold T
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hlim : Tendsto (fun n => ∫ s, response a (U n) s ∂μ)
      atTop (nhds (∫ _ : ℝ, (1:ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (F := fun n => response a (U n))
      (f := fun _ => (1:ℝ)) (fun _ => 1+a/b)
      (fun n => (response_integrable μ ha (hu n) hs).aestronglyMeasurable)
      (integrable_const _) ?_ ?_
    · intro n
      filter_upwards [hs] with s h
      have hv := hu n
      change ‖(U n+a)/(U n+s)‖ ≤ 1+a/b
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
      apply (div_le_iff₀ (by positivity : 0 < U n+s)).mpr
      have hs' : 0 ≤ a/b * s := by positivity
      have hr : a ≤ a/b * U n := by
        calc
          a = a/b * b := (div_mul_cancel₀ _ hb.ne').symm
          _ ≤ a/b * U n := mul_le_mul_of_nonneg_left (hu' n) (by positivity)
      linarith
    · filter_upwards [hs] with s h
      have htop : Tendsto (fun n => U n + s) atTop atTop := by
        apply tendsto_atTop_mono _ ((tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop).const_mul_atTop hb)
        intro n
        apply le_trans _ (le_add_of_nonneg_right h.le)
        apply mul_le_mul_of_nonneg_left _ hb.le
        unfold T
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      have hzero := (tendsto_const_nhds (x := a-s)).div_atTop htop
      have hone := hzero.const_add 1
      rw [add_zero] at hone
      apply hone.congr'
      filter_upwards with n
      change 1 + (a-s)/(U n+s) = (U n+a)/(U n+s)
      have := hu n
      field_simp
      ring
  rw [integral_const, smul_eq_mul, mul_one] at hlim
  exact le_of_tendsto' hlim (fun n => bound (T n) (ht n).ne')

/-- Stieltjes kernels for an unnormalized density on a line. -/
def StieltjesSlice (a b : ℝ) (F : ℝ → ℝ) : Prop :=
  ContinuousAt (fun t => (b*t^2+a) * F t) 0 ∧
  ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ (∀ᵐ s ∂μ, 0 < s) ∧
    ∀ t : ℝ, t ≠ 0 → F t = ∫ s, (1:ℝ)/(b*t^2+s) ∂μ

theorem StieltjesSlice.normalize {a b M : ℝ} {F : ℝ → ℝ}
    (S : StieltjesSlice a b F) (ha : 0 < a) (hb : 0 < b)
    (bound : ∀ t, (b*t^2+a) * F t ≤ M) :
    StieltjesLine M a b (fun t => (b*t^2+a) * F t) := by
  obtain ⟨hc, μ, hfin, hs, repr⟩ := S
  letI : IsFiniteMeasure μ := hfin
  have he : ∀ t : ℝ, t ≠ 0 → (b*t^2+a) * F t = ∫ s, response a (b*t^2) s ∂μ := by
    intro t ht
    rw [repr t ht, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with s
    simp [response, div_eq_mul_inv]
  exact ⟨hc, μ, hfin, hs,
    line_mass_bound ha hb hs (fun t ht => (he t ht).symm.le.trans (bound t)), he⟩

def normalizedDensity (F : ℝ → ℝ → ℝ → ℝ) (x y z : ℝ) : ℝ :=
  (x^2+y^2+z^2)*F x y z

/-- The two families of lines, written for the original Fourier density.
No upper bound or existence of a maximizer is required here. -/
structure MirrorLines (F : ℝ → ℝ → ℝ → ℝ) : Prop where
  swap12 : ∀ x y z, F x y z = F y x z
  swap23 : ∀ x y z, F x y z = F x z y
  flip1 : ∀ x y z, F x y z = F (-x) y z
  axis : ∀ y z : ℝ, 0 < y^2+z^2 →
    StieltjesSlice (y^2+z^2) 1 (fun t => F t y z)
  diagonal : ∀ w z : ℝ, 0 < 2*w^2+z^2 →
    StieltjesSlice (2*w^2+z^2) 2 (fun t => F (t+w) (t-w) z)

theorem MirrorLines.normalize {F : ℝ → ℝ → ℝ → ℝ} {M : ℝ}
    (S : MirrorLines F) (bound : ∀ x y z, normalizedDensity F x y z ≤ M) :
    CubicSpectrum (normalizedDensity F) M := by
  refine ⟨?_, ?_, ?_, bound, ?_, ?_⟩
  · intro x y z
    unfold normalizedDensity
    rw [S.swap12 x y z, add_comm (x^2) (y^2)]
  · intro x y z
    unfold normalizedDensity
    rw [S.swap23 x y z]
    ring
  · intro x y z
    unfold normalizedDensity
    rw [S.flip1 x y z]
    ring
  · intro y z hp
    have e : (fun t => normalizedDensity F t y z) =
        (fun t => (1*t^2+(y^2+z^2))*F t y z) := by
      funext t
      unfold normalizedDensity
      ring
    rw [e]
    apply (S.axis _ _ hp).normalize hp (by norm_num)
    intro t
    exact (congrFun e t).symm.le.trans (bound _ _ _)
  · intro w z hp
    have e : (fun t => normalizedDensity F (t+w) (t-w) z) =
        (fun t => (2*t^2+(2*w^2+z^2))*F (t+w) (t-w) z) := by
      funext t
      unfold normalizedDensity
      ring
    rw [e]
    apply (S.diagonal _ _ hp).normalize hp (by norm_num)
    intro t
    exact (congrFun e t).symm.le.trans (bound _ _ _)

/-- Spectral extremization, combining compactness, dilation, integrals,
and propagation. Its hypotheses must still be verified for the particular
lattice family of two-point limits. -/
theorem exists_coulomb_member {ι : Type*} [TopologicalSpace ι] [CompactSpace ι]
    {F : ι → ℝ → ℝ → ℝ → ℝ} (H : SpectralFamily (fun i => normalizedDensity (F i)))
    (lines : ∀ i, MirrorLines (F i)) :
    ∃ i M, 0 < M ∧ ∀ x y z : ℝ, 0 < x^2+y^2+z^2 →
      F i x y z = M/(x^2+y^2+z^2) := by
  obtain ⟨i,x,y,z,hunit,hpos,hmax⟩ := H.maximum
  exact ⟨i, _, hpos, coulomb_density ((lines i).normalize (hmax i)) hunit rfl⟩

end
end StrictIsing
