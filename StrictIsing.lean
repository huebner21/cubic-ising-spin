import StrictIsing.QiuForms
import StrictIsing.QiuScale
import StrictIsing.Bridge
import StrictIsing.Construct
import StrictIsing.Radial
import StrictIsing.Normalize
import StrictIsing.Spheres
import StrictIsing.TwoVisit
import StrictIsing.Assemble
import StrictIsing.Gradient
import StrictIsing.Endpoint
import StrictIsing.Newton
import StrictIsing.Continuum
import StrictIsing.Geometry
import StrictIsing.Lebowitz
import IsingModel.TranslationInvariance.InfiniteCorrelation

/-! Free-state inequalities and strict decay. See PROOF.md. -/
noncomputable section
namespace StrictIsing.Cubic
open IsingModel IsingModel.Ambient
open scoped symmDiff Classical

theorem stationary : Stationary := by
  intro k hk z y
  letI : IsTranslationInvariant Site (latticeGraph 3) := by
    constructor
    intro t u v
    change (∑ i, |(t i + u i) - (t i + v i)|) = 1 ↔ (∑ i, |u i - v i|) = 1
    simp
  by_cases he : z = y
  · simp [he]
  have hne : (0 : Site) ≠ y-z := Ne.symm (sub_ne_zero.mpr (Ne.symm he))
  have both {p q : Site} (h : p ≠ q) :
      ({p} : Finset Site) ∆ {q} = {p,q} := by
    ext x
    simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
    grind
  have shift : vaddFinset z ({0,y-z} : Finset Site) = {z,y} := by
    simp [vaddFinset, vadd_eq_add, add_sub_cancel]
  unfold pair moment
  rw [both he, both hne, ← shift]
  exact correlationInfinite_vaddFinset_of_translationInvariant
    (latticeGraph 3) (cubicExhaustion 3) z ⟨1,0,k⟩ ⟨zero_le_one,le_rfl,hk⟩ _

theorem sign_free : SignInput := by
  intro K R h hk hr a
  obtain ⟨p,q,s⟩ := third_ne hr
  exact div_nonneg (deficit_free_nonneg hk a _ _ _ p q s) (sq_nonneg _)

/-- Proposed relative estimate with the mathematical inputs still open in Lean. -/
theorem relative_from_inputs (h : 0 < Kχ)
    (cmp : ∀ k, 0 ≤ k → k < Kχ → Comparison k)
    (currents : CurrentInput) (compactness : CompactnessInput)
    (reflection : ReflectionInput) : RelativeBubbleBound bubble Kχ :=
  relative_conditional h cmp compactness (window_of_current currents stationary)
    reflection sign_free

/-- Spin decay and truncated susceptibility with a common strictly positive saving. -/
theorem power_from_inputs (h : 0 < Kχ)
    (cmp : ∀ k, 0 ≤ k → k ≤ Kχ → Comparison k)
    (currents : CurrentInput) (compactness : CompactnessInput)
    (reflection : ReflectionInput) : StrictPower :=
  power_of_relative cmp (relative_from_inputs h (fun k hk he => cmp k hk he.le)
    currents compactness reflection)

/-- Include the independent state for sampling a sequence whose first few
couplings could be zero. -/
theorem stationary_nonneg (k : ℝ) (hk : 0 ≤ k) (z y : Site) :
    pair k z y = pair k 0 (y-z) := by
  rcases hk.eq_or_lt with rfl|hp
  · by_cases he : z = y
    · simp [he]
    have hn : (0 : Site) ≠ y-z := Ne.symm (sub_ne_zero.mpr (Ne.symm he))
    have vanish (a b : Site) (hab : a ≠ b) : pair 0 a b = 0 := by
      have hm : (({a} : Finset Site) ∆ {b}).Nonempty := ⟨a, by simp [symmDiff, hab]⟩
      exact correlationInfinite_beta_zero_vanish (latticeGraph 3) (cubicExhaustion 3) 1 0 _ hm
    rw [vanish z y he, vanish _ _ hn]
  · exact stationary _ hp z y

def GradientInput : Prop :=
  ∀ K R h, BubbleScales bubble Kχ K R h → LocalGridGradient K R h

/-- Refined reduction. Neither an abstract compact spectral family nor
any estimates on reflected spin tests are hypotheses of this theorem. -/
theorem relative_from_estimates (h : 0 < Kχ)
    (cmp : ∀ k, 0 ≤ k → k < Kχ → Comparison k)
    (currents : CurrentInput) (gradient : GradientInput)
    (fourier : FourierInput) (newton : NewtonInput) : RelativeBubbleBound bubble Kχ := by
  by_contra bad
  obtain ⟨hc,f,hf,hn,_⟩ := spatial_consequence h cmp gradient bad
  obtain ⟨K,R,s,A,ha,hs,hu⟩ := fourier.realize stationary_nonneg hc ⟨f,hf,hn⟩
  have hw := window_of_current currents stationary
  exact exclude hw (reflection_of_newton currents hw newton) sign_free ha hs hu

theorem power_from_estimates (h : 0 < Kχ)
    (cmp : ∀ k, 0 ≤ k → k ≤ Kχ → Comparison k)
    (currents : CurrentInput) (gradient : GradientInput)
    (fourier : FourierInput) (newton : NewtonInput) : StrictPower :=
  power_of_relative cmp (relative_from_estimates h (fun k hk he => cmp k hk he.le)
    currents gradient fourier newton)

open FourColour Filter

/-- All source coincidences are allowed. -/
theorem finite_currents_free {k : ℝ} (hk : 0 < k) (U : Finset Site) (a b c d : Site) :
    FiniteCurrents k U a b c d :=
  Words.finite_currents_of_visits
    (fun {_ _} h {_ _ _ _} ha hb hz hy => Words.visits_bound h ha hb hz hy) hk U a b c d

theorem currents_free : CurrentInput :=
  Words.current_of_visits
    (fun {_ _} h {_ _ _ _} ha hb hz hy => Words.visits_bound h ha hb hz hy)

/-- Free infinite-volume fourth cumulant inequality for arbitrary finite observation sets. -/
theorem diagram_free {k : ℝ} (hk : 0 < k) (U : Finset Site) (a b c d : Site) :
    0 ≤ deficit k a b c d ∧
    observation U (pair k) a b c d ^ 2 ≤
      deficit k a b c d * diagram U (pairRow (pair k)) a b c d :=
  limit_diagram (Gn := fun n x y => stage k ({x} ∆ {y}) n)
    (Mn := stage k (marks a b c d)) (fun x y => moment_limit hk ({x} ∆ {y}))
    (moment_limit hk _) ((finite_currents_free hk U a b c d).mono fun _ data => data.some.bound)

theorem one_bubble_free {k m h : ℝ} {a b c d : Site} {U : Finset Site}
    (hk : 0 < k) (hm : 0 ≤ m) (hr : Rows U (pair k) a b c d m h) :
    (U.card : ℝ) ^ 2 * m ^ 8 ≤
      8 * deficit k a b c d * h ^ 4 * (∑ z ∈ U, ∑ y ∈ U, pair k z y ^ 2) :=
  one_bubble hk (finite_currents_free hk U a b c d) hm hr

theorem window_free : WindowInput := window_of_current currents_free stationary

theorem gradient_free : GradientInput :=
  gradient_of_orders stationary_nonneg (fun k hk _ => comparison_free k hk)
    (fun _ hk i z hz => Folding.axis_step reflected_order hk i z hz)
    (fun _ hk i j z hij hz => Folding.diagonal_step reflected_order hk i j z hij (by omega))

/-- A pointwise form that uses no scaling sequence or critical parameter. -/
theorem gradient_pointwise {k : ℝ} (hk : 0 ≤ k) {r : ℕ} (hr : 1 ≤ r)
    (i j : Fin 3) (z y : Site) (hi : 8 * (r : ℤ) ≤ |z i|)
    (hy : y ∈ cubicBox 3 (r / 3)) :
    (r : ℝ) * |pair k 0 z - pair k 0 (z + Pi.single j (1 : ℤ))| ≤ 4 * pair k 0 y := by
  rcases hk.eq_or_lt with rfl|hp
  · have vanish (x : Site) (hx : x ≠ 0) : pair 0 0 x = 0 := by
      have hm : (({0} : Finset Site) ∆ {x}).Nonempty := ⟨0, by simp [symmDiff, Ne.symm hx]⟩
      exact correlationInfinite_beta_zero_vanish (latticeGraph 3) (cubicExhaustion 3) 1 0 _ hm
    have hz : z ≠ 0 := by intro h; rw [h, Pi.zero_apply, abs_zero] at hi; omega
    have hs : z + Pi.single j (1 : ℤ) ≠ 0 := by
      intro h
      have he := congrFun h i
      have hab := abs_cases (z i)
      by_cases hj : i = j
      · subst j; simp at he; omega
      · simp [hj] at he; omega
    rw [vanish z hz, vanish _ hs, sub_self, abs_zero, mul_zero]
    exact mul_nonneg (by norm_num) (pair_bounds le_rfl _ _).1
  apply Gradient.edge stationary_nonneg
    (fun _ h a x hx => Folding.axis_step reflected_order h a x hx)
    (fun _ h a b x hab hx => Folding.diagonal_step reflected_order h a b x hab (by omega))
    hp hr _ i j z hi
  intro u a hu
  apply comparison_free k hp.le r hr u _ y hy
  intro h
  have he := mem_cubicBox.mp h a
  omega

theorem spatial_compact_free : IsCompact spatialFamily :=
  spatialFamily_compact (fun k hk _ => comparison_free k hk)
    (fun K R h hs => (gradient_free K R h hs).tail hs)

theorem spatial_obstruction (bad : ¬ RelativeBubbleBound bubble Kχ) :
    ∃ f ∈ spatialFamily, f ≠ 0 ∧
      ∀ x : Punctured, ‖x.val‖ ≤ 1 / 12 → 1 / 9 ≤ f x := by
  have hp : 0 < Kχ := lt_of_not_ge (fun h => bad (relative_of_nonpos h))
  exact (spatial_consequence hp (fun k hk _ => comparison_free k hk) gradient_free bad).2

theorem exclude_of_newton (newton : NewtonInput)
    {K R h : ℕ → ℝ} {A : ℝ} (ha : 0 < A) (hs : BubbleScales bubble Kχ K R h) :
    ¬ Coulomb K R h A :=
  exclude window_free (reflection_of_newton currents_free window_free newton) sign_free ha hs

/-- Earlier sufficient conditions, retained for comparison. -/
theorem relative_from_analysis (fourier : FourierInput) (newton : NewtonInput) :
    RelativeBubbleBound bubble Kχ := by
  by_contra bad
  obtain ⟨f,hf,hn,_⟩ := spatial_obstruction bad
  obtain ⟨K,R,h,A,ha,hs,hu⟩ := fourier.realize stationary_nonneg spatial_compact_free ⟨f,hf,hn⟩
  exact exclude_of_newton newton ha hs hu

theorem power_from_analysis (fourier : FourierInput) (newton : NewtonInput) : StrictPower :=
  power_of_relative (fun k hk _ => comparison_free k hk) (relative_from_analysis fourier newton)

theorem power_from_spheres (fourier : FourierInput) (spheres : SphereInput) : StrictPower :=
  power_from_analysis fourier (newton_of_spheres spheres)

theorem exclude_free {K R h : ℕ → ℝ} {A : ℝ} (ha : 0 < A)
    (hs : BubbleScales bubble Kχ K R h) : ¬ Coulomb K R h A :=
  exclude_of_newton newton_free ha hs

theorem radial_vanish {f : ContinuousMap Punctured ℝ}
    (hf : f ∈ spatialFamily) (hr : Radial f) : f = 0 := by
  by_contra hn
  obtain ⟨K,R,h,A,ha,hs,hc⟩ :=
    realize_radial spatial_compact_free stationary_nonneg hf hn hr
  exact exclude_free ha hs hc

theorem relative_from_fixed (fixed : FixedAngular) : RelativeBubbleBound bubble Kχ := by
  by_contra bad
  obtain ⟨f,hf,hn,_⟩ := spatial_obstruction bad
  obtain ⟨K,R,h,hs⟩ := hf
  have hx : ∃ x, 0 < f x := by
    by_contra! hbad
    exact hn (ContinuousMap.ext fun x => le_antisymm (hbad x) (hs.envelope x).1)
  exact hn (radial_vanish (f := f) ⟨K,R,h,hs⟩ (hs.radial fixed hx))

theorem fixed_angular_free : FixedAngular := by
  intro g hg x y hxy R hr ε he
  have H := mixture_strong stationary_nonneg g hg
  obtain ⟨hb,hc,hpd,ha,hd,bond⟩ := H.qiu
  obtain ⟨O,u,hu,hN,hx,hy⟩ := qiu_scale x y hxy R hr
  have ht := IsingScaling.AbstractKernel.raw_angular hb H.nonneg
    (show 0 < g 0 by rw [H.origin]; norm_num) hc hpd ha hd bond
    hN O hu hx hy
  simp only [IsingScaling.Packet.normalization,mass_susceptibility] at ht
  exact angular_of_normalized H hr ht he

/-- Strict relative bubble growth for the infinite-volume free state. -/
theorem relative_free : RelativeBubbleBound bubble Kχ :=
  relative_from_fixed fixed_angular_free

/-- Uniform two-point decay with a strict power improvement up to Kχ. -/
theorem power_free : StrictPower :=
  power_of_relative (fun k hk _ => comparison_free k hk) relative_free

end StrictIsing.Cubic
