/-
Adapted from Zhongpu Qiu, Universal rotational invariance of two-point functions
in cubic lattice models, rp-rotation-lean, commit 371626b2359e5b23be0e87f1473fa389364db8a7.
CC BY 4.0. See third_party/Qiu/LICENSE and third_party/Qiu/README.md.
Modified for Lean 4.29.0, combined imports, sections and adjusted proofs.
-/
import StrictIsing.QiuMid

/-! Source 38 · MathlibProbe.IsingRotationFromCharts. -/
section
/-! AS-7 from the Fourier-density and angular-chart inputs in §§12.3–12.4.
These inputs are explicit hypotheses about a susceptibility-normalized
tangent. The signed lattice symmetries are proved from the finite Gibbs sums. -/

open MeasureTheory
open scoped ENNReal
noncomputable section
namespace IsingScaling
open IsingRotation

private def cycle3 : Equiv.Perm (Fin 3) where
  toFun := ![2, 0, 1]
  invFun := ![1, 2, 0]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private theorem cubic_cycle (x y z : ℝ) :
    cubicMotion cycle3 (fun _ => false) (xyz x y z) = xyz z x y := by
  ext i; fin_cases i <;> rfl

private theorem cubic_quarter (x y z : ℝ) :
    cubicMotion (Equiv.swap 0 1) (fun i => decide (i = 0)) (xyz x y z) = xyz (-y) x z := by
  ext i; fin_cases i <;> rfl

/-- Conditional formalization of AS-7. No B1 or rotational invariance
is an input. Existence of the density and of the strip charts for actual
critical tangents requires the transfer and analytic estimates in the paper. -/
theorem tangent_rotation_of_fourier_charts {β : ℝ} {μ : Measure Space}
    [IsLocallyFiniteMeasure μ] (ht : IsTwoPointTangent β μ)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (C : Space → ℝ)
    (hF : HasTwoPointFourierDensity μ C) (hL : LocallyIntegrable C volume)
    (hc : ContinuousOn C {0}ᶜ)
    (hbound : ∀ z : ℝ, z ≠ 0 → ∃ B : ℝ, ∀ x y, ‖C (xyz x y z)‖ ≤ B)
    (hcharts : HasAngularCharts ν C) (O : Space ≃ₗᵢ[ℝ] Space) : μ.map O = μ := by
  have hcub (p : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) (v : Space) :=
    fourierDensity_invariant_of_map_eq hF hL hc (cubicMotion p s) (ht.cubic_invariant p s) v
  have hcyc (x y z : ℝ) : C (xyz x y z) = C (xyz z x y) := by
    rw [← cubic_cycle x y z, hcub]
  have hquarter (x y z : ℝ) : C (xyz (-y) x z) = C (xyz x y z) := by
    rw [← cubic_quarter x y z, hcub]
  apply map_eq_of_rotated_schwartz O
  exact schwartz_integral_rotation_of_fourierDensity hF O
    (orthogonal_of_angularStrips ν C hc hbound hcyc hquarter hcharts O)

end IsingScaling
end
end

/-! Source 39 · MathlibProbe.TwoPointSpectralRotation. -/
section
/-! From real one-direction spectral profiles to AS-7. The strip charts,
their agreement, analytic growth, and real desmoothing are conclusions.
The physical input still required is the Fourier-density and directional
spectral representation of an actual critical lattice tangent. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real
namespace IsingRotation

/-- Real Stieltjes representations on the horizontal axis and face-diagonal
normal directions, with all orientations encoded by the integer index.
The third frequency z is held nonzero. The squared normal frequency is
measured in units of the squared transverse length exp(2w). -/
def HasDirectionalProfiles (C : Space3 → ℝ) : Prop :=
  ∀ z : ℝ, z ≠ 0 → ∀ (i : ℤ) (w : ℝ), ∃ μ : FiniteMeasure Stieltjes.Parameter,
    ∀ x : Stieltjes.Frequency, Stieltjes.profile μ x =
      transverseValue C z ((i : ℝ)*(π/4)) w (Real.sqrt (x:ℝ))

private theorem angularChart_real (b a α u : ℝ) (μ : ℝ → FiniteMeasure Stieltjes.Parameter)
    (C : Space3 → ℝ) (z : ℝ) (hu : 0 < u) (hu' : u < π/2)
    (hr : ∀ w (x : Stieltjes.Frequency), Stieltjes.profile (μ w) x =
      transverseValue C z α w (Real.sqrt (x:ℝ))) :
    angularChart b a μ (u:ℂ) =
      ((∫ w : ℝ, Real.exp (-b*(w-(a+Real.log (Real.sin u)))^2) *
        transverseValue C z α w (Real.cos u / Real.sin u)) : ℝ) := by
  have hs := Real.sin_pos_of_pos_of_lt_pi hu (by linarith [Real.pi_pos] : u < π)
  have hc := Real.cos_pos_of_mem_Ioo
    (show u ∈ Set.Ioo (-(π/2)) (π/2) from ⟨by linarith [Real.pi_pos], hu'⟩)
  let q := Real.cos u / Real.sin u
  have hq : 0 < q := div_pos hc hs
  let x : Stieltjes.Frequency := ⟨q^2, sq_pos_of_pos hq⟩
  have hval (w : ℝ) : angularStieltjes (μ w) (u:ℂ) =
      (transverseValue C z α w q : ℂ) := by
    have ht := Stieltjes.extension_posReal (μ w) x
    have hx : Real.sqrt (x:ℝ) = q := Real.sqrt_sq hq.le
    rw [hr, hx] at ht
    change Stieltjes.extension (μ w) _ = _
    convert ht using 2
    simp [x, q, Complex.ofReal_sin, Complex.ofReal_cos]
  unfold angularChart
  rw [← integral_complex_ofReal]
  apply integral_congr_ae
  apply ae_of_all
  intro w
  dsimp only
  rw [hval w, gaussianShift, ← Complex.ofReal_sin, ← Complex.ofReal_log hs.le]
  push_cast
  rfl

theorem angularCharts_of_directionalProfiles (C : Space3 → ℝ)
    (hc : ContinuousOn C {0}ᶜ)
    (hbound : ∀ z : ℝ, z ≠ 0 → ∃ B : ℝ, ∀ x y, ‖C (xyz x y z)‖ ≤ B)
    (hdir : HasDirectionalProfiles C) : HasAngularCharts (gaussianReal 0 1) C := by
  classical
  intro z hz a n
  choose μ hμ using hdir z hz
  obtain ⟨B, hB⟩ := hbound z hz
  let M := B.toNNReal
  have hm (i : ℤ) (w : ℝ) : (μ i w).mass ≤ M := by
    change ((μ i w).mass : ℝ) ≤ (M:ℝ)
    rw [← Stieltjes.profile_one, hμ]
    exact (le_abs_self _).trans ((hB _ _).trans (Real.le_coe_toNNReal _))
  have hr (i : ℤ) (x : Stieltjes.Frequency) : Continuous
      (fun w => Stieltjes.profile (μ i w) x) := by
    simp_rw [hμ]
    exact continuous_transverseValue hc hz _ _
  let b := gaussianRate n
  let c := gaussianFactor n
  let H (i : ℤ) (Z : ℂ) := (c:ℂ)*angularChart b a (μ i) (Z-(i:ℂ)*(π/4))
  refine ⟨H, ?_, ?_, ?_⟩
  · intro i
    apply DifferentiableOn.mul
    · exact differentiableOn_const _
    · exact differentiableOn_angularChart i b a (gaussianRate_pos n) (μ i) M (hm i) (hr i)
  · intro i θ hθ
    let α := (i:ℝ)*(π/4)
    let u := θ-α
    obtain ⟨hl, hh⟩ := hθ
    have hu : 0 < u := sub_pos.mpr hl
    have hu' : u < π/2 := by
      change θ < ((i:ℝ)+2)*(π/4) at hh
      dsimp [u,α]
      linarith
    have he : (θ:ℂ)-(i:ℂ)*(π/4) = (u:ℂ) := by simp [u,α]
    have hs := Real.sin_pos_of_pos_of_lt_pi hu (by linarith [Real.pi_pos] : u < π)
    have hav := logAverage_gaussian_chart hc hz a α u n hs
    rw [show α+u=θ by dsimp [u]; ring] at hav
    dsimp only [H]
    rw [he, angularChart_real _ _ α u _ C z hu hu' (hμ i), hav, Complex.ofReal_mul]
  · let D := 16*(M:ℝ)*Real.exp (b*(π/2)^2)*Real.sqrt (π/b)
    refine ⟨‖(c:ℂ)‖*D, mul_nonneg (norm_nonneg _) (by dsimp [D]; positivity), ?_⟩
    intro Z
    obtain ⟨i, hi, hg⟩ := angularStrip_good_normal Z
    refine ⟨i, hi, ?_⟩
    let t := Z-(i:ℂ)*(π/4)
    have htr : t.re = Z.re-(i:ℝ)*(π/4) := by simp [t, Complex.mul_re]
    have hti : t.im = Z.im := by simp [t, Complex.mul_im]
    obtain ⟨hl, hh⟩ := hi
    have hlo : 0 < t.re := by rw [htr]; exact sub_pos.mpr hl
    have hhi : t.re < π/2 := by
      change Z.re < ((i:ℝ)+2)*(π/4) at hh
      rw [htr]
      linarith
    have hbnd := norm_angularChart b a (M:ℝ) (gaussianRate_pos n) (μ i)
      (fun w => show ((μ i w).mass : ℝ) ≤ (M:ℝ) from hm i w) t hlo hhi (htr ▸ hg)
    change ‖(c:ℂ)*angularChart b a (μ i) t‖ ≤ _
    rw [norm_mul, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    simpa only [hti, D] using hbnd

end IsingRotation

namespace IsingScaling
open IsingRotation

/-- The measure conclusion of AS-7 from its real spectral
inputs. The lattice cubic symmetries are consequences of the Gibbs sums. -/
theorem tangent_rotation_of_directionalProfiles {β : ℝ} {μ : Measure Space}
    [IsLocallyFiniteMeasure μ] (ht : IsTwoPointTangent β μ)
    {C : Space → ℝ} (hF : HasTwoPointFourierDensity μ C)
    (hL : LocallyIntegrable C volume) (hc : ContinuousOn C {0}ᶜ)
    (hbound : ∀ z : ℝ, z ≠ 0 → ∃ B : ℝ, ∀ x y, ‖C (xyz x y z)‖ ≤ B)
    (hdir : HasDirectionalProfiles C) (O : Space ≃ₗᵢ[ℝ] Space) :
    μ.map O = μ :=
  tangent_rotation_of_fourier_charts ht (gaussianReal 0 1) C hF hL hc hbound
    (angularCharts_of_directionalProfiles C hc hbound hdir) O

end IsingScaling
end
end

/-! Source 40 · MathlibProbe.IsingRotationFromPackets. -/
section
/-! Two-point rotation from the real packet identity AS-8. The physical
spectral premise is stated for integrated normal sections of the Fourier
density. Packet localization and rescaling the normal energy are proved here. -/
noncomputable section
open MeasureTheory Filter
open scoped NNReal ENNReal Real Topology
namespace IsingRotation

/-- AS-8 at all positive normal frequencies for each member of a
localizing packet family. The measures can have unbounded total mass.
The normalization of the packet shape (e.g. its squared Fourier amplitude)
is made explicit. -/
def HasTransversePacketSpectrum (C : Space3 → ℝ) : Prop :=
  ∀ (z : ℝ), z ≠ 0 → ∀ (i : ℤ) (w : ℝ),
    ∃ (κ : Measure (ℝ × ℝ)) (_ : IsProbabilityMeasure κ)
      (ρ : ℕ → Measure ℝ≥0) (c : ℕ → ℝ≥0),
        (∀ n, (∫⁻ E, (Stieltjes.energyWeight E : ℝ≥0∞) ∂ρ n) < ⊤) ∧
        ∀ n (x : Stieltjes.Frequency),
          packetAverage κ C ((i:ℝ)*(π/4)) (Real.sqrt (x:ℝ)) (Real.exp w) z n =
            (c n:ℝ) + ∫ E : ℝ≥0, 2*(E:ℝ)/((x:ℝ)+(E:ℝ)^2) ∂ρ n

theorem directionalProfiles_of_packetSpectrum (C : Space3 → ℝ)
    (hc : ContinuousOn C {0}ᶜ) (hB : BoundedAwayFromOrigin C)
    (hp : HasTransversePacketSpectrum C) : HasDirectionalProfiles C := by
  intro z hz i w
  obtain ⟨κ, hκ, ρ, c, hρ, he⟩ := hp z hz i w
  let _ := hκ
  let α := (i:ℝ)*(π/4)
  let r := Real.exp w
  have hr : 0 < r := Real.exp_pos _
  let F (x : Stieltjes.Frequency) := C (planeFrequency α (Real.sqrt (x:ℝ)) r z)
  have ht (x : Stieltjes.Frequency) : Tendsto
      (fun n => (c n:ℝ) + ∫ E : ℝ≥0, 2*(E:ℝ)/((x:ℝ)+(E:ℝ)^2) ∂ρ n)
      atTop (𝓝 (F x)) := by
    simp_rw [← he]
    exact packetAverage_tendsto κ C hc hB α _ r z (Real.sqrt_pos.mpr x.2)
  obtain ⟨m, hm, _⟩ := Stieltjes.packet_limit_has_stieltjes_extension ρ c hρ F ht
  obtain ⟨m', hm'⟩ := Stieltjes.exists_profile_rescaled m (r^2) (sq_pos_of_pos hr)
  refine ⟨m', fun x => ?_⟩
  rw [hm', hm]
  change C (planeFrequency α (Real.sqrt (r^2*(x:ℝ))) r z) = _
  rw [Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
  unfold planeFrequency transverseValue
  change C (xyz _ _ _) = C (xyz (r * _) (r * _) _)
  congr 2 <;> dsimp only [α] <;> ring

theorem BoundedAwayFromOrigin.on_spectator {C : Space3 → ℝ} (hB : BoundedAwayFromOrigin C)
    (z : ℝ) (hz : z ≠ 0) : ∃ B : ℝ, ∀ x y, ‖C (xyz x y z)‖ ≤ B := by
  obtain ⟨B, hB'⟩ := hB |z| (abs_pos.mpr hz)
  exact ⟨B, fun x y => hB' _ (PiLp.norm_apply_le (p := 2) (xyz x y z) (2:Fin 3))⟩

end IsingRotation
namespace IsingScaling
open IsingRotation

/-- AS-7 with the remaining Fourier and physical packet inputs displayed.
Both conclusions allow contact at zero. -/
theorem tangent_rotation_of_packetSpectrum {β : ℝ} {μ : Measure Space}
    [IsLocallyFiniteMeasure μ] (ht : IsTwoPointTangent β μ)
    {C : Space → ℝ} (hF : HasTwoPointFourierDensity μ C)
    (hL : LocallyIntegrable C volume) (hc : ContinuousOn C {0}ᶜ)
    (hB : BoundedAwayFromOrigin C) (hp : HasTransversePacketSpectrum C) :
    ∀ O : Space ≃ₗᵢ[ℝ] Space, μ.map O = μ ∧
      ∀ (c : ℝ≥0∞), c ≠ ⊤ → ∀ (f : Space → ℝ≥0∞), Measurable f →
        ContinuousOn f {0}ᶜ → μ = c • Measure.dirac 0 + volume.withDensity f →
        ∀ x : Space, x ≠ 0 → f (O x) = f x := by
  intro O
  have h := tangent_rotation_of_directionalProfiles ht hF hL hc hB.on_spectator
    (directionalProfiles_of_packetSpectrum C hc hB hp) O
  exact ⟨h, fun c hc' f hf hfc hd => spatialDensity_invariant_of_map_eq μ c hc' f hf hfc hd O h⟩

end IsingScaling
end
end

/-! Source 41 · MathlibProbe.IsingPacketFrames. -/
section
/-! Physical normal coordinates and the cubic symmetries required to use
the two lattice reflection geometries in the angular theorem. -/
noncomputable section
open MeasureTheory
open scoped Real
namespace IsingRotation

def horizontalFrame (α : ℝ) : Space3 ≃ₗᵢ[ℝ] Space3 where
  toFun p := planeFrequency (-α) (p 0) (p 1) (p 2)
  invFun p := planeFrequency α (p 0) (p 1) (p 2)
  left_inv p := by
    ext i; fin_cases i
    · change _ * Real.cos α - _ * Real.sin α = p 0
      simp [planeFrequency, xyz]
      linear_combination (p 0) * Real.sin_sq_add_cos_sq α
    · change _ * Real.sin α + _ * Real.cos α = p 1
      simp [planeFrequency, xyz]
      linear_combination (p 1) * Real.sin_sq_add_cos_sq α
    · rfl
  right_inv p := by
    ext i; fin_cases i
    · change _ * Real.cos (-α) - _ * Real.sin (-α) = p 0
      simp [planeFrequency, xyz]
      linear_combination (p 0) * Real.sin_sq_add_cos_sq α
    · change _ * Real.sin (-α) + _ * Real.cos (-α) = p 1
      simp [planeFrequency, xyz]
      linear_combination (p 1) * Real.sin_sq_add_cos_sq α
    · rfl
  map_add' p q := by ext i; fin_cases i <;> simp [planeFrequency, xyz] <;> ring
  map_smul' c p := by ext i; fin_cases i <;> simp [planeFrequency, xyz] <;> ring
  norm_map' p := by
    change ‖planeFrequency (-α) (p 0) (p 1) (p 2)‖ = ‖p‖
    have h := norm_planeFrequency_sq (-α) (p 0) (p 1) (p 2)
    have hp : ‖p‖^2 = (p 0)^2 + (p 1)^2 + (p 2)^2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    nlinarith [norm_nonneg (planeFrequency (-α) (p 0) (p 1) (p 2)), norm_nonneg p]

theorem horizontalFrame_inv (α t u v : ℝ) :
    (horizontalFrame α).symm (xyz t u v) = planeFrequency α t u v := rfl

end IsingRotation
namespace IsingScaling.Packet
open IsingRotation

def frameAngle (d : Bool) : ℝ := if d then -(π/4) else 0
def transverseStretch (d : Bool) : ℝ := if d then Real.sqrt 2 else 1
def normalStretch (d : Bool) : ℝ := 2 * transverseStretch d

theorem transverseStretch_pos (d : Bool) : 0 < transverseStretch d := by
  cases d <;> simp [transverseStretch]

theorem normalStretch_pos (d : Bool) : 0 < normalStretch d :=
  mul_pos (by norm_num) (transverseStretch_pos d)

theorem physical_frame (d : Bool) (t u v : ℝ) :
    (horizontalFrame (frameAngle d)) (packetVector d t u v) =
      xyz (normalStretch d * t) (transverseStretch d * u) v := by
  cases d <;> ext i <;> fin_cases i <;>
    simp [horizontalFrame, frameAngle, normalStretch, transverseStretch,
      packetVector, planeFrequency, xyz, Real.cos_pi_div_four, Real.sin_pi_div_four] <;> ring

/-- For each of the angular charts, one of the two physical transfer
normals suffices, with exactly the same transverse coordinates. -/
theorem tangent_frequency_base {β : ℝ} {μ : Measure Space} [IsLocallyFiniteMeasure μ]
    (ht : IsTwoPointTangent β μ) {C : Space → ℝ} (hF : HasTwoPointFourierDensity μ C)
    (hL : LocallyIntegrable C volume) (hc : ContinuousOn C {0}ᶜ) (i : ℤ) :
    ∃ d : Bool, ∀ ω u v, C (planeFrequency ((i:ℝ)*(π/4)) ω u v) =
        C (planeFrequency (frameAngle d) ω u v) := by
  let T := cubicMotion (Equiv.swap 0 1) (fun j => decide (j = 0))
  have hT (x y z : ℝ) : T (xyz x y z) = xyz (-y) x z := by
    ext j; fin_cases j <;> rfl
  have hC (p : Space) := fourierDensity_invariant_of_map_eq hF hL hc T
    (ht.cubic_invariant _ _) p
  have hper (ω u v : ℝ) :
      Function.Periodic (fun α => C (planeFrequency α ω u v)) (π/2) := by
    intro α
    change C (planeFrequency (α+π/2) ω u v) = C (planeFrequency α ω u v)
    rw [← hC (planeFrequency α ω u v)]
    apply congrArg C
    unfold planeFrequency
    rw [hT]
    simp [Real.cos_add, Real.sin_add]
    congr 1
    ring
  let j : ℤ := (i+1)/2
  have hcases : i = 2*j ∨ i = 2*j-1 := by dsimp [j]; omega
  rcases hcases with he | he
  · refine ⟨false, fun ω u v => ?_⟩
    have ha : (i:ℝ)*(π/4) = frameAngle false + (j:ℝ)*(π/2) := by
      rw [he]; simp [frameAngle]; ring
    rw [ha]; exact (hper ω u v).int_mul j _
  · refine ⟨true, fun ω u v => ?_⟩
    have ha : (i:ℝ)*(π/4) = frameAngle true + (j:ℝ)*(π/2) := by
      rw [he]; simp [frameAngle]; ring
    rw [ha]; exact (hper ω u v).int_mul j _

end IsingScaling.Packet
end
end

/-! Source 42 · MathlibProbe.ThreeDimensionalPacketFourier. -/
section
/-! Fourier factorization of normal and transverse test functions in a
common orthonormal frame. This test identity assumes no symmetry of the
measure or its Fourier density. -/
open MeasureTheory Set
open scoped FourierTransform Real RealInnerProductSpace SchwartzMap ContDiff NNReal ENNReal
noncomputable section
namespace IsingRotation

def tensorTest (u : Fin 3 → ℝ → ℂ) (x : Space3) : ℂ := ∏ i, u i (x i)

theorem integral_tensorTest (u : Fin 3 → ℝ → ℂ) :
    ∫ x : Space3, tensorTest u x = ∏ i, ∫ t : ℝ, u i t := by
  calc _ = ∫ x : Fin 3 → ℝ, ∏ i, u i (x i) :=
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).integral_comp' _
    _ = _ := integral_fin_nat_prod_volume_eq_prod u

/-- All Fourier frequencies here are in cycles per unit, as in mathlib. -/
theorem fourier_tensorTest (u : Fin 3 → ℝ → ℂ) (p : Space3) :
    𝓕 (tensorTest u) p = ∏ i, 𝓕 (u i) (p i) := by
  let k (i : Fin 3) (t : ℝ) := Complex.exp (((-2*π*(t*p i) : ℝ):ℂ)*Complex.I) * u i t
  have hp (x : Space3) : inner ℝ x p = ∑ i, x i*p i := by
    change p.ofLp ⬝ᵥ star x.ofLp = _
    unfold dotProduct
    apply Finset.sum_congr rfl
    intro i _
    simp [mul_comm]
  rw [Real.fourier_eq']
  calc _ = ∫ x : Space3, tensorTest k x := by
          apply integral_congr_ae
          apply ae_of_all
          intro x
          change Complex.exp _ * (∏ i, u i (x i)) = ∏ i, k i (x i)
          simp only [k, Finset.prod_mul_distrib]
          congr 1
          rw [hp, Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
      _ = _ := by
        rw [integral_tensorTest]
        apply Finset.prod_congr rfl
        intro i _
        rw [Real.fourier_eq']
        simp [k, mul_comm, show ∀ u v : ℝ, inner ℝ u v = v*u from fun _ _ => rfl]

private theorem projection_derivative {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (P : E →L[ℝ] F) (hP : ‖P‖ ≤ 1)
    (f : 𝓢(F, ℂ)) (n : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ n ((f : F → ℂ) ∘ P) x‖ ≤ ‖iteratedFDeriv ℝ n f (P x)‖ := by
  rw [P.iteratedFDeriv_comp_right (f.smooth n) x (le_refl _)]
  apply ((iteratedFDeriv ℝ n f (P x)).norm_compContinuousLinearMap_le _).trans
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hP)

/-- External products remain Schwartz even when the normal-time factor
is the (noncompact) Fourier transform of a compact frequency test. -/
def externalSchwartz {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (u : 𝓢(E, ℂ)) (v : 𝓢(F, ℂ)) :
    𝓢(E × F, ℂ) where
  toFun x := u x.1 * v x.2
  smooth' := (u.smooth'.comp contDiff_fst).mul (v.smooth'.comp contDiff_snd)
  decay' k n := by
    let P := ContinuousLinearMap.fst ℝ E F
    let Q := ContinuousLinearMap.snd ℝ E F
    let U (k m : ℕ) := SchwartzMap.seminorm ℝ k m u
    let V (k m : ℕ) := SchwartzMap.seminorm ℝ k m v
    refine ⟨∑ m ∈ Finset.range (n+1), (n.choose m : ℝ) *
      (U k m * V 0 (n-m) + U 0 m * V k (n-m)), ?_⟩
    intro x
    have hmul := norm_iteratedFDeriv_mul_le ((u.smooth n).comp P.contDiff)
      ((v.smooth n).comp Q.contDiff) x (n := n) (le_refl _)
    apply (mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ ‖x‖^k)).trans
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro m _
    let a := ‖iteratedFDeriv ℝ m u x.1‖
    let b := ‖iteratedFDeriv ℝ (n-m) v x.2‖
    have ha := projection_derivative P (ContinuousLinearMap.norm_fst_le ..) u m x
    have hb := projection_derivative Q (ContinuousLinearMap.norm_snd_le ..) v (n-m) x
    have hab : ‖x‖^k * (a*b) ≤ U k m * V 0 (n-m) + U 0 m * V k (n-m) := by
      change max ‖x.1‖ ‖x.2‖ ^ k * (a*b) ≤ _
      rcases le_total ‖x.1‖ ‖x.2‖ with h | h
      · rw [max_eq_right h, mul_left_comm]
        exact (mul_le_mul (u.norm_iteratedFDeriv_le_seminorm ℝ m _)
          (v.le_seminorm ℝ k (n-m) _) (by positivity) (by positivity)).trans
            (le_add_of_nonneg_left (by positivity))
      · rw [max_eq_left h, ← mul_assoc]
        exact (mul_le_mul (u.le_seminorm ℝ k m _)
          (v.norm_iteratedFDeriv_le_seminorm ℝ (n-m) _) (by positivity) (by positivity)).trans
            (le_add_of_nonneg_right (by positivity))
    calc
      _ ≤ ‖x‖^k * ((n.choose m : ℝ)*a*b) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul (mul_le_mul_of_nonneg_left ha (by positivity)) hb
          (norm_nonneg (iteratedFDeriv ℝ (n-m) ((v : F → ℂ) ∘ Q) x))
          (by dsimp [a]; positivity)
      _ = (n.choose m : ℝ)*(‖x‖^k*(a*b)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hab (by positivity)

private def splitCoordinates : Space3 ≃L[ℝ] ℝ × ℝ × ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => (x 0, x 1, x 2)
      invFun := fun x => xyz x.1 x.2.1 x.2.2
      left_inv := by intro x; ext i; fin_cases i <;> rfl
      right_inv := by intro x; rfl
      map_add' := by intro x y; rfl
      map_smul' := by intro r x; rfl }

private def splitVolume : Space3 ≃ᵐ ℝ × ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
      ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.finTwoArrow))

private theorem splitVolume_preserves : MeasurePreserving splitVolume := by
  refine (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp _).trans ?_
  refine (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans ?_
  exact MeasurePreserving.prod (MeasurePreserving.id _) (volume_preserving_finTwoArrow ℝ)

theorem integral_normal_transverse (O : Space3 ≃ₗᵢ[ℝ] Space3) (F : ℝ → ℝ × ℝ → ℂ)
    (hi : Integrable (Function.uncurry F)) :
    (∫ p : Space3, F ((O p) 0) ((O p) 1, (O p) 2)) = ∫ t, ∫ k, F t k := by
  let e := O.toHomeomorph.toMeasurableEquiv.trans splitVolume
  have hp : MeasurePreserving e := splitVolume_preserves.comp O.measurePreserving
  exact (hp.integral_comp' (Function.uncurry F)).trans (integral_prod _ hi)

theorem integrable_normal_transverse_iff (O : Space3 ≃ₗᵢ[ℝ] Space3) (F : ℝ → ℝ × ℝ → ℂ) :
    Integrable (fun p : Space3 => F ((O p) 0) ((O p) 1,(O p) 2)) ↔
      Integrable (Function.uncurry F) := by
  let e := O.toHomeomorph.toMeasurableEquiv.trans splitVolume
  have hp : MeasurePreserving e := splitVolume_preserves.comp O.measurePreserving
  exact hp.integrable_comp_emb (g := Function.uncurry F) e.measurableEmbedding

def schwartzTensor (u : Fin 3 → 𝓢(ℝ,ℂ)) : 𝓢(Space3,ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ splitCoordinates
    (externalSchwartz (u 0) (externalSchwartz (u 1) (u 2)))

theorem schwartzTensor_apply (u : Fin 3 → 𝓢(ℝ,ℂ)) (x : Space3) :
    schwartzTensor u x = tensorTest (fun i => u i) x := by
  change u 0 (x 0) * (u 1 (x 1) * u 2 (x 2)) = _
  simp [tensorTest, Fin.prod_univ_three, mul_assoc]

/-- Integrate a three-dimensional two-point measure against three
Schwartz tests in a rotated frame and read the result against its
Fourier density. A spatial contact remains in the left-hand integral. -/
theorem twoPoint_tensor_test {μ : Measure Space3} {C : Space3 → ℝ}
    (hF : HasTwoPointFourierDensity μ C) (O : Space3 ≃ₗᵢ[ℝ] Space3)
    (u : Fin 3 → 𝓢(ℝ,ℂ)) :
    (∫ x, tensorTest (fun i => u i) (O x) ∂μ) =
      ∫ p : Space3, (C p:ℂ) * ∏ i, 𝓕 (u i : ℝ → ℂ) (-(O p) i) := by
  let ψ := schwartzTensor u
  have hψ := schwartzTensor_apply u
  let ψO := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ O.toContinuousLinearEquiv ψ
  have he := hF (𝓕⁻ ψO)
  rw [FourierTransform.fourier_fourierInv_eq] at he
  calc _ = ∫ x, ψO x ∂μ := by
          apply integral_congr_ae
          exact ae_of_all _ fun x => (hψ (O x)).symm
      _ = _ := he.trans (by
        apply integral_congr_ae
        apply ae_of_all
        intro p
        apply congrArg ((C p:ℂ) * ·)
        rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg]
        change 𝓕 ((ψ : Space3 → ℂ) ∘ O) (-p) = _
        rw [Real.fourier_comp_linearIsometry, show O (-p) = -(O p) from map_neg O p,
          show (ψ : Space3 → ℂ) = tensorTest (fun i => u i) from funext hψ, fourier_tensorTest]
        rfl)

open scoped ComplexConjugate Convolution

def reflectedPacket (φ : ℝ → ℂ) (r : ℝ) : ℂ := conj (φ (-r))

def packetAutocorrelation (φ : ℝ → ℂ) : ℝ → ℂ :=
  φ ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] reflectedPacket φ

theorem fourier_reflectedPacket (φ : ℝ → ℂ) (ξ : ℝ) :
    𝓕 (reflectedPacket φ) ξ = conj (𝓕 φ ξ) := by
  simp_rw [Real.fourier_real_eq_integral_exp_smul, smul_eq_mul]
  erw [← integral_conj]
  conv_lhs => rw [← integral_neg_eq_self]
  apply integral_congr_ae
  apply ae_of_all
  intro t
  norm_num [reflectedPacket, ← Complex.exp_conj, map_mul]
  rw [show (starRingEnd ℂ) (2:ℂ) = 2 by
    rw [show (2:ℂ) = 1+1 by norm_num, map_add, map_one]]
  exact Or.inl rfl

private theorem reflectedPacket_compact {φ : ℝ → ℂ} (hk : HasCompactSupport φ) :
    HasCompactSupport (reflectedPacket φ) :=
  (hk.comp_homeomorph (Homeomorph.neg ℝ)).comp_left (map_zero _)

theorem fourier_packetAutocorrelation {φ : ℝ → ℂ}
    (hc : Continuous φ) (hk : HasCompactSupport φ) (ξ : ℝ) :
    𝓕 (packetAutocorrelation φ) ξ = (‖𝓕 φ ξ‖^2 : ℝ) := by
  have hr : Continuous (reflectedPacket φ) := Complex.continuous_conj.comp
    (hc.comp continuous_neg)
  rw [packetAutocorrelation, Real.fourier_mul_convolution_eq
    (hc.integrable_of_hasCompactSupport hk)
    (hr.integrable_of_hasCompactSupport (reflectedPacket_compact hk)) hc hr,
    fourier_reflectedPacket, Complex.mul_conj']
  norm_cast

theorem packetAutocorrelation_regular {φ : ℝ → ℂ}
    (hs : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    ContDiff ℝ ∞ (packetAutocorrelation φ) ∧ HasCompactSupport (packetAutocorrelation φ) := by
  have hr : Continuous (reflectedPacket φ) := Complex.continuous_conj.comp
    (hs.continuous.comp continuous_neg)
  exact ⟨hk.contDiff_convolution_left (ContinuousLinearMap.mul ℝ ℂ) hs hr.locallyIntegrable,
    hk.convolution (ContinuousLinearMap.mul ℂ ℂ) (reflectedPacket_compact hk)⟩

theorem packetAutocorrelation_zero (φ : ℝ → ℂ) :
    packetAutocorrelation φ 0 = ((∫ x, ‖φ x‖^2 : ℝ) : ℂ) := by
  change (∫ x : ℝ, φ x * conj (φ (-(0-x)))) = _
  simp only [zero_sub, neg_neg, Complex.mul_conj', ← Complex.ofReal_pow, integral_complex_ofReal]

/-- The transverse Fourier factors are the squared amplitudes of the
original complex packets. Both frequency signs follow the inverse transform. -/
theorem twoPoint_transverse_autocorrelation {μ : Measure Space3} {C : Space3 → ℝ}
    (hF : HasTwoPointFourierDensity μ C) (O : Space3 ≃ₗᵢ[ℝ] Space3)
    (v : 𝓢(ℝ,ℂ)) (φ ψ : ℝ → ℂ)
    (hφ : ContDiff ℝ ∞ φ) (kφ : HasCompactSupport φ)
    (hψ : ContDiff ℝ ∞ ψ) (kψ : HasCompactSupport ψ) :
    (∫ x, v ((O x) 0) * packetAutocorrelation φ ((O x) 1) *
        packetAutocorrelation ψ ((O x) 2) ∂μ) =
    ∫ p : Space3, (C p:ℂ) * (𝓕 (v : ℝ → ℂ) (-(O p) 0) *
      (‖𝓕 φ (-(O p) 1)‖^2 : ℝ) * (‖𝓕 ψ (-(O p) 2)‖^2 : ℝ)) := by
  obtain ⟨sφ,cφ⟩ := packetAutocorrelation_regular hφ kφ
  obtain ⟨sψ,cψ⟩ := packetAutocorrelation_regular hψ kψ
  let u : Fin 3 → 𝓢(ℝ,ℂ) := ![v, cφ.toSchwartzMap sφ, cψ.toSchwartzMap sψ]
  have h₁ : (cφ.toSchwartzMap sφ : ℝ → ℂ) = packetAutocorrelation φ := rfl
  have h₂ : (cψ.toSchwartzMap sψ : ℝ → ℂ) = packetAutocorrelation ψ := rfl
  simpa [tensorTest, Fin.prod_univ_three, u, h₁, h₂, mul_assoc,
    fourier_packetAutocorrelation hφ.continuous kφ,
    fourier_packetAutocorrelation hψ.continuous kψ] using twoPoint_tensor_test hF O u

/-- Normal-frequency testing with the full spatial contact. The residual
measure can include a locally integrable density. -/
theorem twoPoint_packet_frequency_test {ν : Measure Space3} {C : Space3 → ℝ}
    (c : ℝ≥0) (hF : HasTwoPointFourierDensity ((c : ℝ≥0∞) • Measure.dirac 0 + ν) C)
    (O : Space3 ≃ₗᵢ[ℝ] Space3) (s : 𝓢(ℝ,ℂ)) (φ ψ : ℝ → ℂ)
    (hφ : ContDiff ℝ ∞ φ) (kφ : HasCompactSupport φ)
    (hψ : ContDiff ℝ ∞ ψ) (kψ : HasCompactSupport ψ)
    (hi : Integrable (fun x : Space3 => (𝓕 s) ((O x) 0) *
      packetAutocorrelation φ ((O x) 1) * packetAutocorrelation ψ ((O x) 2)) ν) :
    (∫ p : Space3, (C p:ℂ) * (s ((O p) 0) *
      (‖𝓕 φ (-(O p) 1)‖^2 : ℝ) * (‖𝓕 ψ (-(O p) 2)‖^2 : ℝ))) =
    (c:ℝ) * ((∫ t : ℝ, s t) * ((∫ u, ‖φ u‖^2 : ℝ) : ℂ) * ((∫ u, ‖ψ u‖^2 : ℝ) : ℂ)) +
    ∫ x : Space3, (𝓕 s) ((O x) 0) * packetAutocorrelation φ ((O x) 1) *
       packetAutocorrelation ψ ((O x) 2) ∂ν := by
  let F (x : Space3) := (𝓕 s) ((O x) 0) * packetAutocorrelation φ ((O x) 1) *
    packetAutocorrelation ψ ((O x) 2)
  have hFF (t : ℝ) : 𝓕 ((𝓕 s : 𝓢(ℝ,ℂ)) : ℝ → ℂ) (-t) = s t := by
    rw [← Real.fourierInv_eq_fourier_neg, ← SchwartzMap.fourierInv_coe,
      FourierTransform.fourierInv_fourier_eq]
  have h0 : (𝓕 s) 0 = ∫ t : ℝ, s t := by
    rw [SchwartzMap.fourier_coe, Real.fourier_eq']
    simp
  have he := twoPoint_transverse_autocorrelation hF O (𝓕 s) φ ψ hφ kφ hψ kψ
  simp only [hFF] at he
  rw [← he]
  change (∫ x : Space3, F x ∂((c:ℝ≥0∞) • Measure.dirac 0 + ν)) = _
  rw [integral_add_measure _ hi, integral_smul_measure, integral_dirac]
  · simp [h0, packetAutocorrelation_zero]
    rfl
  · exact (integrable_dirac (f := F) (by simp)).smul_measure (by simp)

def transverseIntensity (φ ψ : ℝ → ℂ) (k : ℝ × ℝ) : ℂ :=
  ((‖𝓕 φ (-k.1)‖^2 : ℝ) : ℂ) * ((‖𝓕 ψ (-k.2)‖^2 : ℝ) : ℂ)

def spectralSlice (O : Space3 ≃ₗᵢ[ℝ] Space3) (C : Space3 → ℝ) (φ ψ : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ k : ℝ × ℝ, (C (O.symm (xyz t k.1 k.2)) : ℂ) * transverseIntensity φ ψ k

theorem disintegrate_spectral_test (O : Space3 ≃ₗᵢ[ℝ] Space3) (C : Space3 → ℝ)
    (s φ ψ : ℝ → ℂ) (hi : Integrable (fun z : ℝ × ℝ × ℝ =>
      s z.1 * ((C (O.symm (xyz z.1 z.2.1 z.2.2)) : ℂ) * transverseIntensity φ ψ z.2))) :
    (∫ p : Space3, (C p:ℂ) * (s ((O p) 0) *
      (‖𝓕 φ (-(O p) 1)‖^2 : ℝ) * (‖𝓕 ψ (-(O p) 2)‖^2 : ℝ))) =
      ∫ t, s t * spectralSlice O C φ ψ t := by
  let F (t : ℝ) (k : ℝ × ℝ) :=
    s t * ((C (O.symm (xyz t k.1 k.2)) : ℂ) * transverseIntensity φ ψ k)
  have hx (p : Space3) : xyz (p 0) (p 1) (p 2) = p := by
    ext i; fin_cases i <;> rfl
  calc
    _ = ∫ p : Space3, F ((O p) 0) ((O p) 1, (O p) 2) := by
      apply integral_congr_ae
      exact ae_of_all _ fun p => by simp [F, transverseIntensity, hx]; ring
    _ = _ := (integral_normal_transverse O F hi).trans (by
      apply integral_congr_ae
      exact ae_of_all _ fun t => integral_const_mul _ _)

/-- Express a spatial self-correlation as an integral over pair displacements.
The Lebesgue change of variables retains the two original complex amplitudes. -/
theorem packet_displacement_integral (φ ψ : ℝ → ℂ)
    (hφ : Continuous φ) (kφ : HasCompactSupport φ)
    (hψ : Continuous ψ) (kψ : HasCompactSupport ψ)
    (F : ℝ × ℝ → ℂ) (hF : Continuous F) :
    (∫ p : (ℝ×ℝ)×(ℝ×ℝ), (φ p.1.1 * ψ p.1.2) * conj (φ p.2.1 * ψ p.2.2) *
      F (p.1-p.2)) =
      ∫ k : ℝ × ℝ, F k * (packetAutocorrelation φ k.1 * packetAutocorrelation ψ k.2) := by
  let W (a : ℝ×ℝ) := φ a.1 * ψ a.2
  have hW : Continuous W := (hφ.comp continuous_fst).mul (hψ.comp continuous_snd)
  have kW : HasCompactSupport W := by
    apply HasCompactSupport.intro (kφ.prod kψ)
    intro a ha
    by_cases h : a.1 ∈ tsupport φ
    · have hh : a.2 ∉ tsupport ψ := fun h' => ha ⟨h,h'⟩
      simp [W, image_eq_zero_of_notMem_tsupport hh]
    · simp [W, image_eq_zero_of_notMem_tsupport h]
  let B (z : (ℝ×ℝ)×(ℝ×ℝ)) := W (z.1+z.2) * conj (W z.2) * F z.1
  have hB : Continuous B := ((hW.comp (continuous_fst.add continuous_snd)).mul
    (Complex.continuous_conj.comp (hW.comp continuous_snd))).mul (hF.comp continuous_fst)
  let T (z : (ℝ×ℝ)×(ℝ×ℝ)) := (z.1-z.2,z.2)
  have hT : MeasurePreserving T := measurePreserving_sub_prod volume volume
  have hI : Integrable (fun p : (ℝ×ℝ)×(ℝ×ℝ) => W p.1 * conj (W p.2) * F (p.1-p.2)) := by
    apply (((hW.comp continuous_fst).mul (Complex.continuous_conj.comp
      (hW.comp continuous_snd))).mul (hF.comp (continuous_fst.sub continuous_snd))).integrable_of_hasCompactSupport
    apply HasCompactSupport.intro (kW.prod kW)
    intro p hp
    by_cases h : p.1 ∈ tsupport W
    · have hh : p.2 ∉ tsupport W := fun h' => hp ⟨h,h'⟩
      simp [image_eq_zero_of_notMem_tsupport hh]
    · simp [image_eq_zero_of_notMem_tsupport h]
  have hIB : Integrable B := (hT.integrable_comp hB.aestronglyMeasurable).mp (by
    simpa [B, T, Function.comp_def] using hI)
  have he := integral_map (μ := volume) hT.measurable.aemeasurable hB.aestronglyMeasurable
  rw [hT.map_eq] at he
  calc
    _ = ∫ z, B z := by simpa [T, B, W] using he.symm
    _ = _ := (integral_prod B hIB).trans (by
      apply integral_congr_ae
      apply ae_of_all
      intro k
      change (∫ y : ℝ × ℝ, B (k,y)) = F k *
        (packetAutocorrelation φ k.1 * packetAutocorrelation ψ k.2)
      have one (g : ℝ → ℂ) (q : ℝ) :
          (∫ b, g (q+b) * conj (g b)) = packetAutocorrelation g q := by
        change _ = ∫ a, g a * conj (g (-(q-a)))
        simpa using (integral_add_left_eq_self (fun a : ℝ => g a * conj (g (a-q))) q)
      erw [← one φ k.1, ← one ψ k.2, ← integral_prod_mul, ← integral_const_mul]
      apply integral_congr_ae
      apply ae_of_all
      intro b
      simp only [B, W, Prod.fst_add, Prod.snd_add, map_mul]
      ring)

end IsingRotation
end
end

/-! Source 43 · MathlibProbe.IsingUnitNormalPackets. -/
section
/-! The physical lattice normal has speed 2 or 2√2. Changing the time,
the transverse Lebesgue coordinates and the energy measure together
gives the positive spectrum in the orthonormal Fourier frame. -/
noncomputable section
open MeasureTheory Set
open scoped Real NNReal ENNReal ComplexConjugate
namespace IsingScaling.Packet
open IsingRotation

private def stretchTransverse (b : ℝ) (hb : b ≠ 0) : (ℝ×ℝ) ≃ₜ (ℝ×ℝ) where
  toFun p := (b*p.1,p.2)
  invFun p := (b⁻¹*p.1,p.2)
  left_inv p := by ext <;> simp [hb]
  right_inv p := by ext <;> simp [hb]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private theorem stretch_preserving {b : ℝ} (hb : 0 < b) :
    MeasurePreserving (stretchTransverse b hb.ne') volume (ENNReal.ofReal b⁻¹ • volume) := by
  have h : MeasurePreserving (b * ·) volume (ENNReal.ofReal b⁻¹ • volume) :=
    ⟨by fun_prop, (Real.map_volume_mul_left hb.ne').trans (by rw [abs_of_pos (inv_pos.mpr hb)])⟩
  have h2 := h.prod (MeasurePreserving.id (volume : Measure ℝ))
  rwa [Measure.prod_smul_left] at h2

private theorem integral_pair_stretch {b : ℝ} (hb : 0 < b) (F : (ℝ×ℝ)×(ℝ×ℝ) → ℂ) :
    (∫ p : (ℝ×ℝ)×(ℝ×ℝ), F ((b*p.1.1,p.1.2),(b*p.2.1,p.2.2))) =
      (b⁻¹:ℝ) • ((b⁻¹:ℝ) • ∫ p, F p) := by
  let e := (stretchTransverse b hb.ne').toMeasurableEquiv
  let j := ENNReal.ofReal b⁻¹
  have h : MeasurePreserving e volume (j • volume) := stretch_preserving hb
  have hh : MeasurePreserving (e.prodCongr e) volume (j • j • volume) := by
    have hh := h.prod h
    rwa [Measure.prod_smul_left, Measure.prod_smul_right] at hh
  have hI := hh.integral_comp' F
  rw [integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal (by positivity : 0 ≤ b⁻¹)] at hI
  exact hI

private theorem energy_units {ρ : Measure ℝ≥0} (hρ : Integrable PacketFourier.weight ρ)
    (a : ℝ≥0) (ha : 0 < a) :
    ∃ σ : Measure ℝ≥0, Integrable PacketFourier.weight σ ∧
      ∀ t : ℝ, PacketFourier.packet σ t = PacketFourier.packet ρ (t/(a:ℝ)) := by
  let m (E : ℝ≥0) := E/a
  have hm : Measurable m := by dsimp [m]; fun_prop
  refine ⟨ρ.map m, (integrable_map_measure (by apply Measurable.aestronglyMeasurable; unfold PacketFourier.weight; fun_prop)
    hm.aemeasurable).2 ?_, fun t => ?_⟩
  · apply (hρ.const_mul (1+(a:ℝ))).mono'
      (by apply Measurable.aestronglyMeasurable; unfold PacketFourier.weight; dsimp [Function.comp_def,m]; fun_prop)
    apply ae_of_all
    intro E
    have ha' : 0 < (a:ℝ) := ha
    change ‖(1+((E/a:ℝ≥0):ℝ))⁻¹‖ ≤ (1+(a:ℝ))*(1+(E:ℝ))⁻¹
    rw [NNReal.coe_div, Real.norm_of_nonneg (by positivity)]
    field_simp
    nlinarith [NNReal.coe_nonneg E, NNReal.coe_nonneg a]
  · rw [PacketFourier.packet, integral_map hm.aemeasurable (by fun_prop)]
    apply integral_congr_ae
    exact ae_of_all _ fun E => by
      simp [m, abs_of_nonneg (NNReal.coe_nonneg a), div_eq_mul_inv]; ring_nf

def unitSpatialSlice (d : Bool) (f : Space → ℝ) (φ ψ : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ k : ℝ × ℝ, (f (planeFrequency (frameAngle d) t k.1 k.2) : ℂ) *
    (packetAutocorrelation φ k.1 * packetAutocorrelation ψ k.2)

/-- This is derived from the lattice Gibbs spectrum and off-origin spatial
convergence, with the energy scaling fixed by the actual lattice mesh. -/
theorem unitNormal_packet_spectrum_of_source {g : Site → ℝ} {R : ℕ → ℕ} {delay : ℕ} (src : NormalizedPacketSource g R delay) (hR : Filter.Tendsto R Filter.atTop Filter.atTop)
    {f : Space → ℝ} (hf : ContinuousOn f {0}ᶜ) (hsp : OffOriginLimit g R f)
    (hloc : LocallyIntegrable f) (d : Bool) (φ ψ : ℝ → ℂ)
    (hφ : Continuous φ) (kφ : HasCompactSupport φ)
    (hψ : Continuous ψ) (kψ : HasCompactSupport ψ) :
    ∃ σ : Measure ℝ≥0, Integrable PacketFourier.weight σ ∧
      ∀ t : ℝ, t ≠ 0 → PacketFourier.packet σ t = unitSpatialSlice d f φ ψ t := by
  let b := transverseStretch d
  let a := normalStretch d
  have hb : 0 < b := transverseStretch_pos d
  have ha : 0 < a := normalStretch_pos d
  let W (z : ℝ×ℝ) := φ z.1 * ψ z.2
  let e := stretchTransverse b hb.ne'
  let Φ (z : ℝ×ℝ) : ℂ := (b:ℂ) * conj (W (e z))
  have hW : Continuous W := (hφ.comp continuous_fst).mul (hψ.comp continuous_snd)
  have kW : HasCompactSupport W := by
    apply HasCompactSupport.intro (kφ.prod kψ)
    intro z hz
    by_cases h : z.1 ∈ tsupport φ
    · simp [W, image_eq_zero_of_notMem_tsupport (show z.2 ∉ tsupport ψ from fun h' => hz ⟨h,h'⟩)]
    · simp [W, image_eq_zero_of_notMem_tsupport h]
  have hΦ : Continuous Φ := continuous_const.mul (Complex.continuous_conj.comp (hW.comp e.continuous))
  have kΦ : HasCompactSupport Φ := (kW.comp_homeomorph e).comp_left
    (g := fun z : ℂ => (b:ℂ)*conj z) (by simp)
  obtain ⟨ρ,hρ,hr⟩ := complexPlaneTimePacket_weighted_of_source src hR hf hsp hloc d Φ hΦ kΦ
  obtain ⟨σ,hσ,hs⟩ := energy_units hρ (⟨a,ha.le⟩ : ℝ≥0) ha
  refine ⟨σ,hσ,fun t ht => (hs t).trans ?_⟩
  let F (k : ℝ×ℝ) : ℂ := f (planeFrequency (frameAngle d) t k.1 k.2)
  have hF : Continuous F := Complex.continuous_ofReal.comp (hf.comp_continuous
    (continuous_xyz (continuous_const.sub (continuous_fst.mul continuous_const))
      (continuous_const.add (continuous_fst.mul continuous_const)) continuous_snd) (by
      intro k h
      have hn := norm_planeFrequency_sq (frameAngle d) t k.1 k.2
      rw [h,norm_zero] at hn
      nlinarith [sq_pos_of_ne_zero ht, sq_nonneg k.1, sq_nonneg k.2]))
  let J (p : (ℝ×ℝ)×(ℝ×ℝ)) := W p.1 * conj (W p.2) * F (p.1-p.2)
  have hj (z : ℝ×ℝ) :
      f (packetVector d (t/a) z.1 z.2) = f (planeFrequency (frameAngle d) t (b*z.1) z.2) := by
    apply congrArg f
    apply (horizontalFrame (frameAngle d)).injective
    rw [physical_frame, ← horizontalFrame_inv, LinearIsometryEquiv.apply_symm_apply]
    change xyz (a*(t/a)) (b*z.1) z.2 = xyz t (b*z.1) z.2
    rw [show a*(t/a)=t by field_simp]
  change PacketFourier.packet ρ (t / a) = _
  rw [hr (t/a) (div_ne_zero ht ha.ne')]
  calc
    _ = ∫ p : (ℝ×ℝ)×(ℝ×ℝ), (b:ℂ)^2 * J (e p.1,e p.2) := by
      apply integral_congr_ae
      apply ae_of_all
      intro p
      have h := hj (p.1-p.2)
      dsimp only [Prod.fst_sub,Prod.snd_sub] at h
      simp [Φ,J,W,e,stretchTransverse,F,map_mul,h,mul_sub]; ring
    _ = ∫ p, J p := by
      erw [integral_const_mul, show (∫ p : (ℝ×ℝ)×(ℝ×ℝ), J (e p.1,e p.2)) =
          b⁻¹ • (b⁻¹ • ∫ p, J p) from integral_pair_stretch hb J]
      erw [Complex.real_smul, Complex.real_smul]
      rw [Complex.ofReal_inv]
      field_simp [Complex.ofReal_ne_zero.mpr hb.ne']
    _ = _ := packet_displacement_integral φ ψ hφ kφ hψ kψ F hF

/-- Specialization to the free Ising two-point kernel. -/
theorem unitNormal_packet_spectrum {β : ℝ} {g : Site → ℝ} (hβ : 0 ≤ β)
    (hg : IsFreeTwoPoint β g) {R : ℕ → ℕ} (hR : Filter.Tendsto R Filter.atTop Filter.atTop)
    {f : Space → ℝ} (hf : ContinuousOn f {0}ᶜ) (hsp : OffOriginLimit g R f)
    (hloc : LocallyIntegrable f) (d : Bool) (φ ψ : ℝ → ℂ)
    (hφ : Continuous φ) (kφ : HasCompactSupport φ)
    (hψ : Continuous ψ) (kψ : HasCompactSupport ψ) :
    ∃ σ : Measure ℝ≥0, Integrable PacketFourier.weight σ ∧
      ∀ t : ℝ, t ≠ 0 → PacketFourier.packet σ t = unitSpatialSlice d f φ ψ t :=
  unitNormal_packet_spectrum_of_source (normalizedPacketSource_of_free hβ hg R) hR hf hsp hloc d φ ψ hφ kφ hψ kψ

end IsingScaling.Packet
end
end

/-! Source 44 · MathlibProbe.PacketFourierTest. -/
section
/-! The scalar distributional normal-frequency identification in AS-8.
We test first at positive Abel damping, then remove the damping on both
sides. Ordinary smooth tests supported off zero are sufficient. -/
noncomputable section
open MeasureTheory Filter Set
open scoped FourierTransform Real NNReal Topology SchwartzMap ContDiff
namespace IsingRotation.PacketFourier

def damped (ρ : Measure ℝ≥0) (ε t : ℝ) : ℂ := mode ε 0 t * packet ρ t

def spectrum (ρ : Measure ℝ≥0) (ξ : ℝ) : ℂ :=
  ∫ E : ℝ≥0, ((2*(E:ℝ)/((2*π*ξ)^2+(E:ℝ)^2):ℝ):ℂ) ∂ρ

private theorem fourier_damped (ρ : Measure ℝ≥0) (ε ξ : ℝ) :
    𝓕 (damped ρ ε) ξ = ∫ t : ℝ, mode ε (2*π*ξ) t * packet ρ t := by
  rw [Real.fourier_eq']
  apply integral_congr_ae
  apply ae_of_all
  intro t
  simp only [damped, mode, smul_eq_mul, ← mul_assoc, ← Complex.exp_add, show inner ℝ t ξ = ξ*t from rfl]
  congr 2
  push_cast
  ring

private theorem fourier_pair {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) :
    (∫ ξ : ℝ, 𝓕 f ξ * g ξ) = ∫ t : ℝ, f t * 𝓕 g t := by
  simpa using VectorFourier.integral_bilin_fourierIntegral_eq_flip
    (.mul ℂ ℂ) (L := innerₗ ℝ) Real.continuous_fourierChar continuous_inner hf hg

private theorem fourier_damped_bound {ρ : Measure ℝ≥0} (hρ : Integrable weight ρ)
    {ε r ξ : ℝ} (hε : 0 < ε) (hr : 0 < r) (hx : r ≤ |ξ|) :
    ‖𝓕 (damped ρ ε) ξ‖ ≤ (2+1/(2*π*r)) * ∫ E : ℝ≥0, weight E ∂ρ := by
  have hw : 2*π*ξ ≠ 0 := mul_ne_zero (by positivity) (abs_pos.mp (hr.trans_le hx))
  rw [fourier_damped,integral_abel_packet hρ hε]
  rw [← integral_const_mul]
  apply norm_integral_le_of_norm_le (hρ.const_mul _)
  apply ae_of_all
  intro E
  have hp : 0 ≤ (E:ℝ)+ε := add_nonneg E.coe_nonneg hε.le
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  apply (resolvent_bound hw hε.le E).trans
  apply mul_le_mul_of_nonneg_right _ (show 0 ≤ weight E by dsimp [weight]; positivity)
  apply add_le_add_right
  rw [abs_mul, abs_of_pos (by positivity : 0 < 2*π)]
  exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hx (by positivity))

/-- Integrable frequency tests separated from zero identify the Fourier
transform of the time packet against its energy resolvent. The last
integrability hypothesis concerns the undamped pairing with this test. -/
theorem integral_spectrum_mul_test {ρ : Measure ℝ≥0} (hρ : Integrable weight ρ)
    (ψ : ℝ → ℂ) (hψ : Integrable ψ) {r : ℝ} (hr : 0 < r)
    (hsupp : ∀ x : ℝ, ψ x ≠ 0 → r ≤ |x|)
    (htest : Integrable (fun t : ℝ => packet ρ t * 𝓕 ψ t)) :
    (∫ ξ : ℝ, spectrum ρ ξ * ψ ξ) = ∫ t : ℝ, packet ρ t * 𝓕 ψ t := by
  let D := (2+1/(2*π*r)) * ∫ E : ℝ≥0, weight E ∂ρ
  have hD : 0 ≤ D := mul_nonneg (by positivity)
    (integral_nonneg (fun E => show 0 ≤ (1+(E:ℝ))⁻¹ by positivity))
  have hl : Tendsto (fun ε : ℝ => ∫ ξ : ℝ, 𝓕 (damped ρ ε) ξ * ψ ξ)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ ξ : ℝ, spectrum ρ ξ * ψ ξ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun ξ : ℝ => D*‖ψ ξ‖)
    · filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ))] with ε hε
      have hf : Integrable (damped ρ ε) := integrable_abel_packet hρ hε 0
      have hc : Continuous (𝓕 (damped ρ ε)) := VectorFourier.fourierIntegral_continuous
        Real.continuous_fourierChar (innerSL ℝ).continuous₂ hf
      exact hc.aestronglyMeasurable.mul hψ.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ))] with ε hε
      apply ae_of_all
      intro ξ
      by_cases hn : ψ ξ = 0
      · simp [hn]
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (fourier_damped_bound hρ hε hr (hsupp ξ hn)) (norm_nonneg _)
    · exact hψ.norm.const_mul D
    · apply ae_of_all
      intro ξ
      by_cases hn : ψ ξ = 0
      · simp [hn]
      · simp_rw [fourier_damped]
        exact (tendsto_abel_packet hρ (mul_ne_zero (by positivity)
          (abs_pos.mp (hr.trans_le (hsupp ξ hn))))).mul_const (ψ ξ)
  have ht : Tendsto (fun ε : ℝ => ∫ t : ℝ, damped ρ ε t * 𝓕 ψ t)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ t : ℝ, packet ρ t * 𝓕 ψ t)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun t : ℝ => ‖packet ρ t * 𝓕 ψ t‖)
    · apply Eventually.of_forall
      intro ε
      simp only [damped,mul_assoc]
      exact (Continuous.aestronglyMeasurable (f := mode ε 0) (by unfold mode; fun_prop)).mul
        htest.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ))] with ε hε
      apply ae_of_all
      intro t
      simp only [damped, mul_assoc, norm_mul, norm_mode]
      apply mul_le_of_le_one_left (by positivity)
      apply Real.exp_le_one_iff.mpr
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (show 0 < ε from hε).le) (abs_nonneg t)
    · exact htest.norm
    · apply ae_of_all
      intro t
      have hc : Continuous (fun ε : ℝ => mode ε 0 t * (packet ρ t * 𝓕 ψ t)) := by
        unfold mode
        fun_prop
      simpa [damped, mode, mul_assoc] using
        ((hc.tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ))))
  apply tendsto_nhds_unique hl
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ))] with ε hε
  exact (fourier_pair (integrable_abel_packet hρ hε 0) hψ).symm

theorem continuousOn_spectrum {ρ : Measure ℝ≥0} (hρ : Integrable weight ρ) :
    ContinuousOn (spectrum ρ) {0}ᶜ := by
  obtain ⟨μ, hm⟩ := Stieltjes.profile_from_packet ρ 0 (energyWeight_moment hρ)
  let k (ξ : ℝ) : ℂ := (((2*π*ξ)^2:ℝ):ℂ)
  have hk : Continuous k := by dsimp [k]; fun_prop
  have hp (ξ : ℝ) (hx : ξ ∈ ({0}ᶜ:Set ℝ)) : 0 < (2*π*ξ)^2 :=
    sq_pos_of_ne_zero (mul_ne_zero (by positivity) (show ξ ≠ 0 from hx))
  have hmaps : MapsTo k {0}ᶜ Complex.slitPlane := fun x hx =>
    Complex.mem_slitPlane_iff.mpr (Or.inl (hp x hx))
  apply (((Stieltjes.differentiableOn_extension μ).continuousOn).comp hk.continuousOn hmaps).congr
  intro ξ hx
  have h := Stieltjes.extension_posReal μ ⟨_, hp ξ hx⟩
  rw [hm] at h
  unfold spectrum
  rw [integral_complex_ofReal]
  simpa [k] using h.symm

private theorem test_integrable_mul {g : ℝ → ℝ} (hg : Continuous g) (hk : HasCompactSupport g)
    (hs : tsupport g ⊆ ({0}ᶜ : Set ℝ)) (f : ℝ → ℂ) (hc : ContinuousOn f {0}ᶜ) :
    Integrable (fun x => (g x:ℂ)*f x) := by
  apply (ContinuousOn.integrableOn_compact hk
    ((Complex.continuous_ofReal.comp hg).continuousOn.mul (hc.mono hs))).integrable_of_forall_notMem_eq_zero
  intro x hx
  have hzero : g x = 0 := by
    by_contra hh
    exact hx (subset_tsupport g hh)
  simp [hzero]

private theorem norm_packet (ρ : Measure ℝ≥0) (t : ℝ) :
    ‖packet ρ t‖ = ∫ E : ℝ≥0, Real.exp (-(E:ℝ)*|t|) ∂ρ := by
  rw [packet,integral_complex_ofReal,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (integral_nonneg (fun E => (Real.exp_pos _).le))]

theorem integrable_schwartz_time_pair {ρ : Measure ℝ≥0} (hρ : Integrable weight ρ)
    (s : 𝓢(ℝ,ℂ)) : Integrable (fun t : ℝ => packet ρ t * s t) := by
  let B := SchwartzMap.seminorm ℝ 0 0 s
  have hb (t : ℝ) : ‖s t‖ ≤ B := SchwartzMap.norm_le_seminorm ℝ s t
  have hB : 0 ≤ B := (norm_nonneg (s 0)).trans (hb 0)
  have hD : Integrable (damped ρ 1) := integrable_abel_packet hρ zero_lt_one 0
  have hnon (t : ℝ) : mode 1 0 t ≠ 0 := Complex.exp_ne_zero _
  have hmeas : AEStronglyMeasurable (packet ρ) volume := by
    have hp : Continuous (mode 1 0) := by unfold mode; fun_prop
    have hprod := (hp.inv₀ hnon).aestronglyMeasurable.mul hD.aestronglyMeasurable
    change AEStronglyMeasurable (fun t : ℝ => (mode 1 0 t)⁻¹ * damped ρ 1 t) volume at hprod
    simpa only [damped,← mul_assoc, inv_mul_cancel₀ (hnon _),one_mul] using hprod
  have h1 : Integrable (fun E : ℝ≥0 => Real.exp (-(E:ℝ)*|1|)) ρ := by
    simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] using
      (integrable_packet_at hρ (t := 1) one_ne_zero).norm
  have hn := (hD.norm.const_mul (Real.exp 1 * B)).add (s.integrable.norm.const_mul ‖packet ρ 1‖)
  apply hn.mono' (hmeas.mul s.continuous.aestronglyMeasurable)
  apply ae_of_all
  intro t
  change ‖packet ρ t * s t‖ ≤ Real.exp 1 * B * ‖damped ρ 1 t‖ + ‖packet ρ 1‖ * ‖s t‖
  rw [norm_mul]
  by_cases lo : |t| ≤ 1
  · have hg : 1 ≤ Real.exp 1*Real.exp (-1*|t|) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]
      linarith
    have hl : ‖packet ρ t‖ ≤ Real.exp 1 * ‖damped ρ 1 t‖ := by
      rw [damped,norm_mul,norm_mode,← mul_assoc]
      exact le_mul_of_one_le_left (norm_nonneg _) hg
    apply (mul_le_mul hl (hb _) (norm_nonneg _) (by positivity)).trans
    nlinarith [mul_nonneg (norm_nonneg (packet ρ 1)) (norm_nonneg (s t))]
  · have ht : ‖packet ρ t‖ ≤ ‖packet ρ 1‖ := by
      simp only [norm_packet]
      refine integral_mono_of_nonneg (ae_of_all _ fun E => (Real.exp_pos _).le) h1 (ae_of_all _ ?_)
      intro E
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr E.coe_nonneg)
      simpa using le_of_not_ge lo
    apply (mul_le_mul_of_nonneg_right ht (norm_nonneg _)).trans
    exact le_add_of_nonneg_left (by positivity)

/-- Distributional Fourier density of the scalar packet on the complement
of zero, in the cycles convention. Real test functions suffice for
identification of a complex density. -/
def IsPacketFourierDensity (ρ : Measure ℝ≥0) (c : ℂ) (h : ℝ → ℂ) : Prop :=
    ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      tsupport g ⊆ ({0}ᶜ : Set ℝ) →
      let ψ : ℝ → ℂ := fun x => (g x:ℂ)
      (∫ ξ : ℝ, h ξ * ψ ξ) = c*(∫ ξ : ℝ, ψ ξ) + ∫ t : ℝ, packet ρ t * 𝓕 ψ t

/-- Ordinary Fourier-distribution testing identifies the density pointwise
off zero. The absolute convergence of the time pairing is proved here. -/
theorem spectrum_eq_of_distribution {ρ : Measure ℝ≥0} (hρ : Integrable weight ρ)
    (c : ℂ) (h : ℝ → ℂ) (hc : ContinuousOn h {0}ᶜ)
    (hweak : IsPacketFourierDensity ρ c h)
    (ξ : ℝ) (hξ : ξ ≠ 0) : h ξ = c+spectrum ρ ξ := by
  let U : Set ℝ := {0}ᶜ
  have hU : IsOpen U := isOpen_compl_singleton
  let F (x : ℝ) := c+spectrum ρ x
  have hF : ContinuousOn F U := continuousOn_const.add (continuousOn_spectrum hρ)
  have hdiff : ContinuousOn (fun x => h x-F x) U := hc.sub hF
  have he := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume)
    (hdiff.locallyIntegrableOn hU.measurableSet)
  have htest (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (hgk : HasCompactSupport g) (hs : tsupport g ⊆ U) :
      (∫ x : ℝ, g x • (h x-F x)) = 0 := by
    let ψ : ℝ → ℂ := fun x => (g x:ℂ)
    have hψ : Integrable ψ := (Complex.continuous_ofReal.comp hg.continuous).integrable_of_hasCompactSupport
      (hgk.comp_left (show ((0:ℝ):ℂ)=0 from rfl))
    have h0 : 0 ∈ (tsupport g)ᶜ := fun hh => (hs hh) rfl
    obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp (isClosed_tsupport g).isOpen_compl 0 h0
    have hsep (x : ℝ) (hh : ψ x ≠ 0) : r ≤ |x| := by
      by_contra! hsmall
      have hmem := hb (show x ∈ Metric.ball 0 r by simpa [Metric.mem_ball,Real.dist_eq] using hsmall)
      exact hmem (subset_tsupport g (fun h' => hh (by simp [ψ,h'])))
    have hw := hweak g hg hgk hs
    change (∫ x : ℝ, h x * ψ x) = c * (∫ x : ℝ, ψ x) + ∫ t : ℝ, packet ρ t * 𝓕 ψ t at hw
    have hgd : ContDiff ℝ ∞ ψ := Complex.ofRealCLM.contDiff.comp hg
    have hgk' : HasCompactSupport ψ := hgk.comp_left (show ((0:ℝ):ℂ)=0 from rfl)
    have hi : Integrable (fun t : ℝ => packet ρ t * 𝓕 ψ t) :=
      integrable_schwartz_time_pair hρ (𝓕 (hgk'.toSchwartzMap hgd))
    have hid := integral_spectrum_mul_test hρ ψ hψ hr hsep hi
    have heq : (∫ x : ℝ, (g x:ℂ)*h x) = ∫ x : ℝ, (g x:ℂ)*F x := by
      simp_rw [F, mul_add]
      rw [integral_add (hψ.mul_const c)
        (test_integrable_mul hg.continuous hgk hs _ (continuousOn_spectrum hρ))]
      erw [integral_mul_const]
      rw [← hid] at hw
      simpa [ψ,mul_comm] using hw
    simp_rw [Complex.real_smul, mul_sub]
    rw [integral_sub (test_integrable_mul hg.continuous hgk hs _ hc)
      (test_integrable_mul hg.continuous hgk hs _ hF), heq, sub_self]
  have hAE := he htest
  have hh : h =ᵐ[volume.restrict U] F := (ae_restrict_iff' hU.measurableSet).mpr
    (hAE.mono (fun x hh hx => sub_eq_zero.mp (hh hx)))
  exact (Measure.eqOn_open_of_ae_eq hh hU hc hF) (show ξ ∈ U from hξ)

/-- As Abel damping vanishes, the contact term plus the damped normal
Fourier transform tends to the physical density at every nonzero frequency. -/
theorem tendsto_abel_of_distribution {ρ : Measure ℝ≥0} (hρ : Integrable weight ρ)
    (c : ℂ) (h : ℝ → ℂ) (hc : ContinuousOn h {0}ᶜ)
    (hweak : IsPacketFourierDensity ρ c h) {ξ : ℝ} (hx : ξ ≠ 0) :
    Tendsto (fun ε : ℝ => c + ∫ t : ℝ, mode ε (2*π*ξ) t * packet ρ t)
      (𝓝[>] (0:ℝ)) (𝓝 (h ξ)) := by
  rw [spectrum_eq_of_distribution hρ c h hc hweak ξ hx]
  exact (tendsto_abel_packet hρ (mul_ne_zero (by positivity : (2*π:ℝ) ≠ 0) hx)).const_add c

/-- A single measure represents every positive squared normal frequency
of the given physical Fourier density. Neither an Abel comparison nor a
pointwise Fourier identity is required as an input. -/
theorem exists_profile_of_distribution {ρ : Measure ℝ≥0} (hρ : Integrable weight ρ)
    (c : ℝ≥0) (h : ℝ → ℂ) (hc : ContinuousOn h {0}ᶜ)
    (hweak : IsPacketFourierDensity ρ ((c:ℝ):ℂ) h) :
    ∃ μ : FiniteMeasure Stieltjes.Parameter, ∀ (ξ : ℝ) (hx : ξ ≠ 0),
      h ξ = (Stieltjes.profile μ ⟨ξ^2,sq_pos_of_ne_zero hx⟩ : ℂ) := by
  obtain ⟨μ, hm⟩ := exists_profile_abel_cycles hρ c
  refine ⟨μ, fun ξ hx => ?_⟩
  rw [spectrum_eq_of_distribution hρ _ h hc hweak ξ hx]
  exact tendsto_nhds_unique ((tendsto_abel_packet hρ
    (mul_ne_zero (by positivity : (2*π:ℝ) ≠ 0) hx)).const_add ((c:ℝ):ℂ)) (hm ξ hx)

/-- Positive-time transfer data and the physical distributional Fourier
identity give a common Stieltjes measure for the entire punctured normal
frequency axis. The value assigned to the time correlation at zero is
irrelevant; the time Dirac contact is included separately. -/
theorem exists_profile_of_even_time_tests (ρ : Measure ℝ≥0) (K : ℝ → ℝ)
    (hK : IntegrableOn K (Ioc 0 1))
    (hlap : ∀ t : ℝ, 0 < t →
      Integrable (fun E : ℝ≥0 => Real.exp (-t*(E:ℝ))) ρ ∧
      (∫ E : ℝ≥0, Real.exp (-t*(E:ℝ)) ∂ρ) = K t)
    (c : ℝ≥0) (h : ℝ → ℂ) (hc : ContinuousOn h {0}ᶜ)
    (htest : ∀ s : 𝓢(ℝ,ℂ), (∫ ξ : ℝ, h ξ * s ξ) =
      ((c:ℝ):ℂ) * (∫ ξ : ℝ, s ξ) + ∫ t : ℝ, (K |t|:ℂ) * (𝓕 s) t) :
    ∃ μ : FiniteMeasure Stieltjes.Parameter, ∀ (ξ : ℝ) (hx : ξ ≠ 0),
      h ξ = (Stieltjes.profile μ ⟨ξ^2,sq_pos_of_ne_zero hx⟩ : ℂ) := by
  apply exists_profile_of_distribution (integrable_weight_of_time_correlation K hK hlap) c h hc
  intro g hg hgk _
  let ψ : ℝ → ℂ := fun x => (g x:ℂ)
  have hd : ContDiff ℝ ∞ ψ := Complex.ofRealCLM.contDiff.comp hg
  have hk : HasCompactSupport ψ := hgk.comp_left (show ((0:ℝ):ℂ)=0 from rfl)
  let s := hk.toSchwartzMap hd
  change (∫ ξ : ℝ, h ξ * ψ ξ) = ((c:ℝ):ℂ) * (∫ ξ : ℝ, ψ ξ) +
    ∫ t : ℝ, packet ρ t * 𝓕 ψ t
  apply (htest s).trans
  congr 1
  apply integral_congr_ae
  filter_upwards [volume.ae_ne (0:ℝ)] with t ht
  have he := (hlap |t| (abs_pos.mpr ht)).2
  have hp : packet ρ t = (K |t|:ℂ) := by
    rw [packet, integral_complex_ofReal, ← he]
    congr 1
    apply integral_congr_ae
    exact ae_of_all _ fun E => congrArg Real.exp
      (show -(E:ℝ) * abs t = -(abs t) * (E:ℝ) by ring)
  rw [hp]
  rfl

end IsingRotation.PacketFourier
end
end

/-! Source 45 · MathlibProbe.ModulatedPacketLocalization. -/
section
/-! Physical compactly supported transverse packets, in cycles per unit length.
The minus sign in the Fourier readout is the one in the inverse-transform test. -/
noncomputable section
open MeasureTheory Set Filter
open scoped FourierTransform SchwartzMap Real NNReal ENNReal Topology ContDiff
namespace IsingRotation

def modulatedPacket (φ : ℝ → ℂ) (d k x : ℝ) : ℂ :=
  ((Real.sqrt d : ℂ)⁻¹ * Complex.exp (((-2*π*x*k:ℝ):ℂ)*Complex.I)) * φ (x/d)

theorem modulatedPacket_regular (φ : ℝ → ℂ) (hs : ContDiff ℝ ∞ φ)
    (hk : HasCompactSupport φ) {d : ℝ} (hd : 0 < d) (k : ℝ) :
    ContDiff ℝ ∞ (modulatedPacket φ d k) ∧ HasCompactSupport (modulatedPacket φ d k) := by
  constructor
  · unfold modulatedPacket
    have he : ContDiff ℝ ∞ (fun x : ℝ => ((-2*π*x*k:ℝ):ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (by fun_prop : ContDiff ℝ ∞ (fun x : ℝ => -2*π*x*k))
    exact (contDiff_const.mul ((he.mul contDiff_const).cexp)).mul
      (hs.comp (by fun_prop : ContDiff ℝ ∞ (fun x : ℝ => x/d)))
  · have hc : HasCompactSupport (fun x : ℝ => φ (x/d)) := by
      simpa only [div_eq_mul_inv, Homeomorph.coe_mulRight₀, Function.comp_def] using
        (hk.comp_homeomorph (Homeomorph.mulRight₀ d⁻¹ (inv_ne_zero hd.ne')))
    exact hc.mul_left

theorem fourier_modulatedPacket_neg (φ : ℝ → ℂ) {d : ℝ} (hd : 0 < d) (k u : ℝ) :
    𝓕 (modulatedPacket φ d k) (-u) = (Real.sqrt d : ℂ) * 𝓕 φ (-(d*(u-k))) := by
  simp only [Real.fourier_real_eq_integral_exp_smul, smul_eq_mul]
  let f (x : ℝ) := Complex.exp (((-2*π*x*(-(d*(u-k))):ℝ):ℂ)*Complex.I) * φ x
  have hi : (∫ x : ℝ, Complex.exp (((-2*π*x*(-u):ℝ):ℂ)*Complex.I) * modulatedPacket φ d k x) =
      (Real.sqrt d : ℂ)⁻¹ * ∫ x : ℝ, f (x/d) := by
    erw [← integral_const_mul]
    apply integral_congr_ae
    apply ae_of_all
    intro x
    unfold modulatedPacket f
    dsimp only
    have he : (((-2*π*x*(-u):ℝ):ℂ)*Complex.I) + (((-2*π*x*k:ℝ):ℂ)*Complex.I) =
        (((-2*π*(x/d)*(-(d*(u-k))):ℝ):ℂ)*Complex.I) := by
      push_cast
      field_simp [show (d:ℂ) ≠ 0 by exact_mod_cast hd.ne']
      ring
    rw [← he,Complex.exp_add]
    ring
  erw [hi, Measure.integral_comp_div, abs_of_pos hd, Complex.real_smul,← mul_assoc]
  have hs : (Real.sqrt d : ℂ)^2 = (d:ℂ) := by exact_mod_cast Real.sq_sqrt hd.le
  have hn : (Real.sqrt d : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hd).ne'
  have hcancel : (Real.sqrt d : ℂ)⁻¹ * d = (Real.sqrt d:ℂ) := by
    rw [← hs, sq, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]
  rw [hcancel]

theorem fourier_modulatedPacket_power (φ : ℝ → ℂ) {d : ℝ} (hd : 0 < d) (k u : ℝ) :
    ‖𝓕 (modulatedPacket φ d k) (-u)‖^2 = d*‖𝓕 φ (-(d*(u-k)))‖^2 := by
  rw [fourier_modulatedPacket_neg φ hd k u, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, Real.sq_sqrt hd.le]

def packetPowerLaw (φ : 𝓢(ℝ,ℂ)) : Measure ℝ :=
  volume.withDensity (fun x : ℝ => ((‖𝓕 φ (-x)‖₊^2 : ℝ≥0) : ℝ≥0∞))

theorem integral_packetPowerLaw (φ : 𝓢(ℝ,ℂ)) (F : ℝ → ℝ) :
    (∫ x : ℝ, F x ∂packetPowerLaw φ) = ∫ x : ℝ, ‖𝓕 φ (-x)‖^2*F x := by
  rw [packetPowerLaw, integral_withDensity_eq_integral_smul (by fun_prop)]
  rfl

theorem packetPowerLaw_probability (φ : 𝓢(ℝ,ℂ)) (h : (∫ x : ℝ, ‖φ x‖^2) = 1) :
    IsProbabilityMeasure (packetPowerLaw φ) := by
  constructor
  apply (ENNReal.toReal_eq_one_iff _).mp
  have hz := integral_packetPowerLaw φ (fun _ => 1)
  simp only [integral_const, smul_eq_mul, mul_one] at hz
  change ((packetPowerLaw φ) univ).toReal = 1
  change ((packetPowerLaw φ) univ).toReal = _ at hz
  rw [hz,integral_neg_eq_self (fun x : ℝ => ‖𝓕 φ x‖^2), SchwartzMap.integral_norm_sq_fourier, h]

def packetPlaneLaw (φ : 𝓢(ℝ,ℂ)) : Measure (ℝ × ℝ) :=
  (packetPowerLaw φ).prod (packetPowerLaw φ)

theorem packetPlaneLaw_probability (φ : 𝓢(ℝ,ℂ)) (h : (∫ x : ℝ, ‖φ x‖^2) = 1) :
    IsProbabilityMeasure (packetPlaneLaw φ) := by
  have := packetPowerLaw_probability φ h
  unfold packetPlaneLaw
  infer_instance

/-- Any nonzero physical test bump can be normalized before logarithmic
angular or normal-frequency tests are chosen. -/
theorem exists_unit_packet (φ : ℝ → ℂ) (hs : ContDiff ℝ ∞ φ)
    (hk : HasCompactSupport φ) {x : ℝ} (hx : φ x ≠ 0) :
    ∃ (a : ℝ) (ψ : 𝓢(ℝ,ℂ)), 0 < a ∧ HasCompactSupport (ψ : ℝ → ℂ) ∧
      (∀ t, ψ t = (a:ℂ)*φ t) ∧ (∫ t : ℝ, ‖ψ t‖^2) = 1 := by
  let m : ℝ := ∫ t : ℝ, ‖φ t‖^2
  have hkc : HasCompactSupport (fun t : ℝ => ‖φ t‖^2) :=
    hk.comp_left (g := fun w : ℂ => ‖w‖^2) (by simp)
  have hm : 0 < m := Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (μ := volume) (f := fun t : ℝ => ‖φ t‖^2) (x := x) (hs.continuous.norm.pow 2)
    hkc (fun t => sq_nonneg _) (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))
  let a : ℝ := (Real.sqrt m)⁻¹
  have ha : 0 < a := inv_pos.mpr (Real.sqrt_pos.mpr hm)
  let f (t : ℝ) : ℂ := (a:ℂ)*φ t
  have hf : ContDiff ℝ ∞ f := contDiff_const.mul hs
  have hfk : HasCompactSupport f := hk.mul_left
  refine ⟨a, hfk.toSchwartzMap hf, ha, hfk, fun _ => rfl, ?_⟩
  change (∫ t : ℝ, ‖(a:ℂ)*φ t‖^2) = 1
  simp only [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
  rw [integral_const_mul]
  change ((Real.sqrt m)⁻¹)^2 * m = 1
  rw [inv_pow, Real.sq_sqrt hm.le, inv_mul_cancel₀ hm.ne']

theorem exists_unit_compact_packet :
    ∃ ψ : 𝓢(ℝ,ℂ), HasCompactSupport (ψ : ℝ → ℂ) ∧ (∫ t : ℝ, ‖ψ t‖^2) = 1 := by
  let b : ContDiffBump (0:ℝ) := ⟨1,2,by norm_num,by norm_num⟩
  let f (t : ℝ) : ℂ := (b t : ℝ)
  have hs : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp b.contDiff
  have hk : HasCompactSupport f := b.hasCompactSupport.comp_left (show ((0:ℝ):ℂ)=0 from rfl)
  have h0 : b 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
  have hf : f 0 ≠ 0 := by simp [f,h0]
  obtain ⟨_, ψ, _, hψ, _, hmass⟩ := exists_unit_packet f hs hk hf
  exact ⟨ψ,hψ,hmass⟩

theorem integral_packetPlaneLaw (φ : 𝓢(ℝ,ℂ)) (F : ℝ × ℝ → ℝ) :
    (∫ x, F x ∂packetPlaneLaw φ) =
    ∫ x : ℝ × ℝ, F x * ‖𝓕 φ (-x.1)‖^2 * ‖𝓕 φ (-x.2)‖^2 := by
  let w (x : ℝ) : ℝ≥0 := ‖𝓕 φ (-x)‖₊^2
  have hw : Measurable w := by unfold w; fun_prop
  unfold packetPlaneLaw packetPowerLaw
  rw [prod_withDensity hw.coe_nnreal_ennreal hw.coe_nnreal_ennreal]
  change (∫ x, F x ∂(volume : Measure (ℝ × ℝ)).withDensity
    (fun x => ((w x.1 * w x.2 : ℝ≥0) : ℝ≥0∞))) = _
  rw [integral_withDensity_eq_integral_smul (by fun_prop)]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by change (w x.1 : ℝ) * (w x.2 : ℝ) * F x = _; simp [w]; ring

theorem integral_localized_packets (φ : 𝓢(ℝ,ℂ)) (F : ℝ × ℝ → ℝ)
    {d : ℝ} (hd : 0 < d) (k : ℝ × ℝ) :
    (∫ x : ℝ × ℝ, F x * ‖𝓕 (modulatedPacket φ d k.1) (-x.1)‖^2 *
      ‖𝓕 (modulatedPacket φ d k.2) (-x.2)‖^2) =
    ∫ v, F (k + d⁻¹ • v) ∂packetPlaneLaw φ := by
  let G (v : ℝ × ℝ) := F (k + d⁻¹ • v) * ‖𝓕 φ (-v.1)‖^2 * ‖𝓕 φ (-v.2)‖^2
  rw [integral_packetPlaneLaw]
  change _ = ∫ v : ℝ × ℝ, G v
  simp_rw [fourier_modulatedPacket_power _ hd]
  calc _ = ∫ x : ℝ × ℝ, d^2 * G (d • (x - k)) := by
          apply integral_congr_ae
          apply ae_of_all
          intro x
          unfold G
          dsimp only
          rw [inv_smul_smul₀ hd.ne', show k + (x-k)=x by abel]
          change _ = d^2 * (F x * ‖𝓕 φ (-(d*(x.1-k.1)))‖^2 * ‖𝓕 φ (-(d*(x.2-k.2)))‖^2)
          simp only [SchwartzMap.fourier_coe]
          ring
       _ = _ := by
          rw [integral_const_mul,
            integral_sub_right_eq_self (μ := volume) (fun x : ℝ × ℝ => G (d • x)) k,
            Measure.integral_comp_smul]
          simp [Module.finrank_prod, abs_of_pos hd, smul_eq_mul, hd.ne']

theorem packetAverage_modulated (φ : 𝓢(ℝ,ℂ)) (C : Space3 → ℝ)
    (α v t z : ℝ) (n : ℕ) :
    (∫ x : ℝ × ℝ, C (planeFrequency α v x.1 x.2) *
      ‖𝓕 (modulatedPacket φ (n+1) t) (-x.1)‖^2 *
      ‖𝓕 (modulatedPacket φ (n+1) z) (-x.2)‖^2) =
    packetAverage (packetPlaneLaw φ) C α v t z n := by
  simpa only [packetAverage, one_div, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul] using
    integral_localized_packets φ (fun x => C (planeFrequency α v x.1 x.2))
      (d := (n:ℝ)+1) (by positivity) (t,z)

/-- The actual Fourier intensities of one fixed modulated bump per
transverse direction recover the given point of the spectral density. -/
theorem tendsto_modulated_packets (φ : 𝓢(ℝ,ℂ)) (hunit : (∫ x : ℝ, ‖φ x‖^2)=1)
    (C : Space3 → ℝ) (hc : ContinuousOn C {0}ᶜ) (hB : BoundedAwayFromOrigin C)
    (α v t z : ℝ) (hv : 0 < v) :
    Tendsto (fun n : ℕ => ∫ x : ℝ × ℝ, C (planeFrequency α v x.1 x.2) *
      ‖𝓕 (modulatedPacket φ (n+1) t) (-x.1)‖^2 *
      ‖𝓕 (modulatedPacket φ (n+1) z) (-x.2)‖^2)
      atTop (𝓝 (C (planeFrequency α v t z))) := by
  have := packetPlaneLaw_probability φ hunit
  simpa only [packetAverage_modulated] using packetAverage_tendsto (packetPlaneLaw φ)
    C hc hB α v t z hv

end IsingRotation
end
end

/-! Source 46 · MathlibProbe.PhysicalPacketRotation. -/
section
/-! From the original compact test packets in two physical lattice directions
to rotation of the tangent measure and its off-origin density. -/
noncomputable section
open MeasureTheory Filter Set
open scoped NNReal ENNReal Real FourierTransform SchwartzMap Topology ContDiff
namespace IsingRotation

theorem spectralSlice_modulated (φ : 𝓢(ℝ,ℂ)) (C : Space3 → ℝ)
    (α v t z : ℝ) (n : ℕ) :
    spectralSlice (horizontalFrame α) C (modulatedPacket φ (n+1) t)
      (modulatedPacket φ (n+1) z) v =
    (packetAverage (packetPlaneLaw φ) C α v t z n : ℂ) := by
  rw [← packetAverage_modulated]
  unfold spectralSlice
  rw [← integral_complex_ofReal]
  apply integral_congr_ae
  apply ae_of_all
  intro k
  simp only [horizontalFrame_inv, transverseIntensity, Complex.ofReal_mul, mul_assoc]

end IsingRotation
namespace IsingScaling
open IsingRotation

def HasPhysicalPacketProfiles (C : Space → ℝ) : Prop :=
  ∀ (d : Bool) (φ ψ : ℝ → ℂ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ContDiff ℝ ∞ ψ → HasCompactSupport ψ → ∃ m : FiniteMeasure Stieltjes.Parameter,
    ∀ (ξ : ℝ) (hξ : ξ ≠ 0), spectralSlice (horizontalFrame (Packet.frameAngle d)) C φ ψ ξ =
      (Stieltjes.profile m ⟨ξ^2,sq_pos_of_ne_zero hξ⟩ : ℂ)

theorem directionalProfiles_of_packet_profiles_and_base {C : Space → ℝ}
    (hbase : ∀ i : ℤ, ∃ d : Bool, ∀ v u z, C (planeFrequency ((i:ℝ)*(π/4)) v u z) =
      C (planeFrequency (Packet.frameAngle d) v u z))
    (hc : ContinuousOn C {0}ᶜ)
    (hB : BoundedAwayFromOrigin C) (hP : HasPhysicalPacketProfiles C) :
    HasDirectionalProfiles C := by
  intro z _ i w
  obtain ⟨d, hdir⟩ := hbase i
  obtain ⟨φ, hφ, hunit⟩ := exists_unit_compact_packet
  let r := Real.exp w
  have hr : 0 < r := Real.exp_pos _
  let α := Packet.frameAngle d
  let F (x : Stieltjes.Frequency) := C (planeFrequency α (Real.sqrt (x:ℝ)) r z)
  have hreg (n : ℕ) (k : ℝ) := modulatedPacket_regular φ (φ.smooth ⊤) hφ
    (d := (n:ℝ)+1) (by positivity) k
  choose m hm using fun n : ℕ => hP d (modulatedPacket φ (n+1) r) (modulatedPacket φ (n+1) z)
    (hreg n r).1 (hreg n r).2 (hreg n z).1 (hreg n z).2
  have htF (x : Stieltjes.Frequency) :
      Tendsto (fun n => Stieltjes.profile (m n) x) atTop (𝓝 (F x)) := by
    have ha (n : ℕ) : Stieltjes.profile (m n) x =
        packetAverage (packetPlaneLaw φ) C α (Real.sqrt (x:ℝ)) r z n := by
      have he := hm n (Real.sqrt (x:ℝ)) (Real.sqrt_pos.mpr x.2).ne'
      rw [spectralSlice_modulated] at he
      have he' := congrArg Complex.re he.symm
      simpa only [Complex.ofReal_re,Real.sq_sqrt x.2.le] using he'
    simp_rw [ha]
    have := packetPlaneLaw_probability φ hunit
    exact packetAverage_tendsto _ C hc hB α _ r z (Real.sqrt_pos.mpr x.2)
  obtain ⟨M, hM⟩ := (htF ⟨1, by norm_num⟩).bddAbove_range
  obtain ⟨ν, _, hν⟩ := Stieltjes.exists_profile_of_tendsto m M.toNNReal
    (fun n => (hM (Set.mem_range_self n)).trans (Real.le_coe_toNNReal _)) F htF
  obtain ⟨ν', hν'⟩ := Stieltjes.exists_profile_rescaled ν (r^2) (sq_pos_of_pos hr)
  refine ⟨ν', fun x => ?_⟩
  rw [hν',hν]
  change C (planeFrequency α (Real.sqrt (r^2*(x:ℝ))) r z) = _
  rw [Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le, ← hdir]
  unfold planeFrequency transverseValue
  change C (xyz _ _ _) = C (xyz (r * _) (r * _) _)
  congr 2 <;> ring

theorem directionalProfiles_of_physical_packet_profiles {β : ℝ} {μ : Measure Space}
    [IsLocallyFiniteMeasure μ] (ht : IsTwoPointTangent β μ)
    {C : Space → ℝ} (hF : HasTwoPointFourierDensity μ C)
    (hL : LocallyIntegrable C volume) (hc : ContinuousOn C {0}ᶜ)
    (hB : BoundedAwayFromOrigin C) (hP : HasPhysicalPacketProfiles C) :
    HasDirectionalProfiles C :=
  directionalProfiles_of_packet_profiles_and_base (Packet.tangent_frequency_base ht hF hL hc)
    hc hB hP

theorem tangent_rotation_of_physical_packet_profiles {β : ℝ} {μ : Measure Space}
    [IsLocallyFiniteMeasure μ] (ht : IsTwoPointTangent β μ)
    {C : Space → ℝ} (hF : HasTwoPointFourierDensity μ C)
    (hL : LocallyIntegrable C volume) (hc : ContinuousOn C {0}ᶜ)
    (hB : BoundedAwayFromOrigin C) (hP : HasPhysicalPacketProfiles C) :
    ∀ O : Space ≃ₗᵢ[ℝ] Space, μ.map O = μ ∧
      ∀ (c : ℝ≥0∞), c ≠ ⊤ → ∀ (f : Space → ℝ≥0∞), Measurable f →
        ContinuousOn f {0}ᶜ → μ = c • Measure.dirac 0 + volume.withDensity f →
        ∀ x : Space, x ≠ 0 → f (O x) = f x := by
  intro O
  have h := tangent_rotation_of_directionalProfiles ht hF hL hc hB.on_spectator
    (directionalProfiles_of_physical_packet_profiles ht hF hL hc hB hP) O
  exact ⟨h, fun c hc' f hf hfc hd => spatialDensity_invariant_of_map_eq μ c hc' f hf hfc hd O h⟩

end IsingScaling
end
end

/-! Source 47 · MathlibProbe.IsingPhysicalPacketIdentification. -/
section
/-! Identify the transfer spectrum of the original spin packets with
normal-frequency tests of the spatial Fourier density, retaining the
spatial contact and using mathlib's cycles-per-unit convention. -/
noncomputable section
open MeasureTheory Set Filter
open scoped FourierTransform SchwartzMap ContDiff Topology NNReal ENNReal
namespace IsingScaling.Packet
open IsingRotation

theorem weighted_schwartz {A : Space → ℝ} (hL : LocallyIntegrable A)
    (hB : BoundedAwayFromOrigin A) (hm : Measurable A) (v : 𝓢(Space,ℂ)) :
    Integrable (fun x => (A x:ℂ)*v x) := by
  let K := Metric.closedBall (0:Space) 1
  have kK : IsCompact K := isCompact_closedBall _ _
  have hK : IntegrableOn (fun x => (A x:ℂ)*v x) K :=
    IntegrableOn.mul_continuousOn (hL.integrableOn_isCompact kK).ofReal v.continuous.continuousOn kK
  obtain ⟨b,hb⟩ := hB 1 one_pos
  have hK' : IntegrableOn (fun x => (A x:ℂ)*v x) Kᶜ :=
    v.integrable.integrableOn.bdd_mul (Complex.measurable_ofReal.comp hm).aestronglyMeasurable
      (ae_restrict_of_forall_mem kK.measurableSet.compl fun x hx => by
        rw [Complex.norm_real]
        apply hb
        exact le_of_lt (by simpa [K, Metric.mem_closedBall, dist_zero_right] using hx))
  simpa using hK.union hK'

private def sectionWeight (O : Space ≃ₗᵢ[ℝ] Space) (A : Space → ℝ)
    (u w : 𝓢(ℝ,ℂ)) (t : ℝ) : ℂ :=
  ∫ k : ℝ × ℝ, (A (O.symm (xyz t k.1 k.2)) : ℂ) * (u k.1 * w k.2)

private def frameTensor (O : Space ≃ₗᵢ[ℝ] Space) (v u w : 𝓢(ℝ,ℂ)) : 𝓢(Space,ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ O.toContinuousLinearEquiv
    (schwartzTensor ![v,u,w])

private theorem frameTensor_apply (O : Space ≃ₗᵢ[ℝ] Space)
    (v u w : 𝓢(ℝ,ℂ)) (x : Space) :
    frameTensor O v u w x = v ((O x) 0) * u ((O x) 1) * w ((O x) 2) := by
  change schwartzTensor _ (O x) = _
  simp [schwartzTensor_apply,tensorTest,Fin.prod_univ_three]

private theorem frame_pairing' (O : Space ≃ₗᵢ[ℝ] Space) {A : Space → ℝ}
    (v u w : 𝓢(ℝ,ℂ)) (hi : Integrable (fun x => (A x:ℂ) * frameTensor O v u w x)) :
    (∫ x : Space, (A x:ℂ) * (v ((O x) 0) * u ((O x) 1) * w ((O x) 2))) =
      ∫ t, v t * sectionWeight O A u w t := by
  simp only [frameTensor_apply] at hi
  let F (t : ℝ) (k : ℝ×ℝ) :=
    v t * ((A (O.symm (xyz t k.1 k.2)) : ℂ) * (u k.1*w k.2))
  have hx (p : Space) : xyz (p 0) (p 1) (p 2) = p := by ext i; fin_cases i <;> rfl
  have he (p : Space) : F ((O p) 0) ((O p) 1,(O p) 2) =
      (A p:ℂ)*(v ((O p) 0)*u ((O p) 1)*w ((O p) 2)) := by
    simp [F,hx]; ring
  have hiF : Integrable (Function.uncurry F) :=
    (integrable_normal_transverse_iff O F).mp (by simpa only [he] using hi)
  calc
    _ = ∫ p : Space, F ((O p) 0) ((O p) 1,(O p) 2) := by simp only [he]
    _ = _ := (integral_normal_transverse O F hiF).trans (by
      apply integral_congr_ae
      exact ae_of_all _ fun t => integral_const_mul _ _)

private theorem fourier_frameTensor (O : Space ≃ₗᵢ[ℝ] Space)
    (v u w : 𝓢(ℝ,ℂ)) (x : Space) :
    (𝓕 (frameTensor O v u w)) x = (𝓕 v) ((O x) 0) * (𝓕 u) ((O x) 1) * (𝓕 w) ((O x) 2) := by
  rw [SchwartzMap.fourier_coe]
  change 𝓕 ((schwartzTensor ![v,u,w] : Space → ℂ) ∘ O) x = _
  rw [Real.fourier_comp_linearIsometry,
    show (schwartzTensor ![v,u,w] : Space → ℂ) = tensorTest (fun i => (![v,u,w] i : 𝓢(ℝ,ℂ))) from
      funext (schwartzTensor_apply _), fourier_tensorTest, Fin.prod_univ_three]
  rfl

private theorem sectionWeight_continuousOn (O : Space ≃ₗᵢ[ℝ] Space) {A : Space → ℝ}
    (hc : ContinuousOn A {0}ᶜ) (hB : BoundedAwayFromOrigin A) (u w : 𝓢(ℝ,ℂ)) :
    ContinuousOn (sectionWeight O A u w) {0}ᶜ := by
  have hm := measurable_of_continuousOn_compl_singleton 0 hc
  let p (t : ℝ) (k : ℝ×ℝ) := O.symm (xyz t k.1 k.2)
  have hn (t : ℝ) (k : ℝ×ℝ) : ‖t‖ ≤ ‖p t k‖ := by
    rw [show ‖p t k‖ = ‖xyz t k.1 k.2‖ from O.symm.norm_map _]
    exact PiLp.norm_apply_le (p := 2) (xyz t k.1 k.2) (0:Fin 3)
  have hclock (k : ℝ×ℝ) : Continuous (fun t => p t k) :=
    O.symm.continuous.comp (continuous_xyz continuous_id continuous_const continuous_const)
  have hplane (t : ℝ) : Continuous (p t) :=
    O.symm.continuous.comp (continuous_xyz continuous_const continuous_fst continuous_snd)
  intro t ht
  have ht₀ : 0 < ‖t‖ := norm_pos_iff.mpr ht
  obtain ⟨b,hb⟩ := hB (‖t‖/2) (by positivity)
  have hi : Integrable (fun k : ℝ×ℝ => u k.1 * w k.2) := u.integrable.mul_prod w.integrable
  suffices h : ContinuousAt (sectionWeight O A u w) t from h.continuousWithinAt
  change Tendsto (fun r => ∫ k : ℝ×ℝ, (A (p r k):ℂ) * (u k.1*w k.2)) (𝓝 t) _
  apply tendsto_integral_filter_of_dominated_convergence (fun k : ℝ×ℝ => b*‖u k.1*w k.2‖)
  · apply Filter.Eventually.of_forall
    intro r
    exact (((Complex.measurable_ofReal.comp hm).comp (hplane r).measurable).mul
      (u.continuous.measurable.comp measurable_fst |>.mul
        (w.continuous.measurable.comp measurable_snd))).aestronglyMeasurable
  · filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds (by linarith : ‖t‖/2 < ‖t‖))] with r hr
    apply ae_of_all
    intro k
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_right (hb _ (le_trans (le_of_lt hr) (hn _ k))) (norm_nonneg _)
  · exact hi.norm.const_mul b
  · apply ae_of_all
    intro k
    have hz : p t k ≠ 0 := norm_pos_iff.mp (ht₀.trans_le (hn t k))
    have hcomp : Tendsto (fun r : ℝ => A (p r k)) (𝓝 t) (𝓝 (A (p t k))) :=
      (hc.continuousAt (isOpen_compl_singleton.mem_nhds hz)).tendsto.comp
        ((hclock k).continuousAt (x := t)).tendsto
    exact (Complex.continuous_ofReal.continuousAt.tendsto.comp hcomp).mul_const _

/-- The full real AS-8 profile for one smooth transverse product packet.
Spatial convergence, the density decomposition and the Fourier estimates
are explicit inputs. The frequency profile is derived from the Gibbs law. -/
theorem physical_spectralSlice_profile_of_source {g : Site → ℝ} {R : ℕ → ℕ} {delay : ℕ} (src : NormalizedPacketSource g R delay) (hR : Tendsto R atTop atTop) {f : Space → ℝ}
    (hf : ContinuousOn f {0}ᶜ) (hsp : OffOriginLimit g R f)
    (hloc : LocallyIntegrable f) (hbound : BoundedAwayFromOrigin f) (hn : ∀ x, 0 ≤ f x)
    {μ : Measure Space} (c : ℝ≥0)
    (hμ : μ = (c:ℝ≥0∞) • Measure.dirac 0 + volume.withDensity (fun x => ENNReal.ofReal (f x)))
    {C : Space → ℝ} (hF : ∀ q : 𝓢(Space,ℂ), q 0 = 0 →
      (∫ x, (𝓕 q) x ∂μ) = ∫ p, (C p:ℂ)*q p)
    (hc : ContinuousOn C {0}ᶜ) (hB : BoundedAwayFromOrigin C)
    (d : Bool) (φ ψ : ℝ → ℂ) (hφ : ContDiff ℝ ∞ φ) (kφ : HasCompactSupport φ)
    (hψ : ContDiff ℝ ∞ ψ) (kψ : HasCompactSupport ψ) :
    ∃ m : FiniteMeasure Stieltjes.Parameter, ∀ (ξ : ℝ) (hx : ξ ≠ 0),
      spectralSlice (horizontalFrame (frameAngle d)) C φ ψ ξ =
        (Stieltjes.profile m ⟨ξ^2,sq_pos_of_ne_zero hx⟩ : ℂ) := by
  obtain ⟨σ,hσ,hphys⟩ := unitNormal_packet_spectrum_of_source src hR hf hsp hloc d φ ψ
    hφ.continuous kφ hψ.continuous kψ
  let O := horizontalFrame (frameAngle d)
  obtain ⟨sφ,tφ⟩ := packetAutocorrelation_regular hφ kφ
  obtain ⟨sψ,tψ⟩ := packetAutocorrelation_regular hψ kψ
  let u := tφ.toSchwartzMap sφ
  let w := tψ.toSchwartzMap sψ
  have hu (t : ℝ) : (𝓕⁻ u) t = ((‖𝓕 φ (-t)‖^2:ℝ):ℂ) := by
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg]
    exact fourier_packetAutocorrelation hφ.continuous kφ _
  have hw (t : ℝ) : (𝓕⁻ w) t = ((‖𝓕 ψ (-t)‖^2:ℝ):ℂ) := by
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg]
    exact fourier_packetAutocorrelation hψ.continuous kψ _
  have hsl : sectionWeight O C (𝓕⁻ u) (𝓕⁻ w) = spectralSlice O C φ ψ := by
    funext t; simp only [sectionWeight,spectralSlice,transverseIntensity,hu,hw]
  let c' : ℝ≥0 := ⟨(c:ℝ)*(∫ t, ‖φ t‖^2)*(∫ t, ‖ψ t‖^2), by positivity⟩
  apply PacketFourier.exists_profile_of_distribution hσ c' _
    (hsl ▸ sectionWeight_continuousOn O hc hB (𝓕⁻ u) (𝓕⁻ w))
  intro v hv kv hv0
  let s := (kv.comp_left (g := Complex.ofReal) rfl).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hv)
  have hs (t : ℝ) : s t = (v t:ℂ) := rfl
  let ν : Measure Space := volume.withDensity (fun x => ENNReal.ofReal (f x))
  let F (x : Space) := (𝓕 s) ((O x) 0) * u ((O x) 1) * w ((O x) 2)
  have hfM := measurable_of_continuousOn_compl_singleton 0 hf
  have hνM : Measurable (fun x => ENNReal.ofReal (f x)) := hfM.ennreal_ofReal
  have hfin : ∀ᵐ x ∂(volume:Measure Space), ENNReal.ofReal (f x) < ⊤ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hiφ := weighted_schwartz hloc hbound hfM (frameTensor O (𝓕 s) u w)
  have hspat := frame_pairing' O (𝓕 s) u w hiφ
  have hi : Integrable F ν := by
    apply (integrable_withDensity_iff_integrable_smul' hνM hfin).2
    simpa only [F, frameTensor_apply, ENNReal.toReal_ofReal (hn _), Complex.real_smul] using hiφ
  let T := frameTensor O s (𝓕⁻ u) (𝓕⁻ w)
  have hnull : (0:ℝ) ∉ tsupport v := fun h => (hv0 h) rfl
  have hT0 : T 0 = 0 := by simp [T,frameTensor_apply,hs,image_eq_zero_of_notMem_tsupport hnull]
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp (isClosed_tsupport _ |>.isOpen_compl.mem_nhds hnull)
  obtain ⟨b,hb⟩ := hB ε hε
  have hmc := measurable_of_continuousOn_compl_singleton 0 hc
  have hzero (x : Space) (hx : ‖x‖ < ε) : T x = 0 := by
    have hnorm : ‖(O x) 0‖ ≤ ‖x‖ := (PiLp.norm_apply_le (p:=2) (O x) 0).trans_eq (O.norm_map x)
    have hnot : (O x) 0 ∉ tsupport v := he (by simpa [Metric.mem_ball] using hnorm.trans_lt hx)
    simp [T,frameTensor_apply,hs,image_eq_zero_of_notMem_tsupport hnot]
  have hit : Integrable (fun p => (C p:ℂ)*T p) := by
    apply (T.integrable.norm.const_mul b).mono'
      ((Complex.measurable_ofReal.comp hmc).aestronglyMeasurable.mul T.continuous.aestronglyMeasurable)
    apply ae_of_all
    intro p
    change ‖(C p:ℂ)*T p‖ ≤ b*‖T p‖
    by_cases hp : ε ≤ ‖p‖
    · rw [norm_mul, Complex.norm_real]; exact mul_le_mul_of_nonneg_right (hb _ hp) (norm_nonneg _)
    · simp [hzero p (lt_of_not_ge hp)]
  have hfreq := frame_pairing' O s (𝓕⁻ u) (𝓕⁻ w) hit
  have hTφ (p : Space) : (𝓕 T) p = F p := by
    simp only [T, fourier_frameTensor, FourierTransform.fourier_fourierInv_eq, F]
  have hfrom := (hF T hT0).symm
  simp only [T,frameTensor_apply,hTφ] at hfrom
  rw [hfreq,hsl,hμ] at hfrom
  have hzeroF : F 0 = (∫ t, s t) * ((∫ u, ‖φ u‖^2:ℝ):ℂ) * ((∫ u, ‖ψ u‖^2:ℝ):ℂ) := by
    have hsz : (𝓕 s) 0 = ∫ t, s t := by rw [SchwartzMap.fourier_coe,Real.fourier_eq']; simp
    simpa [F,hsz,u,w] using congrArg₂ (fun (a b:ℂ) => (∫ t, s t)*a*b)
      (packetAutocorrelation_zero φ) (packetAutocorrelation_zero ψ)
  have hid : Integrable F ((c:ℝ≥0∞) • Measure.dirac (0:Space)) :=
    (integrable_dirac (f := F) (by simp)).smul_measure (by simp)
  rw [integral_add_measure hid hi,integral_smul_measure,integral_dirac,hzeroF] at hfrom
  have hres : (∫ x, F x ∂ν) = ∫ t : ℝ, PacketFourier.packet σ t * (𝓕 s) t := by
    rw [integral_withDensity_eq_integral_toReal_smul hνM hfin]
    simp only [ENNReal.toReal_ofReal (hn _)]
    apply hspat.trans
    apply integral_congr_ae
    filter_upwards [volume.ae_ne (0:ℝ)] with t ht
    rw [hphys t ht,mul_comm]
    rfl
  change _ = ((c:ℝ):ℂ)*_ + (∫ x, F x ∂ν) at hfrom
  rw [hres] at hfrom
  change (∫ t, spectralSlice O C φ ψ t * s t) = (c':ℂ) * (∫ t, s t) +
    ∫ t, PacketFourier.packet σ t * (𝓕 s) t
  calc
    _ = ∫ t, s t * spectralSlice O C φ ψ t := by
      apply integral_congr_ae; exact ae_of_all _ fun _ => mul_comm _ _
    _ = _ := hfrom.trans (by
      change _ = (((c:ℝ)*(∫ t, ‖φ t‖^2)*(∫ t, ‖ψ t‖^2):ℝ):ℂ) * _ + _
      simp only [Complex.ofReal_mul]
      ring)

/-- Specialization to the free Ising two-point kernel. -/
theorem physical_spectralSlice_profile {β : ℝ} {g : Site → ℝ} (hβ : 0 ≤ β)
    (hg : IsFreeTwoPoint β g) {R : ℕ → ℕ} (hR : Tendsto R atTop atTop) {f : Space → ℝ}
    (hf : ContinuousOn f {0}ᶜ) (hsp : OffOriginLimit g R f)
    (hloc : LocallyIntegrable f) (hbound : BoundedAwayFromOrigin f) (hn : ∀ x, 0 ≤ f x)
    {μ : Measure Space} (c : ℝ≥0)
    (hμ : μ = (c:ℝ≥0∞) • Measure.dirac 0 + volume.withDensity (fun x => ENNReal.ofReal (f x)))
    {C : Space → ℝ} (hF : ∀ q : 𝓢(Space,ℂ), q 0 = 0 →
      (∫ x, (𝓕 q) x ∂μ) = ∫ p, (C p:ℂ)*q p)
    (hc : ContinuousOn C {0}ᶜ) (hB : BoundedAwayFromOrigin C)
    (d : Bool) (φ ψ : ℝ → ℂ) (hφ : ContDiff ℝ ∞ φ) (kφ : HasCompactSupport φ)
    (hψ : ContDiff ℝ ∞ ψ) (kψ : HasCompactSupport ψ) :
    ∃ m : FiniteMeasure Stieltjes.Parameter, ∀ (ξ : ℝ) (hx : ξ ≠ 0),
      spectralSlice (horizontalFrame (frameAngle d)) C φ ψ ξ =
        (Stieltjes.profile m ⟨ξ^2,sq_pos_of_ne_zero hx⟩ : ℂ) :=
  physical_spectralSlice_profile_of_source (normalizedPacketSource_of_free hβ hg R) hR hf hsp hloc hbound hn c hμ hF hc hB d φ ψ hφ kφ hψ kψ

end IsingScaling.Packet

namespace IsingScaling
open IsingRotation Packet

/-- For a lattice Gibbs tangent with the stated spatial and Fourier estimates,
both parts of the rotation conclusion follow from the Gibbs packet spectrum. -/
theorem tangent_rotation_of_gibbs_spatial_limit {β : ℝ} {μ : Measure Space}
    [IsLocallyFiniteMeasure μ] (ht : IsTwoPointTangent β μ)
    {g : Site → ℝ} (hβ : 0 ≤ β) (hg : IsFreeTwoPoint β g) {R : ℕ → ℕ}
    (hR : Tendsto R atTop atTop) {f : Space → ℝ}
    (hf : ContinuousOn f {0}ᶜ) (hsp : OffOriginLimit g R f)
    (hloc : LocallyIntegrable f) (hbound : BoundedAwayFromOrigin f) (hn : ∀ x, 0 ≤ f x)
    (c : ℝ≥0)
    (hμ : μ = (c:ℝ≥0∞) • Measure.dirac 0 + volume.withDensity (fun x => ENNReal.ofReal (f x)))
    {C : Space → ℝ} (hF : HasTwoPointFourierDensity μ C)
    (hL : LocallyIntegrable C) (hc : ContinuousOn C {0}ᶜ) (hB : BoundedAwayFromOrigin C) :
    ∀ O : Space ≃ₗᵢ[ℝ] Space, μ.map O = μ ∧ ∀ x ≠ 0, f (O x) = f x := by
  have hP : HasPhysicalPacketProfiles C :=
    physical_spectralSlice_profile hβ hg hR hf hsp hloc hbound hn c hμ (fun q _ => hF q) hc hB
  intro O
  obtain ⟨hmap, hd⟩ := tangent_rotation_of_physical_packet_profiles ht hF hL hc hB hP O
  refine ⟨hmap, fun x hx => (ENNReal.ofReal_eq_ofReal_iff (hn _) (hn _)).1 ?_⟩
  exact hd c (by simp) _ (measurable_of_continuousOn_compl_singleton 0 hf).ennreal_ofReal
    (ENNReal.continuous_ofReal.comp_continuousOn hf) hμ x hx

end IsingScaling
end
end
