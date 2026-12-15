import StrictIsing.Duality
import StrictIsing.Amplitude

/-! Spectral rigidity for the family of actual subcritical lattice limits.
The shell and transform assumptions are explicit. No topology or compact
space of profiles, maximizing sequence or Coulomb member is supplied. -/
noncomputable section
namespace StrictIsing.Cubic
open Filter MeasureTheory
open scoped Topology Classical

def shellDensity (cut : ℤ → XYZ → ℝ) (i : Tangent) (x y z : ℝ) : ℝ :=
  if hp : 0 < x^2+y^2+z^2 then
    ∑' k, ∫ u : XYZ, amplitude cut i k u * shellCos ⟨(x,y,z),hp⟩ u
  else 0

/-- All frequency statements are for the same cutoff and the same
two-point family. A sufficient condition on individual cosine integrals
is an absolute bound plus four integrations by parts on each shell. -/
structure FourierInput where
  cut : ℤ → XYZ → ℝ
  regular : Cutoff cut
  C : ℝ
  nonneg : 0 ≤ C
  bound : ∀ (i : Tangent) (k : ℤ) (p : NonzeroFrequency),
    ‖∫ u : XYZ, amplitude cut i k u * shellCos p u‖ ≤
      C * (4:ℝ)^k * min 1 (((4:ℝ)^k * frequencySquare p)⁻¹^2)
  tests : ∀ i : Tangent, GaussianTests i.val (shellDensity cut i)
  mirrors : ∀ i, MirrorLines (shellDensity cut i)

namespace FourierInput

theorem shells (H : FourierInput) (hc : IsCompact spatialFamily) :
    FourierShells (shellDensity H.cut) (shellIntegral volume (amplitude H.cut) weightedCos) := by
  refine fourierShells_of_cosine H.regular.meas H.regular.dom (amplitude_extract H.cut hc)
    ?_ H.nonneg H.bound
  intro i p
  unfold shellDensity
  rw [dif_pos p.property]

theorem closed_dilations (H : FourierInput) (i : Tangent) (t : ℝ) (ht : 0 < t) :
    ∃ j : Tangent, ∀ x y z,
      normalizedDensity (shellDensity H.cut j) x y z =
        normalizedDensity (shellDensity H.cut i) (t*x) (t*y) (t*z) := by
  obtain ⟨K,R,h,hf⟩ := i.property
  have hd := hf.dilate (inv_pos.mpr ht)
  let j : Tangent := ⟨⟨_,hd.continuous⟩,⟨_,_,_,hd⟩⟩
  exact ⟨j,(H.tests i).dilate (H.tests j) ht (fun _ => rfl)⟩

theorem positive (H : FourierInput) (i : Tangent) (hi : i.val ≠ 0) :
    ∃ x y z : ℝ, 0 < x^2+y^2+z^2 ∧ 0 < normalizedDensity (shellDensity H.cut i) x y z := by
  by_contra! h
  have he (p : NonzeroFrequency) : spectrumProfile (shellDensity H.cut i) p = 0 := by
    exact le_antisymm (h _ _ _ p.property)
      (mul_nonneg p.property.le ((H.mirrors i).nonneg _ _ _ p.property))
  apply hi
  ext x
  obtain ⟨T,ht⟩ := (H.tests i).inverse x
  simp only [he, zero_mul,integral_zero] at ht
  have h0 := tendsto_nhds_unique ht tendsto_const_nhds
  exact (mul_eq_zero.mp h0).resolve_left (radius_pos x).ne'

theorem realize (H : FourierInput)
    (st : ∀ k : ℝ, 0 ≤ k → ∀ z y, pair k z y = pair k 0 (y-z))
    (hc : IsCompact spatialFamily) (hne : ∃ f ∈ spatialFamily, f ≠ 0) :
    ∃ K R h A, 0 < A ∧ BubbleScales bubble Kχ K R h ∧ Coulomb K R h A := by
  obtain ⟨f,hf,hn⟩ := hne
  obtain ⟨j,M,hm,he⟩ := (H.shells hc).exists_coulomb_member
    ⟨⟨f,hf⟩,H.positive ⟨f,hf⟩ hn⟩ H.closed_dilations H.mirrors
  obtain ⟨K,R,h,hg⟩ := j.property
  obtain ⟨A,ha,hA⟩ := (H.tests j).coulomb (fun x => (hg.envelope x).1) hm he
  exact ⟨K,R,h,A,ha,hg.scales,hg.to_coulomb st hA⟩

end FourierInput
end StrictIsing.Cubic
