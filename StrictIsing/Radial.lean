import StrictIsing.Transverse
import StrictIsing.AxisProfile
import StrictIsing.PlaneMass
import StrictIsing.PolarMass
import StrictIsing.Midpoint
import StrictIsing.Blowup

/-! The zero transverse frequency suffices once a spatial limit is radial.
The individual layers need not be integrable. We only integrate their differences. -/
noncomputable section
namespace StrictIsing.Cubic
open Filter Set MeasureTheory
open scoped Topology Classical

theorem SpatialLimit.radial_monotone {K R h : ℕ → ℝ} {f : Punctured → ℝ} {F : ℝ → ℝ}
    (st : ∀ k : ℝ, 0 ≤ k → ∀ z y, pair k z y = pair k 0 (y-z))
    (hf : SpatialLimit K R h f) (rad : ∀ x : Punctured, f x = F (∑ i, x.val i^2)) :
    AntitoneOn (fun r : ℝ => r * F (r^2)) (Ioi 0) := by
  obtain ⟨hc,hn,hm,ht⟩ := hf.profile_properties rad
  apply antitone_of_midpoint hc
  intro a c ha hac
  let b := (a+c)/2
  have hc' := ha.trans_le hac
  have hab : a ≤ b := by unfold b; linarith
  have hbc : b ≤ c := by unfold b; linarith
  let G (x : ℝ × ℝ) :=
    F (a^2 + x.1^2 + x.2^2) - 2*F (b^2 + x.1^2 + x.2^2) + F (c^2 + x.1^2 + x.2^2)
  have cont (s : ℝ) (hs : 0 < s) : Continuous (fun x : ℝ × ℝ => F (s^2 + x.1^2 + x.2^2)) :=
    hc.comp_continuous ((continuous_const.add (continuous_fst.pow 2)).add
      (continuous_snd.pow 2)) (fun x => show 0 < s^2 + x.1^2 + x.2^2 by positivity)
  have cg : Continuous G :=
    ((cont a ha).sub (continuous_const.mul (cont b (ha.trans_le hab)))).add (cont c hc')
  obtain ⟨hi,he⟩ := polar_mass_three hc hn hm ht ha hab hbc
  have hpos := Plane.integral_nonneg_of_posDef G cg hi (fun s w =>
    hf.transverse st rad a c ha hc' s id w)
  unfold G at hpos
  rw [he] at hpos
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hpos Real.pi_pos)

theorem realize_radial (hc : IsCompact spatialFamily)
    (st : ∀ k : ℝ, 0 ≤ k → ∀ z y, pair k z y = pair k 0 (y-z))
    {f : ContinuousMap Punctured ℝ} (hf : f ∈ spatialFamily) (hne : f ≠ 0)
    (rad : Radial f) :
    ∃ K R h A, 0 < A ∧ BubbleScales bubble Kχ K R h ∧ Coulomb K R h A := by
  obtain ⟨F,hF⟩ := rad
  obtain ⟨K,R,h,hs⟩ := hf
  obtain ⟨g,A,⟨k,r,t,hg⟩,ha,hA⟩ := radial_blowup hc (f := f) ⟨K,R,h,hs⟩ hne hF
    (hs.radial_monotone st hF)
  exact ⟨k,r,t,A,ha,hg.scales,hg.to_coulomb st hA⟩

end StrictIsing.Cubic
