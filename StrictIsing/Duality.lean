import StrictIsing.Spatial
import StrictIsing.Positive
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Regularized cosine testing. These two limits are hypotheses. They
are stated at general spectra, before the extremal member is selected. -/
noncomputable section
namespace StrictIsing.Cubic
open Filter MeasureTheory
open scoped Topology Classical

abbrev XYZ := ℝ × ℝ × ℝ

def radius (x : Punctured) : ℝ := Real.sqrt (∑ i, (x.val i)^2)

theorem radius_pos (x : Punctured) : 0 < radius x := by
  apply Real.sqrt_pos.mpr
  have hn : ∃ i, x.val i ≠ 0 := by
    by_contra! h
    exact x.property (funext h)
  obtain ⟨i,hi⟩ := hn
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩

def gauss (n : ℕ) (u : XYZ) : ℝ :=
  Real.exp (-(u.1^2 + u.2.1^2 + u.2.2^2) / ((n:ℝ)+1))

def invWeight (n : ℕ) (u : XYZ) : ℝ :=
  gauss n u * Real.cos u.1 / ((2*Real.pi)^3 * (u.1^2 + u.2.1^2 + u.2.2^2))

/-- The spatial argument at zero can be assigned arbitrarily. -/
def puncture (u : XYZ) : Punctured :=
  if hu : (![u.1,u.2.1,u.2.2] : Fin 3 → ℝ) ≠ 0 then ⟨_,hu⟩
  else ⟨fun _ => 1, fun h => one_ne_zero (congrFun h 0)⟩

/-- At scale s the tested spatial field is s f(s·). Its normalized
transform is the original profile evaluated at p/s. -/
def forwardTest (g : Punctured → ℝ) (p : NonzeroFrequency) (n : ℕ) :=
  frequencySquare p * ∫ u : XYZ, g (puncture u) * gauss n u * shellCos p u

/-- The inverse change of coordinates uses a rotation taking e₁ to x/|x|
and a frequency scaling by 1/|x|. Only the displayed testing property of
the change of coordinates is needed. -/
structure GaussianTests (g : Punctured → ℝ) (F : ℝ → ℝ → ℝ → ℝ) : Prop where
  forward : ∀ (s : ℝ) (hs : 0 < s) (p : NonzeroFrequency),
    Tendsto (forwardTest (fun x => s * g (stretch hs x)) p) atTop
      (𝓝 (normalizedDensity F (p.val.1/s) (p.val.2.1/s) (p.val.2.2/s)))
  inverse : ∀ x : Punctured, ∃ T : XYZ → NonzeroFrequency,
    Tendsto (fun n => ∫ u : XYZ, spectrumProfile F (T u) * invWeight n u)
      atTop (𝓝 (radius x * g x))

variable {f g : Punctured → ℝ} {F G : ℝ → ℝ → ℝ → ℝ}

theorem GaussianTests.at_one (hf : GaussianTests f F) (p : NonzeroFrequency) :
    Tendsto (forwardTest f p) atTop (𝓝 (spectrumProfile F p)) := by
  have he (x : Punctured) : stretch one_pos x = x := Subtype.ext (one_smul ℝ _)
  simpa only [spectrumProfile,he,one_mul,div_one] using hf.forward 1 one_pos p

theorem GaussianTests.dilate (hf : GaussianTests f F) (hg : GaussianTests g G)
    {t : ℝ} (ht : 0 < t)
    (he : ∀ x, g x = t⁻¹ * f (stretch (inv_pos.mpr ht) x))
    (x y z : ℝ) :
    normalizedDensity G x y z = normalizedDensity F (t*x) (t*y) (t*z) := by
  by_cases hp : 0 < x^2+y^2+z^2
  · let p : NonzeroFrequency := ⟨(x,y,z),hp⟩
    have hu := hf.forward _ (inv_pos.mpr ht) p
    rw [← funext he] at hu
    have hlim := tendsto_nhds_unique (hg.at_one p) hu
    simpa only [p, spectrumProfile, div_inv_eq_mul, mul_comm] using hlim
  · have hh : x^2+y^2+z^2 = 0 := by nlinarith [sq_nonneg x,sq_nonneg y,sq_nonneg z]
    have h0 : (t*x)^2+(t*y)^2+(t*z)^2 = 0 := by
      rw [show (t*x)^2+(t*y)^2+(t*z)^2 = t^2*(x^2+y^2+z^2) by ring, hh, mul_zero]
    simp only [normalizedDensity, hh, h0, zero_mul]

theorem GaussianTests.zero (hf : GaussianTests f F)
    (hz : ∀ x, f x = 0) (p : NonzeroFrequency) : spectrumProfile F p = 0 := by
  apply tendsto_nhds_unique (hf.at_one p)
  have hu : forwardTest f p = fun _ => 0 := by
    funext n
    simp only [forwardTest, hz, zero_mul,integral_zero,mul_zero]
  rw [hu]
  exact tendsto_const_nhds

theorem GaussianTests.coulomb (hf : GaussianTests f F) (hn : ∀ x, 0 ≤ f x)
    {M : ℝ} (hm : 0 < M) (hc : ∀ x y z : ℝ, 0 < x^2+y^2+z^2 →
      F x y z = M/(x^2+y^2+z^2)) :
    ∃ A : ℝ, 0 < A ∧ ∀ x, f x = A / Real.sqrt (∑ i, (x.val i)^2) := by
  have he (p : NonzeroFrequency) : spectrumProfile F p = M := by
    unfold spectrumProfile normalizedDensity
    rw [hc _ _ _ p.property, mul_div_cancel₀ _ p.property.ne']
  have hl (x : Punctured) : Tendsto (fun n => ∫ u : XYZ, M * invWeight n u)
      atTop (𝓝 (radius x * f x)) := by
    obtain ⟨T,ht⟩ := hf.inverse x
    simpa only [he] using ht
  let x₀ := puncture (1,0,0)
  let A := radius x₀ * f x₀
  have ha (x : Punctured) : f x = A / radius x := by
    rw [eq_div_iff (radius_pos x).ne', mul_comm]
    exact tendsto_nhds_unique (hl x) (hl x₀)
  refine ⟨A,?_,ha⟩
  rcases (mul_nonneg (radius_pos x₀).le (hn x₀)).eq_or_lt with h0|h0
  · have hz (x : Punctured) : f x = 0 := by rw [ha, show A = 0 from h0.symm, zero_div]
    let p : NonzeroFrequency := ⟨(1,0,0),by norm_num⟩
    exact False.elim (hm.ne' ((he p).symm.trans (hf.zero hz p)))
  · exact h0

end StrictIsing.Cubic
