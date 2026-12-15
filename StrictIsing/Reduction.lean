import StrictIsing.SameScale
import StrictIsing.Spectral
import StrictIsing.Power

/-! Conditional reduction of the strict power bound.
The hypotheses below have NOT been established for the physical model in Lean. -/
noncomputable section
namespace StrictIsing.Cubic
open Filter IsingModel.Ambient
open scoped Topology

/-- A compact spectral family. The final field requires a genuine lattice
realization of any positive Coulomb member, with the original scale envelope. -/
structure Atlas where
  I : Type
  topology : TopologicalSpace I
  compact : @CompactSpace I topology
  F : I → ℝ → ℝ → ℝ → ℝ
  spectrum : @SpectralFamily I topology (fun i => normalizedDensity (F i))
  mirrors : ∀ i, MirrorLines (F i)
  realize : ∀ i M, 0 < M → (∀ x y z : ℝ, 0 < x^2+y^2+z^2 →
      F i x y z = M/(x^2+y^2+z^2)) →
    ∃ K R h A, 0 < A ∧ BubbleScales bubble Kχ K R h ∧ Coulomb K R h A

/-- First continuum input. Selection, including the annular mass estimate,
is separate from construction of Fourier transforms and their line measures. -/
def CompactnessInput : Prop :=
  ∀ K R, BubbleSequence bubble Kχ K R → Nonempty Atlas

theorem Atlas.coulomb (f : Atlas) :
    ∃ K R h A, 0 < A ∧ BubbleScales bubble Kχ K R h ∧ Coulomb K R h A := by
  letI : TopologicalSpace f.I := f.topology
  letI : CompactSpace f.I := f.compact
  obtain ⟨i,M,hm,he⟩ := exists_coulomb_member f.spectrum f.mirrors
  exact f.realize i M hm he

def third (R : ℝ) : Site := fun i => if i = 2 then (⌊R⌋₊ : ℤ) else 0

def moving (K R h : ℕ → ℝ) (n : ℕ) (a : Site) :=
  deficit (K n) a (-(third (R n))) 0 (third (R n)) / h n ^ 2

/-- Staying off the axis is convenient for distinctness and the inner mass. -/
def core (R : ℝ) : Finset Site :=
  (cubicBox 3 ⌊R/4⌋₊).filter (fun a => (R/8 : ℝ) ≤ a 0)

/-- Only the observation geometry, translation identity and finite current
identities are required here. There is no lower bound for J in this input. -/
def WindowInput : Prop :=
  ∀ K R h A, 0 < A → BubbleScales bubble Kχ K R h → Coulomb K R h A →
    ∀ᶠ n in atTop, 0 < K n ∧ ∀ a ∈ core (R n),
      Nonempty (Window (K n) (R n) a (-(third (R n))) 0 (third (R n)))

/-- The test-function estimates on the *same* sequence. See VALIDATION.md. -/
def ReflectionInput : Prop :=
  ∀ K R h A, 0 < A → BubbleScales bubble Kχ K R h → Coulomb K R h A →
    ∀ c : ℝ, 0 < c → Nonempty (TestData (moving K R h) (fun n => core (R n)) c)

def SignInput : Prop :=
  ∀ K R h : ℝ, 0 < K → 1 ≤ R →
    ∀ x, 0 ≤ deficit K x (-(third R)) 0 (third R) / h^2

theorem exclude (windows : WindowInput) (tests : ReflectionInput) (sign : SignInput)
    {K R h : ℕ → ℝ} {A : ℝ} (ha : 0 < A)
    (hs : BubbleScales bubble Kχ K R h) (hc : Coulomb K R h A) : False := by
  have hw := windows K R h A ha hs hc
  have hp : 0 < lower A := by unfold lower; positivity
  obtain ⟨t⟩ := tests K R h A ha hs hc (lower A) hp
  apply t.impossible hp
  · filter_upwards [hw, hs.2.1.eventually (eventually_ge_atTop 1)] with n hwin hr
    exact sign _ _ _ hwin.1 hr
  · filter_upwards [hw, same_scale_lower ha hs hc] with n hwin hb
    intro x hx
    exact hb hwin.1 _ _ _ _ (hwin.2 x hx).some

theorem relative_conditional (h : 0 < Kχ)
    (cmp : ∀ k, 0 ≤ k → k < Kχ → Comparison k)
    (atlas : CompactnessInput) (windows : WindowInput)
    (tests : ReflectionInput) (sign : SignInput) : RelativeBubbleBound bubble Kχ := by
  by_contra bad
  obtain ⟨K,R,seq⟩ := select_scales h cmp bad
  obtain ⟨k,r,s,A,ha,hs,hc⟩ := (atlas K R seq).some.coulomb
  exact exclude windows tests sign ha hs hc

theorem strict_conditional (h : 0 < Kχ)
    (cmp : ∀ k, 0 ≤ k → k ≤ Kχ → Comparison k)
    (atlas : CompactnessInput) (windows : WindowInput)
    (tests : ReflectionInput) (sign : SignInput) : StrictPower :=
  power_of_relative cmp (relative_conditional h (fun k hk he => cmp k hk he.le)
    atlas windows tests sign)

end StrictIsing.Cubic
