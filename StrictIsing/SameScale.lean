import StrictIsing.Decay
import StrictIsing.Test
import StrictIsing.CubicCurrent

/-! Local uniform Coulomb convergence, on the very same scales as the
bubble envelope, implies a uniform lower bound on a core of moving marks.
An observation set and the current identities are required explicitly. -/
noncomputable section
namespace StrictIsing.Cubic
open Filter IsingModel.Ambient FourColour
open scoped Topology Classical

def separation (x y : Site) (R : ℝ) :=
  Real.sqrt (∑ i, ((x i : ℝ) - y i)^2) / R

def Coulomb (K R h : ℕ → ℝ) (A : ℝ) : Prop :=
  ∀ l L ε : ℝ, 0 < l → l ≤ L → 0 < ε → ∀ᶠ n in atTop, ∀ x y : Site,
    l ≤ separation x y (R n) → separation x y (R n) ≤ L →
    |pair (K n) x y / h n - A / separation x y (R n)| < ε

def band (x z : Site) (R : ℝ) := 1 ≤ separation x z R ∧ separation x z R ≤ 12

def lower (A : ℝ) := (A/24)^8 / (8 * (2*A)^4 * 3)

/-- Observation set of diameter at most 2R in the maximum norm, cardinality
at least R³ and in the Euclidean band [R,12R] from all four marks.
The last two fields need translation invariance and finite switching. -/
structure Window (K R : ℝ) (a b c d : Site) where
  U : Finset Site
  size : R^3 ≤ (U.card : ℝ)
  diameter : ∀ z ∈ U, ∀ y ∈ U, y - z ∈ cubicBox 3 ⌊2 * R⌋₊
  distances : ∀ z ∈ U, band a z R ∧ band b z R ∧ band c z R ∧ band d z R
  translate : ∀ z ∈ U, ∀ y ∈ U, pair K z y = pair K 0 (y-z)
  current : FiniteCurrents K U a b c d

theorem Window.square {k R : ℝ} {a b c d : Site} (w : Window k R a b c d) :
    (∑ z ∈ w.U, ∑ y ∈ w.U, pair k z y ^ 2) ≤ (w.U.card : ℝ) * bubble k ⌊2 * R⌋₊ := by
  calc
    _ ≤ ∑ _z ∈ w.U, bubble k ⌊2 * R⌋₊ := by
      apply Finset.sum_le_sum
      intro z hz
      have hi : Function.Injective (fun y : Site => y - z) := fun _ _ he => sub_left_inj.mp he
      have sub : w.U.image (fun y => y - z) ⊆ cubicBox 3 ⌊2 * R⌋₊ := by
        intro x hx
        obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
        exact w.diameter z hz y hy
      refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun x => pair k 0 x ^ 2) sub (fun _ _ _ => sq_nonneg _))
      rw [Finset.sum_image hi.injOn]
      exact le_of_eq (Finset.sum_congr rfl fun y hy => by rw [w.translate z hz y hy])
    _ = _ := by simp

theorem band_bounds {K R h : ℕ → ℝ} {A : ℝ} (ha : 0 < A)
    (hs : BubbleScales bubble Kχ K R h) (hf : Coulomb K R h A) :
    ∀ᶠ n in atTop, ∀ x z, band x z (R n) →
      A/24 * h n ≤ pair (K n) x z ∧ pair (K n) x z ≤ 2*A * h n := by
  filter_upwards [hf 1 12 (A/24) one_pos (by norm_num) (by positivity)] with n hn
  intro x z hx
  obtain ⟨hl,hu⟩ := hx
  have hp := zero_lt_one.trans_le hl
  have low := div_le_div_of_nonneg_left ha.le hp hu
  have high := div_le_div_of_nonneg_left ha.le zero_lt_one hl
  obtain ⟨h₁,h₂⟩ := abs_lt.mp (hn x z hl hu)
  have hh := (hs.1 n).2.2.2
  exact ⟨(le_div_iff₀ hh).mp (by linarith), (div_le_iff₀ hh).mp (by linarith)⟩

theorem same_scale_lower {K R h : ℕ → ℝ} {A : ℝ} (ha : 0 < A)
    (hs : BubbleScales bubble Kχ K R h) (hf : Coulomb K R h A) :
    ∀ᶠ n in atTop, 0 < K n → ∀ a b c d, Window (K n) (R n) a b c d →
      lower A ≤ deficit (K n) a b c d / h n ^ 2 := by
  filter_upwards [band_bounds ha hs hf, hs.2.2 2 (by norm_num) 3 (by norm_num)] with n hn hb
  intro hk a b c d w
  have hR := (hs.1 n).2.2.1
  have hh := (hs.1 n).2.2.2
  have hu : 0 < (w.U.card : ℝ) := lt_of_lt_of_le (by positivity) w.size
  have hu' : w.U.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hu)
  refine deficit_lower hk w.current hu' hh (by positivity : 0 < A/24)
    (by positivity : 0 < 2*A) (by norm_num : (0:ℝ) < 3) ?_ ?_
  · intro z hz
    obtain ⟨va,vb,vc,vd⟩ := w.distances z hz
    exact ⟨hn _ _ va, hn _ _ vb, hn _ _ vc, hn _ _ vd⟩
  · have hb' := ((div_lt_iff₀ (by positivity : 0 < R n ^ 3 * h n ^ 2)).mp hb).le
    refine w.square.trans ?_
    calc
      _ ≤ (w.U.card : ℝ) * (3 * ((w.U.card : ℝ) * h n ^ 2)) := by
        apply mul_le_mul_of_nonneg_left _ hu.le
        exact hb'.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right w.size (sq_nonneg _)) (by norm_num))
      _ = _ := by ring

end StrictIsing.Cubic
