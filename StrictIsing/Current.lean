import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Finset Filter
open scoped Topology
namespace StrictIsing
noncomputable section
namespace FourColour

/-!
## Four-colour inequality from fixed-total data

This file formalizes the numerical implications of the four-current argument in
Current.md, §§2.1–2.2, adapted from T. C. Huang, Hexagon 2612.01421v1.
The counting and switching identities are explicit hypotheses. In particular,
this file does not assert that the Ising random currents realize those data.
-/

/-- Consequence of the fixed-total quadratic count, equation (5). -/
theorem count_bound {L R₀ R₁ R₂ T : ℝ} (h₀ : T ≤ R₀) (h₁ : T ≤ R₁) (h₂ : T ≤ R₂)
    (hL : L = R₀ + R₁ + R₂ - 2 * T)
    (hQ : L ^ 2 ≤ R₀ ^ 2 + R₁ ^ 2 + R₂ ^ 2) :
    R₀ * R₁ ≤ T * (R₀ + R₁) := by
  rw [hL] at hQ
  linarith only [hQ, mul_nonneg (sub_nonneg.mpr h₀) (sub_nonneg.mpr h₂),
    mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]

/-- No division by a count is needed, including for a zero count. -/
theorem two_pair_bound {S R₀ R₁ Q₀ Q₁ T : ℝ}
    (ht : 0 ≤ T) (hr₀ : 0 ≤ R₀) (hr₁ : 0 ≤ R₁)
    (hq₀ : 0 ≤ Q₀) (hq₁ : 0 ≤ Q₁)
    (hR : R₀ * R₁ ≤ T * (R₀ + R₁))
    (h₀ : S ^ 2 ≤ R₀ * Q₀) (h₁ : S ^ 2 ≤ R₁ * Q₁) :
    S ^ 2 ≤ T * (Q₀ + Q₁) := by
  rcases (add_nonneg hr₀ hr₁).eq_or_lt with h | h
  · have hzero : R₀ = 0 := by linarith only [h, hr₀, hr₁]
    rw [hzero, zero_mul] at h₀
    exact h₀.trans (mul_nonneg ht (add_nonneg hq₀ hq₁))
  refine le_of_mul_le_mul_right ?_ h
  calc
    S ^ 2 * (R₀ + R₁) = S ^ 2 * R₀ + S ^ 2 * R₁ := mul_add ..
    _ ≤ R₁ * Q₁ * R₀ + R₀ * Q₀ * R₁ :=
      add_le_add (mul_le_mul_of_nonneg_right h₁ hr₀) (mul_le_mul_of_nonneg_right h₀ hr₁)
    _ = R₀ * R₁ * (Q₀ + Q₁) := by ring
    _ ≤ T * (R₀ + R₁) * (Q₀ + Q₁) := mul_le_mul_of_nonneg_right hR (add_nonneg hq₀ hq₁)
    _ = T * (Q₀ + Q₁) * (R₀ + R₁) := by ring

/-- Two sets of assignments, their common-visit counts, and the remaining
parity counts for one labelled total. The names correspond to equations (4)–(5). -/
structure Splits (κ : Type*) where
  left : Finset κ
  right : Finset κ
  nLeft : κ → ℕ
  nRight : κ → ℕ
  L : ℝ
  R₂ : ℝ
  T : ℝ
  nonneg : 0 ≤ T
  leLeft : T ≤ (left.card : ℝ)
  leRight : T ≤ (right.card : ℝ)
  leThird : T ≤ R₂
  parity : L = (left.card : ℝ) + (right.card : ℝ) + R₂ - 2 * T
  quadratic : L ^ 2 ≤ (left.card : ℝ) ^ 2 + (right.card : ℝ) ^ 2 + R₂ ^ 2
  visits : (∑ i ∈ left, (nLeft i : ℝ)) = ∑ i ∈ right, (nRight i : ℝ)

variable {κ τ V : Type*}

def Splits.S (d : Splits κ) : ℝ := ∑ i ∈ d.left, (d.nLeft i : ℝ)

def Splits.Q (d : Splits κ) : ℝ :=
  (∑ i ∈ d.left, (d.nLeft i : ℝ) ^ 2) + ∑ i ∈ d.right, (d.nRight i : ℝ) ^ 2

private theorem visits_sq (s : Finset κ) (n : κ → ℕ) :
    (∑ i ∈ s, (n i : ℝ)) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (n i : ℝ) ^ 2 := by
  simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun i => (n i : ℝ))

theorem Splits.fixed_total (d : Splits κ) : d.S ^ 2 ≤ d.T * d.Q := by
  unfold S Q
  apply two_pair_bound d.nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
      (count_bound d.leLeft d.leRight d.leThird d.parity d.quadratic)
      (visits_sq d.left d.nLeft)
  rw [d.visits]
  exact visits_sq d.right d.nRight

/-- Cauchy's inequality on arbitrary finite truncations of labelled totals. -/
theorem finite_weighted (s : Finset τ) (D : τ → Splits κ) (w : τ → ℝ)
    (hw : ∀ i, 0 ≤ w i) :
    (∑ i ∈ s, w i * (D i).S) ^ 2 ≤
      (∑ i ∈ s, w i * (D i).T) * ∑ i ∈ s, w i * (D i).Q := by
  have hQ (i : τ) : 0 ≤ w i * (D i).Q := by
    exact mul_nonneg (hw i) (add_nonneg (sum_nonneg fun _ _ => sq_nonneg _)
      (sum_nonneg fun _ _ => sq_nonneg _))
  have hT (i : τ) := mul_nonneg (hw i) (D i).nonneg
  have hS (i : τ) : 0 ≤ w i * (D i).S :=
    mul_nonneg (hw i) (sum_nonneg fun _ _ => Nat.cast_nonneg _)
  let t (i : τ) := w i * (D i).T
  let q (i : τ) := w i * (D i).Q
  have hbound (i : τ) : w i * (D i).S ≤ Real.sqrt (t i * q i) := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left (D i).fixed_total (sq_nonneg (w i))).trans_eq
      (by unfold t q; ring)
  refine (pow_le_pow_left₀ (sum_nonneg (fun i _ => hS i))
      (sum_le_sum (s := s) (fun i _ => hbound i)) 2).trans ?_
  exact sum_sq_le_sum_mul_sum_of_sq_eq_mul s (fun i _ => hT i) (fun i _ => hQ i)
    (fun i _ => Real.sq_sqrt (mul_nonneg (hT i) (hQ i)))

/-- Unordered infinite sums are necessary even on a finite graph, since
unboundedly many copies of one edge can occur. -/
theorem weighted (D : τ → Splits κ) (w : τ → ℝ) (hw : ∀ i, 0 ≤ w i)
    {obs J sec : ℝ}
    (hs : HasSum (fun i => w i * (D i).S) obs)
    (ht : HasSum (fun i => w i * (D i).T) J)
    (hq : HasSum (fun i => w i * (D i).Q) sec) :
    obs ^ 2 ≤ J * sec := by
  change Tendsto _ (atTop : Filter (Finset τ)) _ at hs ht hq
  exact le_of_tendsto_of_tendsto' (hs.pow 2) (ht.mul hq)
    (fun s => finite_weighted s D w hw)


/-- Minus one half of the fourth cumulant for centred spins. -/
def J (G : V → V → ℝ) (M : ℝ) (a b c d : V) : ℝ :=
  (G a b * G c d + G a c * G b d + G a d * G b c - M) / 2

/-- Two-visit majorant from equation (7). -/
def pairRow (G : V → V → ℝ) (a b z y : V) : ℝ :=
  G z y * (G a z * G b y + G a y * G b z)

/-- The first-moment observation sum. -/
def observation (U : Finset V) (G : V → V → ℝ) (a b c d : V) : ℝ :=
  ∑ z ∈ U, G a z * G b z * G c z * G d z

/-- Sum of second moments after factoring into independent pair groups. -/
def diagram (U : Finset V) (P : V → V → V → V → ℝ) (a b c d : V) : ℝ :=
  ∑ z ∈ U, ∑ y ∈ U, (P a b z y * P c d z y + P a c z y * P b d z y)

/-- Algebra of the two-visit correction. H is the four-spin moment, A is the
first erased-row moment times G(a,b), and B the second with the same weight.
The hypotheses express the two switches and the nonnegative square remainder. -/
theorem two_visit {G : V → V → ℝ} {a b z y : V} {H A B mass : ℝ}
    (hconn : mass + B = G z y * H)
    (herase : A = G a b * G z y - J G H a b z y)
    (hvar : 0 ≤ G a b * G z y ^ 2 - 2 * G z y * A + B) :
    mass ≤ pairRow G a b z y := by
  rw [herase] at hvar
  unfold J at hvar
  unfold pairRow
  linarith only [hconn, hvar]

/-- Hypotheses supplied by switching and summing over total multiplicities.
The type τ indexes totals and κ encodes four-colour assignments. On a
finite graph both types may still be infinite. P is the two-visit mass. -/
structure Data (τ κ V : Type*) (U : Finset V) (G : V → V → ℝ) (M : ℝ)
    (a b c d : V) where
  D : τ → Splits κ
  w : τ → ℝ
  P : V → V → V → V → ℝ
  hw : ∀ i, 0 ≤ w i
  allFour : HasSum (fun i => w i * (D i).L) M
  first : HasSum (fun i => w i * ((D i).left.card : ℝ)) (G a b * G c d)
  second : HasSum (fun i => w i * ((D i).right.card : ℝ)) (G a c * G b d)
  third : HasSum (fun i => w i * (D i).R₂) (G a d * G b c)
  visits : HasSum (fun i => w i * (D i).S) (observation U G a b c d)
  factor : HasSum (fun i => w i * (D i).Q) (diagram U P a b c d)
  pairBound : ∀ u v z y, z ∈ U → y ∈ U → 0 ≤ P u v z y ∧ P u v z y ≤ pairRow G u v z y

variable {U : Finset V} {G : V → V → ℝ} {M : ℝ} {a b c d : V}

/-- Total weight of connected assignments from the three products and
the all-in-one count. -/
theorem Data.connected (A : Data τ κ V U G M a b c d) :
    HasSum (fun i => A.w i * (A.D i).T) (J G M a b c d) := by
  have hc := (((A.first.add A.second).add A.third).sub A.allFour).div_const 2
  have hf :
      (fun i => (A.w i * ((A.D i).left.card : ℝ) + A.w i * ((A.D i).right.card : ℝ)
        + A.w i * (A.D i).R₂ - A.w i * (A.D i).L) / 2) =
      fun i => A.w i * (A.D i).T := by
    funext i
    rw [(A.D i).parity]
    ring
  rw [hf] at hc
  exact hc

/-- Full moment inequality before substituting uniform lower and upper
bounds on the four rows. Its right hand side is polynomial in the moments. -/
theorem Data.bound (A : Data τ κ V U G M a b c d) :
    0 ≤ J G M a b c d ∧
    observation U G a b c d ^ 2 ≤ J G M a b c d * diagram U (pairRow G) a b c d := by
  have hj := HasSum.nonneg (fun i => mul_nonneg (A.hw i) (A.D i).nonneg) A.connected
  refine ⟨hj, (weighted A.D A.w A.hw A.visits A.connected A.factor).trans
    (mul_le_mul_of_nonneg_left ?_ hj)⟩
  apply sum_le_sum
  intro z hz
  apply sum_le_sum
  intro y hy
  have pair (u v r s : V) :
      A.P u v z y * A.P r s z y ≤ pairRow G u v z y * pairRow G r s z y := by
    have h₁ := A.pairBound u v z y hz hy
    have h₂ := A.pairBound r s z y hz hy
    exact mul_le_mul h₁.2 h₂.2 h₂.1 (h₁.1.trans h₁.2)
  exact add_le_add (pair a b c d) (pair a c b d)


/-- The diagram form survives the thermodynamic limit by continuity at
each fixed finite observation set. No uniformity over observation sets is used. -/
theorem limit_diagram {ι : Type*} {l : Filter ι} [l.NeBot]
    {Gn : ι → V → V → ℝ} {Mn : ι → ℝ}
    (hG : ∀ x y, Tendsto (fun n => Gn n x y) l (𝓝 (G x y)))
    (hM : Tendsto Mn l (𝓝 M))
    (hf : ∀ᶠ n in l, 0 ≤ J (Gn n) (Mn n) a b c d ∧
        observation U (Gn n) a b c d ^ 2 ≤
          J (Gn n) (Mn n) a b c d * diagram U (pairRow (Gn n)) a b c d) :
    0 ≤ J G M a b c d ∧
    observation U G a b c d ^ 2 ≤ J G M a b c d * diagram U (pairRow G) a b c d := by
  have hj : Tendsto (fun n => J (Gn n) (Mn n) a b c d) l (𝓝 (J G M a b c d)) :=
    (((((hG a b).mul (hG c d)).add ((hG a c).mul (hG b d))).add
      ((hG a d).mul (hG b c))).sub hM).div_const 2
  have hr (u v z y : V) :
      Tendsto (fun n => pairRow (Gn n) u v z y) l (𝓝 (pairRow G u v z y)) :=
    (hG z y).mul (((hG u z).mul (hG v y)).add ((hG u y).mul (hG v z)))
  have ho : Tendsto (fun n => observation U (Gn n) a b c d) l
      (𝓝 (observation U G a b c d)) := by
    unfold observation
    apply tendsto_finset_sum
    intro z _
    exact (((hG a z).mul (hG b z)).mul (hG c z)).mul (hG d z)
  have hd : Tendsto (fun n => diagram U (pairRow (Gn n)) a b c d) l
      (𝓝 (diagram U (pairRow G) a b c d)) := by
    unfold diagram
    apply tendsto_finset_sum
    intro z _
    apply tendsto_finset_sum
    intro y _
    exact ((hr a b z y).mul (hr c d z y)).add ((hr a c z y).mul (hr b d z y))
  exact ⟨le_of_tendsto_of_tendsto tendsto_const_nhds hj (hf.mono fun _ h => h.1),
    le_of_tendsto_of_tendsto (ho.pow 2) (hj.mul hd) (hf.mono fun _ h => h.2)⟩

/-- All four rows lie between m and h at every observation site. -/
def Rows (U : Finset V) (G : V → V → ℝ) (a b c d : V) (m h : ℝ) : Prop :=
  ∀ z ∈ U, (m ≤ G a z ∧ G a z ≤ h) ∧ (m ≤ G b z ∧ G b z ≤ h) ∧
    (m ≤ G c z ∧ G c z ≤ h) ∧ (m ≤ G d z ∧ G d z ≤ h)

variable {m h : ℝ}

theorem Rows.lower (hm : 0 ≤ m) (hr : Rows U G a b c d m h) :
    (U.card : ℝ) ^ 2 * m ^ 8 ≤ observation U G a b c d ^ 2 := by
  have hmin : (U.card : ℝ) * m ^ 4 ≤ observation U G a b c d := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply sum_le_sum
    intro z hz
    obtain ⟨ha,hb,hc,hd⟩ := hr z hz
    calc
      m ^ 4 = m * m * m * m := by ring
      _ ≤ G a z * G b z * G c z * G d z := by
        have hab := mul_le_mul ha.1 hb.1 hm (hm.trans ha.1)
        have habc := mul_le_mul hab hc.1 hm ((mul_nonneg hm hm).trans hab)
        exact mul_le_mul habc hd.1 hm ((mul_nonneg (mul_nonneg hm hm) hm).trans habc)
  calc
    _ = ((U.card : ℝ) * m ^ 4) ^ 2 := by ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hmin 2


theorem Rows.upper (hm : 0 ≤ m) (hr : Rows U G a b c d m h)
    (hG : ∀ z ∈ U, ∀ y ∈ U, 0 ≤ G z y) :
    diagram U (pairRow G) a b c d ≤
      8 * h ^ 4 * (∑ z ∈ U, ∑ y ∈ U, G z y ^ 2) := by
  unfold diagram
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro z hz
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro y hy
  obtain ⟨az,bz,cz,dz⟩ := hr z hz
  obtain ⟨ay',by',cy',dy'⟩ := hr y hy
  have hh : 0 ≤ h := hm.trans (az.1.trans az.2)
  have hpair (u v : V)
      (uz : m ≤ G u z ∧ G u z ≤ h) (uy : m ≤ G u y ∧ G u y ≤ h)
      (vz : m ≤ G v z ∧ G v z ≤ h) (vy : m ≤ G v y ∧ G v y ≤ h) :
      0 ≤ pairRow G u v z y ∧ pairRow G u v z y ≤ G z y * (h * h + h * h) := by
    have hu := hm.trans uz.1
    have hv := hm.trans vz.1
    have hu' := hm.trans uy.1
    have hv' := hm.trans vy.1
    exact ⟨mul_nonneg (hG z hz y hy) (add_nonneg (mul_nonneg hu hv') (mul_nonneg hu' hv)),
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul uz.2 vy.2 hv' hh)
        (mul_le_mul uy.2 vz.2 hv hh)) (hG z hz y hy)⟩
  have hab := hpair a b az ay' bz by'
  have hcd := hpair c d cz cy' dz dy'
  have hac := hpair a c az ay' cz cy'
  have hbd := hpair b d bz by' dz dy'
  exact (add_le_add (mul_le_mul hab.2 hcd.2 hcd.1 (hab.1.trans hab.2))
    (mul_le_mul hac.2 hbd.2 hbd.1 (hac.1.trans hac.2))).trans_eq (by ring)

/-- Equation (3) from the polynomial diagram comparison. -/
theorem bound_of_diagram (hm : 0 ≤ m) (hr : Rows U G a b c d m h)
    (hG : ∀ z ∈ U, ∀ y ∈ U, 0 ≤ G z y) (hj : 0 ≤ J G M a b c d)
    (hd : observation U G a b c d ^ 2 ≤ J G M a b c d * diagram U (pairRow G) a b c d) :
    (U.card : ℝ) ^ 2 * m ^ 8 ≤
      8 * J G M a b c d * h ^ 4 * (∑ z ∈ U, ∑ y ∈ U, G z y ^ 2) := by
  refine (hr.lower hm).trans (hd.trans ?_)
  exact (mul_le_mul_of_nonneg_left (hr.upper hm hG) hj).trans_eq (by ring)

/-- Equation (3) on finite graphs from fixed-total data. -/
theorem Data.one_bubble (A : Data τ κ V U G M a b c d)
    (hm : 0 ≤ m) (hr : Rows U G a b c d m h)
    (hG : ∀ z ∈ U, ∀ y ∈ U, 0 ≤ G z y) :
    (U.card : ℝ) ^ 2 * m ^ 8 ≤
      8 * J G M a b c d * h ^ 4 * (∑ z ∈ U, ∑ y ∈ U, G z y ^ 2) :=
  bound_of_diagram hm hr hG A.bound.1 A.bound.2

/-- Equation (3) in the limit, given eventual finite-volume counting data
and pointwise convergence of the two-spin and four-spin expectations.
Only the limiting two-point function has to obey the row bounds. -/
theorem limit_bound {ι : Type*} {l : Filter ι} [l.NeBot]
    {Gn : ι → V → V → ℝ} {Mn : ι → ℝ}
    (hG : ∀ x y, Tendsto (fun n => Gn n x y) l (𝓝 (G x y)))
    (hM : Tendsto Mn l (𝓝 M))
    (hf : ∀ᶠ n in l, Nonempty (Data τ κ V U (Gn n) (Mn n) a b c d))
    (hm : 0 ≤ m) (hr : Rows U G a b c d m h)
    (hpos : ∀ z ∈ U, ∀ y ∈ U, 0 ≤ G z y) :
    (U.card : ℝ) ^ 2 * m ^ 8 ≤
      8 * J G M a b c d * h ^ 4 * (∑ z ∈ U, ∑ y ∈ U, G z y ^ 2) := by
  have hlim := limit_diagram (U := U) (a := a) (b := b) (c := c) (d := d)
    hG hM (hf.mono fun _ hD => hD.some.bound)
  exact bound_of_diagram hm hr hpos hlim.1 hlim.2


/-- The connected weight cannot exceed any pairing weight. -/
theorem Data.pairings (A : Data τ κ V U G M a b c d) :
    J G M a b c d ≤ G a b * G c d ∧ J G M a b c d ≤ G a c * G b d ∧
    J G M a b c d ≤ G a d * G b c := by
  refine ⟨?_, ?_, ?_⟩
  · exact hasSum_le (fun i => mul_le_mul_of_nonneg_left (A.D i).leLeft (A.hw i))
      A.connected A.first
  · exact hasSum_le (fun i => mul_le_mul_of_nonneg_left (A.D i).leRight (A.hw i))
      A.connected A.second
  · exact hasSum_le (fun i => mul_le_mul_of_nonneg_left (A.D i).leThird (A.hw i))
      A.connected A.third

/-- Pair-product upper bounds in the same limit as 'limit_bound'. -/
theorem limit_upper {ι : Type*} {l : Filter ι} [l.NeBot]
    {Gn : ι → V → V → ℝ} {Mn : ι → ℝ}
    (hG : ∀ x y, Tendsto (fun n => Gn n x y) l (𝓝 (G x y)))
    (hM : Tendsto Mn l (𝓝 M))
    (hf : ∀ᶠ n in l, Nonempty (Data τ κ V U (Gn n) (Mn n) a b c d)) :
    J G M a b c d ≤ G a b * G c d ∧ J G M a b c d ≤ G a c * G b d ∧
    J G M a b c d ≤ G a d * G b c := by
  have hj : Tendsto (fun n => J (Gn n) (Mn n) a b c d) l (𝓝 (J G M a b c d)) :=
    (((((hG a b).mul (hG c d)).add ((hG a c).mul (hG b d))).add
      ((hG a d).mul (hG b c))).sub hM).div_const 2
  exact ⟨le_of_tendsto_of_tendsto hj ((hG a b).mul (hG c d))
      (hf.mono fun _ h => h.some.pairings.1),
    le_of_tendsto_of_tendsto hj ((hG a c).mul (hG b d))
      (hf.mono fun _ h => h.some.pairings.2.1),
    le_of_tendsto_of_tendsto hj ((hG a d).mul (hG b c))
      (hf.mono fun _ h => h.some.pairings.2.2)⟩

/-- On a scale with normalization s, the scaled row bounds and the bubble
bound give an explicit lower bound on the fourth-cumulant deficit divided by
s². This is the numerical step in Spin.md §4.1. -/
theorem scaled_lower {s r C B : ℝ} (hs : 0 < s) (hr : 0 < r)
    (hC : 0 < C) (hB : 0 < B) (hU : U.Nonempty) (hj : 0 ≤ J G M a b c d)
    (hbub : (∑ z ∈ U, ∑ y ∈ U, G z y ^ 2) ≤ (U.card : ℝ) ^ 2 * B * s ^ 2)
    (hineq : (U.card : ℝ) ^ 2 * (r*s) ^ 8 ≤
      8 * J G M a b c d * (C*s) ^ 4 * (∑ z ∈ U, ∑ y ∈ U, G z y ^ 2)) :
    0 < r ^ 8 / (8 * C ^ 4 * B) ∧ r ^ 8 / (8 * C ^ 4 * B) ≤ J G M a b c d / s ^ 2 := by
  have hn : 0 < (U.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hU)
  refine ⟨by positivity, (div_le_div_iff₀ (by positivity) (by positivity)).mpr ?_⟩
  apply le_of_mul_le_mul_left _ (show 0 < (U.card : ℝ) ^ 2 * s ^ 6 by positivity)
  calc
    _ = (U.card : ℝ) ^ 2 * (r*s) ^ 8 := by ring
    _ ≤ _ := hineq
    _ ≤ 8 * J G M a b c d * (C*s) ^ 4 * ((U.card : ℝ) ^ 2 * B * s ^ 2) :=
      mul_le_mul_of_nonneg_left hbub (by positivity)
    _ = _ := by ring


/-- Spin.md §4.1 along two successive filters. The inner limit is
finite-volume exhaustion at each scale. The outer limit is over scales and
may vary the coupling, the vertices, the observation set and the normalization.
The row and square-sum bounds are imposed only after volume exhaustion.
The result excludes convergence of the normalized deficit to zero. -/
theorem normalized_not_zero {ι σ : Type*} {l : Filter ι} [l.NeBot]
    {L : Filter σ} [L.NeBot] {s : σ → ℝ} {r C B : ℝ} {Uj : σ → Finset V}
    {a₁ a₂ a₃ a₄ : σ → V} {Gj : σ → V → V → ℝ} {Mj : σ → ℝ}
    {Gn : σ → ι → V → V → ℝ} {Mn : σ → ι → ℝ}
    (hr : 0 < r) (hC : 0 < C) (hB : 0 < B)
    (hG : ∀ j x y, Tendsto (fun n => Gn j n x y) l (𝓝 (Gj j x y)))
    (hM : ∀ j, Tendsto (Mn j) l (𝓝 (Mj j)))
    (hf : ∀ᶠ j in L, ∀ᶠ n in l, Nonempty (Data τ κ V (Uj j) (Gn j n) (Mn j n)
      (a₁ j) (a₂ j) (a₃ j) (a₄ j)))
    (hest : ∀ᶠ j in L, 0 < s j ∧ (Uj j).Nonempty ∧
      Rows (Uj j) (Gj j) (a₁ j) (a₂ j) (a₃ j) (a₄ j) (r * s j) (C * s j) ∧
      (∀ z ∈ Uj j, ∀ y ∈ Uj j, 0 ≤ Gj j z y) ∧
      (∑ z ∈ Uj j, ∑ y ∈ Uj j, Gj j z y ^ 2) ≤ ((Uj j).card : ℝ) ^ 2 * B * s j ^ 2) :
    ¬ Tendsto (fun j => J (Gj j) (Mj j) (a₁ j) (a₂ j) (a₃ j) (a₄ j) / s j ^ 2)
      L (𝓝 0) := by
  intro hvan
  have hc : 0 < r ^ 8 / (8 * C ^ 4 * B) := by positivity
  apply hc.not_ge
  refine le_of_tendsto_of_tendsto tendsto_const_nhds hvan ?_
  refine (hf.and hest).mono ?_
  rintro j ⟨hd,hs,hU,hrows,hpos,hbub⟩
  have hlim := limit_diagram (U := Uj j) (a := a₁ j) (b := a₂ j)
    (c := a₃ j) (d := a₄ j) (hG j) (hM j) (hd.mono fun _ h => h.some.bound)
  have he := bound_of_diagram (mul_nonneg hr.le hs.le) hrows hpos hlim.1 hlim.2
  exact (scaled_lower hs hr hC hB hU hlim.1 hbub he).2


end FourColour
end
end StrictIsing
