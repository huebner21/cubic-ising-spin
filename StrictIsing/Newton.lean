import StrictIsing.PhysicalTest

/-! The remaining test construction is a problem about Newton potentials on grids.
All data in NewtonTest are independent of the spin state. -/
noncomputable section
namespace StrictIsing.Cubic
open Filter Finset
open scoped Topology Classical

def farRadius (r : ℝ) (x : Site) :=
  max (separation x (-third r) r) (separation x (third r) r)

structure NewtonTest (R : ℕ → ℝ) (ε : ℝ) where
  p : Fin 4 → ℕ → Probe
  sampled : ∀ i, Sampled R (p i) (fun n => -third (R n)) (fun _ => 0) (fun n => third (R n))
  planes : ∀ i, ∀ᶠ n in atTop, ∃ r : Site → ℤ,
    (p i n).Plane (-third (R n)) 0 (third (R n)) r
  U : ℕ → Finset Site
  pos : ℕ → Site → ℝ
  neg : ℕ → Site → ℝ
  included : ∀ᶠ n in atTop, core (R n) ⊆ U n
  signs : ∀ᶠ n in atTop, ∀ x ∈ U n, 0 ≤ pos n x ∧ 0 ≤ neg n x
  mass : ∀ᶠ n in atTop, 1 ≤ ∑ x ∈ core (R n), pos n x
  support : ∃ L : ℝ, 3 ≤ L ∧ ∀ᶠ n in atTop, ∀ x ∈ U n, 0 < neg n x →
    x ≠ -third (R n) ∧ x ≠ 0 ∧ x ≠ third (R n) ∧
    1/2 ≤ farRadius (R n) x ∧ farRadius (R n) x ≤ L
  cost : ∀ᶠ n in atTop, (∑ x ∈ U n, neg n x / farRadius (R n) x) ≤ ε
  identity : ∀ᶠ n in atTop, ∀ f : Site → ℝ, (∑ i, (p i n).sum f) =
    (∑ x ∈ U n, pos n x * f x) - ∑ x ∈ U n, neg n x * f x

def NewtonInput : Prop := ∀ R : ℕ → ℝ, (∀ n, 0 < R n) → Tendsto R atTop atTop →
  ∀ ε : ℝ, 0 < ε → Nonempty (NewtonTest R ε)

variable {K R h : ℕ → ℝ} {A : ℝ}

theorem moving_upper (cur : CurrentInput) (ha : 0 < A) (hs : BubbleScales bubble Kχ K R h)
    (hc : Coulomb K R h A) (hk : ∀ᶠ n in atTop, 0 < K n) {L : ℝ} (hl : 3 ≤ L) :
    ∀ᶠ n in atTop, ∀ x : Site, x ≠ -third (R n) → x ≠ 0 → x ≠ third (R n) →
      1/2 ≤ farRadius (R n) x → farRadius (R n) x ≤ L →
      moving K R h n x ≤ 8*A^2 / farRadius (R n) x := by
  filter_upwards [hk, hs.2.1.eventually (eventually_ge_atTop 1), outer_bound ha hc hl,
    anchor_bound ha hs hc] with n hn hr ho hb
  intro x xb xc xd hx hx'
  obtain ⟨bc,bd,cd⟩ := third_ne hr
  have hu := deficit_upper hn (cur _ hn ∅ _ _ _ _ xb xc xd bc bd cd (by simp))
  have step (u v w : Site)
      (hd : farRadius (R n) x = separation x u (R n))
      (he : deficit (K n) x (-third (R n)) 0 (third (R n)) ≤
        pair (K n) x u * pair (K n) v w)
      (hv : pair (K n) v w / h n ≤ 4*A) :
      moving K R h n x ≤ 8*A^2 / farRadius (R n) x := by
    have hh := (hs.1 n).2.2.2
    have hp : 0 < farRadius (R n) x := by linarith
    have hxu : pair (K n) x u / h n ≤ 2*A / farRadius (R n) x := by
      rw [hd] at hx hx' ⊢
      exact ho x u hx hx'
    unfold moving
    refine (div_le_div_of_nonneg_right he (sq_nonneg _)).trans ?_
    rw [sq, ← div_mul_div_comm]
    refine (mul_le_mul hxu hv (div_nonneg (pair_bounds hn.le v w).1 hh.le)
      (by positivity)).trans_eq ?_
    ring
  rcases le_total (separation x (third (R n)) (R n)) (separation x (-third (R n)) (R n))
    with h1|h1
  · exact step _ _ _ (max_eq_left h1) hu.1 hb.1
  · exact step _ _ _ (max_eq_right h1) hu.2.2 hb.2.2

theorem reflection_of_newton (cur : CurrentInput) (windows : WindowInput)
    (newton : NewtonInput) : ReflectionInput := by
  intro K R h A ha hs hc c hc'
  have hk := (windows K R h A ha hs hc).mono (fun _ hw => hw.1)
  have h8 : 0 < 8*A^2 := by positivity
  obtain ⟨T⟩ := newton R (fun n => (hs.1 n).2.2.1) hs.2.1 ((c/4)/(8*A^2)) (by positivity)
  refine ⟨⟨T.U, T.pos, T.neg, fun _ => 0, fun i n => (T.p i n).sum (moving K R h n),
    1, c/4, by linarith,
    fun i => ((T.sampled i).patch ha hs hc hk (T.planes i)).some, T.included,
    T.signs.mono (fun _ hn x hx => (hn x hx).1), T.mass, ?_,
    Eventually.of_forall (fun _ => by linarith), ?_⟩⟩
  · obtain ⟨L,hL,hU⟩ := T.support
    filter_upwards [T.signs,hU,T.cost,moving_upper cur ha hs hc hk hL] with n hn hu he hm
    calc
      _ ≤ ∑ x ∈ T.U n, (8*A^2) * (T.neg n x / farRadius (R n) x) := by
        apply sum_le_sum
        intro x hx
        rcases (hn x hx).2.eq_or_lt with hz|hz
        · simp [← hz]
        obtain ⟨xb,xc,xd,hl,hL'⟩ := hu x hx hz
        exact (mul_le_mul_of_nonneg_left (hm x xb xc xd hl hL') hz.le).trans_eq (by ring)
      _ = (8*A^2) * ∑ x ∈ T.U n, T.neg n x / farRadius (R n) x := (mul_sum ..).symm
      _ ≤ c/4 := (mul_le_mul_of_nonneg_left he h8.le).trans_eq (by field_simp)
  · filter_upwards [T.identity] with n hn
    simpa only [add_zero] using hn (moving K R h n)

end StrictIsing.Cubic
