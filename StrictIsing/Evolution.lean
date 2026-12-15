import StrictIsing.QuadDef

/-!
## Evolution by finite quadrature rules

On the open annulus use the prescribed rule. Outside it keep the atom
fixed. Each generation is a finite set of points, merging coincident
children by summing weights. No bound on the branching degree is needed.
-/
noncomputable section
namespace StrictIsing.Cubic.Quad
open Finset
open scoped Classical

def start : Pt := fun i => if i = 0 then 3/16 else 0
def active (δ T : ℝ) (x : Pt) : Prop := δ < rho x ∧ rho x < T

structure Walk (δ T : ℝ) (targets : Pt → Finset Pt) where
  hd : 0 < δ
  hδ : δ < 3/16
  hT : 3/16 < T
  law : Pt → Law
  spec : ∀ x, active δ T x → ∃ q : Step x (targets x), law x = q.toLaw

namespace Walk
variable {δ T : ℝ} {targets : Pt → Finset Pt} (Q : Walk δ T targets)

def stay (x : Pt) : Law :=
  ⟨{x}, fun _ => 1, fun _ _ => zero_le_one, by simp⟩

def transition (x : Pt) : Law := if active δ T x then Q.law x else stay x

def s : ℕ → Finset Pt
  | 0 => {start}
  | n+1 => (s n).biUnion fun x => (Q.transition x).s

def w : ℕ → Pt → ℝ
  | 0, _ => 1
  | n+1, y => ∑ x ∈ Q.s n, w n x * if y ∈ (Q.transition x).s then (Q.transition x).w y else 0

theorem child {n : ℕ} {x y : Pt} (hx : x ∈ Q.s n) (hy : y ∈ (Q.transition x).s) :
    y ∈ Q.s (n+1) := by
  rw [s]
  exact mem_biUnion.mpr ⟨x,hx,hy⟩

theorem propagate (n : ℕ) (f : Pt → ℝ) :
    (∑ y ∈ Q.s (n+1), Q.w (n+1) y * f y) =
      ∑ x ∈ Q.s n, Q.w n x * (Q.transition x).avg f := by
  simp only [w, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  have h : (Q.s (n+1)).filter (· ∈ (Q.transition x).s) = (Q.transition x).s := by
    ext y
    simp only [mem_filter]
    exact ⟨And.right, fun hy => ⟨Q.child hx hy,hy⟩⟩
  conv_rhs => rw [Law.avg, ← h, sum_filter, mul_sum]
  apply sum_congr rfl
  intro y _
  split <;> simp [mul_assoc]

theorem nonneg (n : ℕ) (x : Pt) : 0 ≤ Q.w n x := by
  induction n generalizing x with
  | zero => simp [w]
  | succ n ih =>
    rw [w]
    refine sum_nonneg fun y _ => mul_nonneg (ih y) ?_
    split
    · exact (Q.transition y).pos _ ‹_›
    · exact le_rfl

theorem prob (n : ℕ) : ∑ x ∈ Q.s n, Q.w n x = 1 := by
  induction n with
  | zero => simp [s,w]
  | succ n ih =>
    have h := Q.propagate n (fun _ => 1)
    simpa only [Law.avg, mul_one, Law.mass, ih] using h

/-- Each active parent contributes its mass times the difference between
the test at the parent and its average under the local rule. -/
theorem telescope (N : ℕ) (f : Pt → ℝ) :
    (∑ n ∈ range N, ∑ x ∈ (Q.s n).filter (active δ T),
      Q.w n x * (f x - (Q.law x).avg f)) =
      f start - ∑ x ∈ Q.s N, Q.w N x * f x := by
  induction N with
  | zero => simp [s,w]
  | succ n ih =>
    rw [sum_range_succ, ih, Q.propagate, sum_filter]
    have h : (∑ x ∈ Q.s n, if active δ T x then Q.w n x * (f x - (Q.law x).avg f) else 0) =
        (∑ x ∈ Q.s n, Q.w n x * f x) -
          ∑ x ∈ Q.s n, Q.w n x * (Q.transition x).avg f := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun x _ => ?_
      by_cases hx : active δ T x
      · simp [hx, transition, mul_sub]
      · simp [hx, transition, stay, Law.avg]
    rw [h]
    ring

private theorem start_radius : rho start = 3/16 := by
  have h : (0 : ℝ) ≤ 3/16 := by norm_num
  simpa [rho, start] using Real.sqrt_sq h

/-- Two elementary completed-square inequalities suffice for the change
in transverse radius. -/
private theorem radial {x y : Pt} (hs : sqD y x = (rho x / 4)^2) :
    3 * rho x / 4 ≤ rho y ∧ rho y ≤ 5 * rho x / 4 := by
  have sq (z : Pt) : rho z ^ 2 = z 0 ^ 2 + z 1 ^ 2 :=
    Real.sq_sqrt (by positivity)
  have nx : 0 ≤ rho x := Real.sqrt_nonneg _
  have ny : 0 ≤ rho y := Real.sqrt_nonneg _
  simp only [sqD, Fin.sum_univ_three] at hs
  have hl : (3 * rho x / 4)^2 ≤ rho y ^ 2 := by
    linarith only [sq x, sq y, hs, sq_nonneg (2*y 0 - 3*x 0/2),
      sq_nonneg (2*y 1 - 3*x 1/2), sq_nonneg (y 2 - x 2)]
  have hu : rho y ^ 2 ≤ (5 * rho x / 4)^2 := by
    linarith only [sq x, sq y, hs, sq_nonneg (2*y 0 - 5*x 0/2),
      sq_nonneg (2*y 1 - 5*x 1/2), sq_nonneg (y 2 - x 2)]
  exact ⟨le_of_sq_le_sq hl ny, le_of_sq_le_sq hu (by positivity)⟩

theorem reach (n : ℕ) (x : Pt) (hx : x ∈ Q.s n) :
    3*δ/4 ≤ rho x ∧ rho x ≤ 5*T/4 ∧ ∀ j, |x j| ≤ 3/16 + (n:ℝ)*T/4 := by
  have hT := Q.hT
  induction n generalizing x with
  | zero =>
    simp only [s, mem_singleton] at hx
    subst x
    rw [start_radius]
    refine ⟨by linarith [Q.hδ, Q.hd], by linarith, fun j => ?_⟩
    unfold start
    split <;> norm_num
  | succ n ih =>
    rw [s] at hx
    obtain ⟨z,hz,hm⟩ := mem_biUnion.mp hx
    obtain ⟨hl,hu,hc⟩ := ih z hz
    by_cases h : active δ T z
    · obtain ⟨q,hq⟩ := Q.spec z h
      rw [transition, if_pos h, hq] at hm
      have hs := q.onSphere x hm
      obtain ⟨ha,hb⟩ := radial hs
      refine ⟨by linarith [h.1], by linarith [h.2], fun j => ?_⟩
      have hd : (x j - z j)^2 ≤ (rho z / 4)^2 :=
        (single_le_sum (f := fun i => (x i - z i)^2) (fun _ _ => sq_nonneg _)
          (mem_univ j)).trans hs.le
      have hh : |x j - z j| ≤ rho z / 4 :=
        le_of_sq_le_sq ((sq_abs _).le.trans hd)
          (div_nonneg (Q.hd.trans h.1).le (by norm_num))
      rw [Nat.cast_succ]
      linarith [hc j, h.2, abs_sub_abs_le_abs_sub (x j) (z j)]
    · simp only [transition, if_neg h, stay, mem_singleton] at hm
      subst x
      exact ⟨hl,hu,fun j => by rw [Nat.cast_succ]; linarith [hc j]⟩

private def marker (δ T : ℝ) (x : Pt) : ℝ := if active δ T x then 1 else 0

private theorem mark_eq (n : ℕ) :
    activeMass δ T (Q.s n) (Q.w n) rho =
      ∑ x ∈ Q.s n, Q.w n x * marker δ T x := by
  refine sum_congr rfl fun x _ => ?_
  by_cases h : δ < rho x ∧ rho x < T <;> simp [h, marker, active]

theorem stopping (n : ℕ) :
    activeMass δ T (Q.s (n+1)) (Q.w (n+1)) rho ≤ activeMass δ T (Q.s n) (Q.w n) rho := by
  rw [Q.mark_eq, Q.mark_eq, Q.propagate]
  refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (Q.nonneg n x)
  by_cases h : active δ T x
  · rw [transition, if_pos h, show marker δ T x = 1 from if_pos h]
    refine le_trans ?_ (Q.law x).mass.le
    refine sum_le_sum fun y hy => mul_le_of_le_one_right ((Q.law x).pos y hy) ?_
    unfold marker
    split <;> norm_num
  · simp [transition, h, stay, Law.avg]

theorem harmonic (n : ℕ) :
    (∑ x ∈ Q.s (n+1), Q.w (n+1) x * Real.log (rho x)) =
      ∑ x ∈ Q.s n, Q.w n x * Real.log (rho x) := by
  rw [Q.propagate n (fun x => Real.log (rho x))]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : active δ T x
  · obtain ⟨q,hq⟩ := Q.spec x h
    rw [transition, if_pos h, hq, q.logAvg]
  · simp [transition, h, stay, Law.avg]

theorem growth (n : ℕ) :
    (∑ x ∈ Q.s n, Q.w n x * rho x ^ 2) +
      δ^2/24 * activeMass δ T (Q.s n) (Q.w n) rho ≤
    ∑ x ∈ Q.s (n+1), Q.w (n+1) x * rho x ^ 2 := by
  rw [Q.propagate n (fun x => rho x ^ 2), Q.mark_eq, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  by_cases h : active δ T x
  · obtain ⟨q,hq⟩ := Q.spec x h
    rw [transition, if_pos h, hq, q.sqAvg, show marker δ T x = 1 from if_pos h]
    have hs : δ ^ 2 / 24 ≤ rho x ^ 2 / 24 :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ Q.hd.le h.1.le _) (by norm_num)
    linarith only [mul_le_mul_of_nonneg_left hs (Q.nonneg n x)]
  · simp [transition, h, stay, Law.avg, marker]

/-- The levels and weights are independent of the chosen terminal time. -/
def tree (N : ℕ) : StoppedTree Pt δ T (3/16) N where
  s := Q.s
  w := Q.w
  ρ := rho
  nonneg n _ x _ := Q.nonneg n x
  prob n _ := Q.prob n
  radii x hx := by
    obtain ⟨h,h',_⟩ := Q.reach N x hx
    exact ⟨by linarith [Q.hd],h'⟩
  start := by simp [s,w,start_radius]
  harmonic n _ := Q.harmonic n
  stopping n _ := Q.stopping n
  growth n _ := Q.growth n

end Walk
end StrictIsing.Cubic.Quad
