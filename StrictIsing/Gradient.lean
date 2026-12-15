import StrictIsing.Spatial
import StrictIsing.Reflect

/-!
## First differences from site reflection positivity

The longitudinal argument uses two equal-weight transverse marks on each
of two layers. The reflected square of their difference gives convexity
on the even subsequence. The four correlations separately decrease along
the positive axis, so its secant bound controls each one-step difference.
No symmetry of a transverse displacement under sign change is required.
-/

noncomputable section
namespace StrictIsing.Cubic
open Filter IsingModel IsingModel.Ambient
open scoped symmDiff Classical Topology

/-- Monotonicity away from the origin along a coordinate axis. -/
def AxisOrder : Prop :=
  ∀ k : ℝ, 0 < k → ∀ (i : Fin 3) (z : Site), 0 ≤ z i →
    pair k 0 (z + Pi.single i (1 : ℤ)) ≤ pair k 0 z

/-- Both transverse neighbours dominate the next longitudinal point
when the longitudinal coordinate is sufficiently large. -/
def DiagOrder : Prop :=
  ∀ k : ℝ, 0 < k → ∀ (i j : Fin 3) (z : Site), i ≠ j → |z j| + 2 ≤ z i →
    pair k 0 (z + Pi.single i (1 : ℤ)) ≤ pair k 0 (z + Pi.single j (1 : ℤ)) ∧
    pair k 0 (z + Pi.single i (1 : ℤ)) ≤ pair k 0 (z - Pi.single j (1 : ℤ))

namespace Gradient

variable (st : ∀ k : ℝ, 0 ≤ k → ∀ z y, pair k z y = pair k 0 (y-z))

private def mirror (i : Fin 3) (x : Site) : Site :=
  fun j => if j = i then -x j else x j

private def layer (i : Fin 3) (u : Site) (t : ℤ) : Site :=
  fun j => if j = i then t else u j

private theorem at_axis (i : Fin 3) (u : Site) (t : ℤ) :
    layer i u t i = t := by simp [layer]

private theorem advance (i : Fin 3) (u : Site) (t : ℤ) :
    layer i u t + Pi.single i (1 : ℤ) = layer i u (t + 1) := by
  ext j
  by_cases hj : j = i
  · subst j; simp [layer]
  · simp [layer,hj]

private theorem reflected_displacement (i : Fin 3) (u v : Site) (s t : ℤ) :
    layer i u s - mirror i (layer i v t) = layer i (u-v) (s+t) := by
  ext j
  by_cases hj : j = i
  · subst j; simp [mirror,layer]
  · simp [mirror,layer,hj]

private def block (k : ℝ) (i : Fin 3) (a b c d : Site) : ℝ :=
  (pair k a (mirror i c) + pair k a (mirror i d)) +
  (pair k b (mirror i c) + pair k b (mirror i d))

/-- The weights are aggregated before applying the reflected square.
This also covers coinciding transverse marks. -/
private theorem four_spin {k : ℝ} (hk : 0 < k) (i : Fin 3)
    {a b c d : Site} (ha : 0 ≤ a i) (hb : 0 ≤ b i) (hc : 0 ≤ c i) (hd : 0 ≤ d i) :
    0 ≤ block k i a b a b - block k i a b c d -
      block k i c d a b + block k i c d c d := by
  let U : Finset Site := {a,b,c,d}
  let δ (v x : Site) : ℝ := if v = x then 1 else 0
  let w (x : Site) := δ a x + δ b x - δ c x - δ d x
  let p : Probe := ⟨U,w,mirror i⟩
  have hm : ∀ x j, p.mirror x j = if j = i then 2 * 0 - x j else x j := by
    intro x j
    simp [p,mirror]
  have hs : ∀ x ∈ p.U, 0 ≤ x i := by
    intro x hx
    simp only [p,U,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have h := (p.schwarz_axis hk 0 0 0 i 0 hm
    (Or.inl ⟨hs,le_rfl,le_rfl,le_rfl⟩)).1
  have coeff (v : Site) (hv : v ∈ U) (f : Site → ℝ) :
      ∑ x ∈ U, δ v x * f x = f v := by
    simp [δ, ite_mul, hv]
  have total (f : Site → ℝ) :
      ∑ x ∈ U, w x * f x = f a + f b - f c - f d := by
    simp only [w,sub_mul,add_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib]
    rw [coeff a (by simp [U]),coeff b (by simp [U]),
        coeff c (by simp [U]),coeff d (by simp [U])]
  let row (x : Site) := ∑ y ∈ U, w y * pair k x (mirror i y)
  have he : p.single k = ∑ x ∈ U, w x * row x := by
    simp only [p, Probe.single, row, Finset.mul_sum, mul_assoc]
  have hrow (x : Site) : row x = pair k x (mirror i a) + pair k x (mirror i b)
      - pair k x (mirror i c) - pair k x (mirror i d) :=
    total (fun y => pair k x (mirror i y))
  rw [he, total] at h
  simp only [hrow] at h
  unfold block
  linarith

private def line (k : ℝ) (i : Fin 3) (u : Site) (t : ℤ) : ℝ :=
  pair k 0 (layer i u t)

private def profile (k : ℝ) (i : Fin 3) (u : Site) (n : ℕ) : ℝ :=
  2 * line k i 0 (2 * n) + line k i u (2 * n) + line k i (-u) (2 * n)

include st in
private theorem block_eq {k : ℝ} (hk : 0 < k) (i : Fin 3) (u : Site)
    {s t : ℤ} {n : ℕ} (hn : s + t = 2 * n) :
    block k i (layer i 0 s) (layer i u s) (layer i 0 t) (layer i u t) =
      profile k i u n := by
  have e (x y : Site) :
      pair k (layer i x s) (mirror i (layer i y t)) = line k i (x-y) (2*n) := by
    have sym (x y : Site) : pair k x y = pair k y x := by
      unfold pair
      rw [symmDiff_comm]
    rw [sym,st k hk.le,reflected_displacement,hn]
    rfl
  unfold block profile
  simp only [e,sub_self, zero_sub, sub_zero]
  ring

include st in
private theorem profile_convex {k : ℝ} (hk : 0 < k) (i : Fin 3) (u : Site) (n : ℕ) :
    2 * profile k i u (n+1) ≤ profile k i u n + profile k i u (n+2) := by
  have hp := four_spin hk i
    (a := layer i 0 n) (b := layer i u n)
    (c := layer i 0 (n+2)) (d := layer i u (n+2))
    (by rw [at_axis]; omega) (by rw [at_axis]; omega)
    (by rw [at_axis]; omega) (by rw [at_axis]; omega)
  rw [block_eq st hk i u (s := n) (t := n) (n := n) (by omega),
    block_eq st hk i u (s := n) (t := n+2) (n := n+1) (by omega),
    block_eq st hk i u (s := n+2) (t := n) (n := n+1) (by omega),
    block_eq st hk i u (s := n+2) (t := n+2) (n := n+2) (by omega)] at hp
  linarith

/-- Secants bound a single difference of a discretely convex sequence.
Only a finite interval is used. -/
theorem secant {q : ℕ → ℝ} (hc : ∀ n, 2 * q (n+1) ≤ q n + q (n+2))
    {m n : ℕ} (hm : m ≤ n) :
    (m : ℝ) * (q n - q (n+1)) ≤ q (n-m) - q n := by
  have ha : Antitone (fun t => q t - q (t+1)) := by
    apply antitone_nat_of_succ_le
    intro t
    change q (t+1) - q (t+2) ≤ q t - q (t+1)
    linarith [hc t]
  induction m with
  | zero => simp
  | succ m ih =>
    have hp : n - (m+1) + 1 = n - m := by omega
    have he := ha (Nat.sub_le n (m+1))
    change q n - q (n+1) ≤ q (n-(m+1)) - q (n-(m+1)+1) at he
    rw [hp] at he
    rw [Nat.cast_succ]
    linarith [ih (by omega)]

private theorem line_step (axis : AxisOrder) {k : ℝ} (hk : 0 < k)
    (i : Fin 3) (u : Site) {t : ℤ} (ht : 0 ≤ t) :
    line k i u (t+1) ≤ line k i u t := by
  have h := axis k hk i (layer i u t) (by rwa [at_axis])
  rw [advance] at h
  exact h

private theorem line_two (axis : AxisOrder) {k : ℝ} (hk : 0 < k)
    (i : Fin 3) (u : Site) (n : ℕ) :
    line k i u (2 * ((n+1 : ℕ) : ℤ)) ≤ line k i u (2*n) := by
  rw [show (2 : ℤ) * ((n+1 : ℕ) : ℤ) = 2 * (n : ℤ) + 1 + 1 by omega]
  exact (line_step axis hk i u (by omega)).trans (line_step axis hk i u (by omega))

private theorem line_le_profile (axis : AxisOrder) {k : ℝ} (hk : 0 < k)
    (i : Fin 3) (u : Site) (n : ℕ) :
    line k i u (2*n) - line k i u (2 * ((n+1 : ℕ) : ℤ)) ≤
      profile k i u n - profile k i u (n+1) := by
  unfold profile
  linarith [line_two axis hk i 0 n, line_two axis hk i (-u) n]

private theorem sandwich_line (axis : AxisOrder) {k : ℝ} (hk : 0 < k)
    (i : Fin 3) (u : Site) {n : ℕ}
    (h₁ : 2 * (n : ℤ) ≤ u i) (h₂ : u i < 2 * (n : ℤ) + 2) :
    pair k 0 u - pair k 0 (u + Pi.single i (1 : ℤ)) ≤
      line k i u (2*n) - line k i u (2 * ((n+1 : ℕ) : ℤ)) := by
  have hu : layer i u (u i) = u := by
    ext j
    by_cases hj : j = i
    · subst j; simp [layer]
    · simp [layer,hj]
  have hleft : pair k 0 u = line k i u (u i) := by
    rw [line,hu]
  have hright : pair k 0 (u + Pi.single i (1 : ℤ)) = line k i u (u i + 1) := by
    rw [line,← advance,hu]
  rw [hleft,hright,show (2 : ℤ) * ((n+1 : ℕ) : ℤ) = 2 * (n : ℤ) + 1 + 1 by omega]
  rcases show u i = 2 * (n : ℤ) ∨ u i = 2 * (n : ℤ) + 1 by omega with h | h
  · rw [h]
    exact sub_le_sub_left (line_step axis hk i u (by omega)) _
  · rw [h]
    exact sub_le_sub_right (line_step axis hk i u (by omega)) _

include st in
/-- Uniform longitudinal step bound. Its right hand side is four
times a common bound for the correlations outside the inner cube. -/
theorem longitudinal (axis : AxisOrder) {k : ℝ} (hk : 0 < k)
    {r : ℕ} {M : ℝ} (hb : ∀ (u : Site) (i : Fin 3), (r : ℤ) ≤ u i → pair k 0 u ≤ M)
    (i : Fin 3) (z : Site) (hz : 4 * (r : ℤ) ≤ z i) :
    (r : ℝ) * |pair k 0 z - pair k 0 (z + Pi.single i (1 : ℤ))| ≤ 4 * M := by
  let n := (z i).toNat / 2
  have hn : 2 * (n : ℤ) ≤ z i ∧ z i < 2 * (n : ℤ) + 2 := by
    unfold n
    omega
  have hm : r ≤ n := by omega
  have he := secant (profile_convex st hk i z) hm
  have hp : 0 ≤ profile k i z n := by
    have hpos (u : Site) : 0 ≤ line k i u (2*n) := (pair_bounds hk.le _ _).1
    unfold profile
    linarith [hpos 0, hpos z, hpos (-z)]
  have hu : profile k i z (n-r) ≤ 4 * M := by
    have hbound (u : Site) : line k i u (2 * ((n-r : ℕ) : ℤ)) ≤ M :=
      hb _ i (by rw [at_axis]; omega)
    unfold profile
    linarith [hbound 0, hbound z, hbound (-z)]
  rw [abs_of_nonneg (sub_nonneg.mpr (axis k hk i z (by omega)))]
  exact (mul_le_mul_of_nonneg_left
    ((sandwich_line axis hk i z hn.1 hn.2).trans (line_le_profile axis hk i z n))
    (Nat.cast_nonneg r)).trans (he.trans (sub_le_self _ hp |>.trans hu))

include st in
private theorem inversion {k : ℝ} (hk : 0 ≤ k) (z : Site) :
    pair k 0 (-z) = pair k 0 z := by
  have he := st k hk z 0
  rw [zero_sub] at he
  rw [← he]
  unfold pair
  rw [symmDiff_comm]

private theorem reverse_step (z : Site) (j : Fin 3) :
    -(z + Pi.single j (1 : ℤ)) + Pi.single j (1 : ℤ) = -z := by
  ext i
  simp only [Pi.add_apply, Pi.neg_apply]
  omega

include st in
private theorem transverse (axis : AxisOrder) (diag : DiagOrder)
    {k : ℝ} (hk : 0 < k) {r : ℕ} (hr : 1 ≤ r)
    {M : ℝ} (hb : ∀ (u : Site) (i : Fin 3), (r : ℤ) ≤ u i → pair k 0 u ≤ M)
    (i j : Fin 3) (z : Site) (hi : 8 * (r : ℤ) ≤ z i)
    (hj : |z j| ≤ 4 * (r : ℤ)) :
    (r : ℝ) * |pair k 0 z - pair k 0 (z + Pi.single j (1 : ℤ))| ≤ 4 * M := by
  have hj' := abs_le.mp hj
  have hij : i ≠ j := by
    intro he
    subst i
    omega
  let w := z + Pi.single j (1 : ℤ)
  have hwi : w i = z i := by simp [w,hij]
  have hwj : w j = z j + 1 := by simp [w]
  have hlow : |w j| ≤ 4 * (r : ℤ) + 1 := abs_le.mpr ⟨by omega,by omega⟩
  have ha : pair k 0 (z + Pi.single i (1 : ℤ)) ≤ pair k 0 w :=
    (diag k hk i j z hij (by omega)).1
  have hc : pair k 0 (w + Pi.single i (1 : ℤ)) ≤ pair k 0 z := by
    have h := (diag k hk i j w hij (by omega)).2
    rwa [show w - Pi.single j (1 : ℤ) = z from add_sub_cancel_right _ _] at h
  change (r : ℝ) * |pair k 0 z - pair k 0 w| ≤ 4 * M
  rcases le_total (pair k 0 w) (pair k 0 z) with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    apply le_trans _ (longitudinal st axis hk hb i z (by omega))
    exact mul_le_mul_of_nonneg_left
      ((sub_le_sub_left ha _).trans (le_abs_self _)) (Nat.cast_nonneg _)
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
    apply le_trans _ (longitudinal st axis hk hb i w (by omega))
    exact mul_le_mul_of_nonneg_left
      ((sub_le_sub_left hc _).trans (le_abs_self _)) (Nat.cast_nonneg _)

include st in
/-- Every lattice edge sufficiently far from zero satisfies the same
estimate. If the changing coordinate itself is large we work along it.
Otherwise a large transverse coordinate controls the two endpoints. -/
theorem edge (axis : AxisOrder) (diag : DiagOrder) {k : ℝ}
    (hk : 0 < k) {r : ℕ} (hr : 1 ≤ r)
    {M : ℝ} (hb : ∀ (u : Site) (i : Fin 3), (r : ℤ) ≤ u i → pair k 0 u ≤ M)
    (i j : Fin 3) (z : Site) (hi : 8 * (r : ℤ) ≤ |z i|) :
    (r : ℝ) * |pair k 0 z - pair k 0 (z + Pi.single j (1 : ℤ))| ≤ 4 * M := by
  let w := -(z + Pi.single j (1 : ℤ))
  have hw : w j = -(z j + 1) := by simp [w]
  have hrev :
      |pair k 0 w - pair k 0 (w + Pi.single j (1 : ℤ))| =
        |pair k 0 z - pair k 0 (z + Pi.single j (1 : ℤ))| := by
    unfold w
    rw [reverse_step, inversion st hk.le, inversion st hk.le, abs_sub_comm]
  by_cases hp : 4 * (r : ℤ) ≤ z j
  · exact longitudinal st axis hk hb j z hp
  by_cases hn : 4 * (r : ℤ) ≤ w j
  · rw [← hrev]
    exact longitudinal st axis hk hb j w hn
  have ha := abs_cases (z i)
  by_cases h : 8 * (r : ℤ) ≤ z i
  · exact transverse st axis diag hk hr hb i j z h (abs_le.mpr ⟨by omega,by omega⟩)
  have hij : i ≠ j := by
    intro he
    subst i
    omega
  have hwi : w i = -z i := by simp [w,hij]
  rw [← hrev]
  exact transverse st axis diag hk hr hb i j w (by omega) (abs_le.mpr ⟨by omega,by omega⟩)

private theorem pair_zero {z : Site} (hz : z ≠ 0) : pair 0 0 z = 0 := by
  have hn : (({0} : Finset Site) ∆ {z}).Nonempty := ⟨0, by simp [symmDiff,hz.symm]⟩
  exact correlationInfinite_beta_zero_vanish (latticeGraph 3)
    (cubicExhaustion 3) 1 0 _ hn

private theorem edge_zero {r : ℕ} (hr : 1 ≤ r) {M : ℝ} (hM : 0 ≤ M)
    (i j : Fin 3) (z : Site) (hi : 8 * (r : ℤ) ≤ |z i|) :
    (r : ℝ) * |pair 0 0 z - pair 0 0 (z + Pi.single j (1 : ℤ))| ≤ 4 * M := by
  have ha := abs_cases (z i)
  have hz : z ≠ 0 := by
    intro he
    have : z i = 0 := congrFun he i
    omega
  have hw : z + Pi.single j (1 : ℤ) ≠ 0 := by
    intro he
    have ht : z i + (Pi.single j (1 : ℤ) : Site) i = 0 := congrFun he i
    by_cases hij : i = j
    · subst i
      rw [Pi.single_eq_same] at ht
      omega
    · rw [Pi.single_eq_of_ne hij] at ht
      omega
  rw [pair_zero hz, pair_zero hw]
  simpa using (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hM)

/-- The spatial estimate applies to every lattice site after resampling.
The integer ceiling ensures the chosen lattice scale dominates dR. -/
private theorem far {K R h : ℕ → ℝ} (seq : BubbleScales bubble Kχ K R h)
    (cmp : ∀ k, 0 ≤ k → k < Kχ → Comparison k) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ n in atTop, ∀ (u : Site) (i : Fin 3), (⌈d * R n⌉₊ : ℤ) ≤ u i →
      pair (K n) 0 u ≤ 21 / d * h n := by
  filter_upwards [sample_outer seq cmp hd] with n hn
  obtain ⟨_,_,hR,hh⟩ := seq.1 n
  intro u i hi
  have hui : d * R n ≤ (u i : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hi)
  let v : Fin 3 → ℝ := fun j => (u j : ℝ) / R n
  have hl : d ≤ ‖v‖ := by
    refine le_trans ?_ (norm_le_pi_norm v i)
    rw [Real.norm_eq_abs]
    exact ((le_div_iff₀ hR).mpr hui).trans (le_abs_self _)
  let x : Punctured := ⟨v,norm_pos_iff.mp (hd.trans_le hl)⟩
  have hg : grid (R n) x = u := by
    ext j
    change ⌊R n * ((u j : ℝ) / R n)⌋ = u j
    rw [mul_div_cancel₀ _ hR.ne', Int.floor_intCast]
  have hb := (hn x hl).2
  rw [sample, hg] at hb
  exact (div_le_iff₀ hh).mp hb

private theorem large_coordinate {R d x : ℝ} (hR : 0 < R)
    (hd : |x| = 20 * d) (hm : 1 ≤ d * R)
    {z : ℤ} (hz : (z : ℝ) ∈ Set.Icc (R * x - d * R) (R * x + d * R)) :
    8 * (⌈d * R⌉₊ : ℤ) ≤ |z| := by
  have hc : (⌈d * R⌉₊ : ℝ) < d * R + 1 := Nat.ceil_lt_add_one (by linarith)
  have he : |R * x| = 20 * (d * R) := by
    rw [abs_mul, abs_of_pos hR, hd]
    ring
  have hf : 8 * (⌈d * R⌉₊ : ℝ) ≤ |(z : ℝ)| := by
    rcases abs_cases (R * x) with h | h
    · linarith [hz.1, le_abs_self (z : ℝ)]
    · linarith [hz.2, neg_le_abs (z : ℝ)]
  rw [← Int.cast_abs] at hf
  exact_mod_cast hf

private theorem normalize {R h d a b : ℝ} (hR : 0 < R) (hh : 0 < h) (hd : 0 < d)
    {r : ℕ} (hr : d * R ≤ r)
    (hb : (r : ℝ) * |a-b| ≤ 4 * (21 / d * h)) :
    dist (a/h) (b/h) ≤ (84 / d^2) / R := by
  have ht := (mul_le_mul_of_nonneg_right hr (abs_nonneg (a-b))).trans hb
  rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hh]
  field_simp at ht ⊢
  linarith

end Gradient

open Gradient in
/-- Site reflection positivity, stationarity and comparison inequalities
suffice for the unit-step bound on every admissible scale sequence.
The zero coupling is handled directly from the independent spin state. -/
theorem gradient_of_orders
    (st : ∀ k : ℝ, 0 ≤ k → ∀ z y, pair k z y = pair k 0 (y-z))
    (cmp : ∀ k, 0 ≤ k → k < Kχ → Comparison k)
    (axis : AxisOrder) (diag : DiagOrder)
    (K R h : ℕ → ℝ) (seq : BubbleScales bubble Kχ K R h) :
    LocalGridGradient K R h := by
  intro x
  have hn : ∃ i, x.val i ≠ 0 := by
    by_contra! hzero
    exact x.property (funext hzero)
  obtain ⟨i,hi⟩ := hn
  let d := |x.val i| / 20
  have hd : 0 < d := div_pos (abs_pos.mpr hi) (by norm_num)
  refine ⟨d, 84 / d^2, hd, by positivity, ?_⟩
  filter_upwards [far seq cmp hd, (seq.2.1.const_mul_atTop hd).eventually
    (eventually_ge_atTop 1)] with n hb hm
  obtain ⟨hk,_,hR,hh⟩ := seq.1 n
  have hr : 1 ≤ ⌈d * R n⌉₊ := Nat.ceil_pos.mpr (by positivity)
  intro z w hz _ j hw hj
  have he : w = z + Pi.single j (1 : ℤ) := by
    ext l
    by_cases hlj : l = j
    · subst l; simpa using hw
    · simp [hlj, hj l hlj]
  subst w
  have huge := large_coordinate hR (show |x.val i| = 20 * d by unfold d; ring) hm (hz i)
  apply Gradient.normalize hR hh hd (Nat.le_ceil _)
  rcases hk.eq_or_lt with he | hp
  · rw [← he]
    exact edge_zero hr (by positivity) i j z huge
  · exact edge st axis diag hp hr hb i j z huge

end StrictIsing.Cubic
