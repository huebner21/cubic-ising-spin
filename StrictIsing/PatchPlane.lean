import StrictIsing.Newton
import StrictIsing.Potential
import StrictIsing.Planes

/-!
## Offset transverse planes for Newton probes

The offset m is signed. The mirror is through the lattice plane xⱼ = m.
A positive offset uses its upper side, and a negative offset its lower
side. Separation of the six marks uses the offset and the axial spacing,
independently of the support and signed weights of the probe.
-/
noncomputable section
namespace StrictIsing.Cubic.PatchPlane
open IsingModel IsingModel.Ambient Filter Finset Folding
open scoped symmDiff Classical Topology

def height (j : Fin 3) (m : ℤ) (x : Site) :=
  if 0 < m then x j - m else m - x j

/-- The factor 2 in the reflection parameter places its fixed sites
at the signed offset m. -/
theorem plane {p : Probe} {j : Fin 3} (hj : j ≠ 2) {m : ℤ}
    (hm : p.mirror = axial j (2*m))
    (hs : ∀ x ∈ p.U, 0 ≤ height j m x) (R : ℝ) :
    p.Plane (-third R) 0 (third R) (height j m) := by
  have ho := axial_order j (2*m)
  constructor
  · rw [hm]; exact ho.inv
  · rw [hm]; exact ho.adj
  · intro x
    rw [hm]
    simp only [height, axial, if_true]
    split <;> omega
  · intro x hx
    have he : x j = m := by unfold height at hx; split at hx <;> omega
    rw [hm]
    ext i
    by_cases h : i = j
    · subst i; simp [axial,he]; omega
    · simp [axial,h]
  · intro x y he hx
    have hsum : (∑ i, |x i - y i|) = 1 := he
    have hstep : |x j - y j| ≤ 1 := (single_le_sum (f := fun i => |x i - y i|)
      (fun i _ => abs_nonneg _) (mem_univ j)).trans hsum.le
    rw [abs_le] at hstep
    unfold height at *
    split_ifs at * <;> omega
  · exact hs
  · simp only [height, Pi.neg_apply, Pi.zero_apply, third, if_neg hj]
    split <;> omega

private theorem marks_card {a b c : Site} (h₁ : a ≠ b) (h₂ : a ≠ c) (h₃ : b ≠ c) :
    (tripleMarks a b c).card = 3 := by
  have ha : Disjoint ({a} : Finset Site) {b} := by simp [h₁]
  have hb : Disjoint (({a} : Finset Site) ∪ {b}) {c} := by simp [h₂.symm,h₃.symm]
  rw [tripleMarks, Finset.symmDiff_eq_union ha, Finset.symmDiff_eq_union hb,
    card_union_of_disjoint hb, card_union_of_disjoint ha]
  simp

private theorem mark_cases {a b c x : Site} (hx : x ∈ tripleMarks a b c) :
    x = a ∨ x = b ∨ x = c := by
  simp only [tripleMarks, mem_symmDiff, mem_singleton] at hx
  tauto

private def Mark (j : Fin 3) (m t : ℤ) (x : Site) : Prop :=
  (x j = 0 ∨ x j = 2*m) ∧ (x 2 = -t ∨ x 2 = 0 ∨ x 2 = t) ∧
  ∀ i, i ≠ j → i ≠ 2 → x i = 0

private theorem six_data {p : Probe} {j : Fin 3} (hj : j ≠ 2) {m : ℤ} (hm : m ≠ 0)
    (hp : p.mirror = axial j (2*m)) {R : ℝ} (hR : 1 ≤ R) :
    (p.six (-third R) 0 (third R)).card = 6 ∧
    ∀ x ∈ p.six (-third R) 0 (third R), Mark j m ⌊R⌋₊ x := by
  let A := tripleMarks (-third R) 0 (third R)
  let B := tripleMarks (p.mirror (-third R)) (p.mirror 0) (p.mirror (third R))
  have ha (x : Site) (hx : x ∈ A) : x j = 0 ∧ Mark j m ⌊R⌋₊ x := by
    rcases mark_cases hx with rfl | rfl | rfl <;> simp [Mark,third,hj]
    all_goals grind
  have hb (x : Site) (hx : x ∈ B) : x j = 2*m ∧ Mark j m ⌊R⌋₊ x := by
    rcases mark_cases hx with rfl | rfl | rfl <;> simp [hp,axial,Mark,third,hj,hj.symm]
    all_goals grind
  have hd : Disjoint A B := by
    refine disjoint_left.mpr ?_
    intro x h h'
    have h₀ := (ha x h).1
    have h₁ := (hb x h').1
    omega
  have hin : Function.Injective p.mirror := by
    rw [hp]
    exact (axial_order j _).inv.injective
  obtain ⟨hab,hac,hbc⟩ := third_ne hR
  change (A ∆ B).card = 6 ∧ ∀ x ∈ A ∆ B, _
  rw [Finset.symmDiff_eq_union hd,card_union_of_disjoint hd]
  refine ⟨?_,fun x hx => (mem_union.mp hx).elim (fun h => (ha x h).2) (fun h => (hb x h).2)⟩
  have h1 : A.card = 3 := marks_card hab hac hbc
  have h2 : B.card = 3 := marks_card (hin.ne hab) (hin.ne hac) (hin.ne hbc)
  omega

private theorem mark_bounds {j : Fin 3} {m t : ℤ} {x : Site}
    (ht : 0 ≤ t) (hx : Mark j m t x) (i : Fin 3) : |x i| ≤ 2 * |m| + t := by
  obtain ⟨ha,hb,hc⟩ := hx
  have hp := le_abs_self m
  have hn := neg_le_abs m
  rw [abs_le]
  by_cases hi : i = j
  · subst i; omega
  by_cases he : i = 2
  · subst i; omega
  have hz := hc i hi he
  omega

private theorem mark_gap {j : Fin 3} {m t : ℤ} {x y : Site}
    (ht : 0 ≤ t) (hx : Mark j m t x) (hy : Mark j m t y) (hne : x ≠ y) :
    ∃ i, |m| ≤ |x i - y i| ∨ t ≤ |x i - y i| := by
  obtain ⟨ha,hb,hc⟩ := hx
  obtain ⟨hd,he,hf⟩ := hy
  by_cases h : x j = y j
  · have hh : x 2 ≠ y 2 := by
      intro h₂
      apply hne
      ext i
      by_cases hi : i = j
      · exact hi.symm ▸ h
      by_cases hi' : i = 2
      · exact hi'.symm ▸ h₂
      rw [hc _ hi hi', hf _ hi hi']
    refine ⟨2, Or.inr ?_⟩
    have hu := le_abs_self (x 2 - y 2)
    have hl := neg_le_abs (x 2 - y 2)
    omega
  · refine ⟨j, Or.inl ?_⟩
    have hu := le_abs_self (x j - y j)
    have hl := neg_le_abs (x j - y j)
    have hs := abs_cases m
    omega

private theorem mark_sep {j : Fin 3} {m : ℤ} {x y : Site} {R d M : ℝ}
    (hr : 2 ≤ R) (hM : 0 ≤ M) (hl : d * R ≤ |(m : ℝ)|) (hu : |(m : ℝ)| ≤ M * R)
    (hx : Mark j m ⌊R⌋₊ x) (hy : Mark j m ⌊R⌋₊ y) (hne : x ≠ y) :
    min d (1/2) ≤ separation x y R ∧ separation x y R ≤ 4 * (2*M + 1) := by
  have hp : 0 < R := by linarith
  let v (i : Fin 3) := (x i : ℝ) - y i
  have h₁ : ∃ i, min d (1/2) * R ≤ |v i| := by
    obtain ⟨i,hi⟩ := mark_gap (by positivity) hx hy hne
    refine ⟨i,?_⟩
    rcases hi with hi | hi
    · have h : |(m : ℝ)| ≤ |v i| := by dsimp [v]; exact_mod_cast hi
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hp.le).trans (hl.trans h)
    · have h : (⌊R⌋₊ : ℝ) ≤ |v i| := by dsimp [v]; exact_mod_cast hi
      apply le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hp.le)
      linarith [Nat.lt_floor_add_one R]
  let B := (2*M + 1) * R
  have hB : 0 < B := by unfold B; positivity
  have hb (z : Site) (hz : Mark j m ⌊R⌋₊ z) (i : Fin 3) : |(z i : ℝ)| ≤ B := by
    have h : |(z i : ℝ)| ≤ 2 * |(m : ℝ)| + ⌊R⌋₊ := by
      exact_mod_cast mark_bounds (by positivity) hz i
    unfold B
    linarith [Nat.floor_le hp.le]
  have h₂ (i : Fin 3) : v i ^ 2 ≤ (2*B)^2 := by
    have ha := abs_le.mp (hb x hx i)
    have hc := abs_le.mp (hb y hy i)
    unfold v
    exact sq_le_sq' (by linarith) (by linarith)
  change min d (1/2) ≤ Real.sqrt (∑ i, v i^2) / R ∧
    Real.sqrt (∑ i, v i^2) / R ≤ 4 * (2*M + 1)
  rw [le_div_iff₀ hp,div_le_iff₀ hp]
  constructor
  · obtain ⟨i,hi⟩ := h₁
    apply hi.trans
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (single_le_sum (f := fun i => v i ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ i))
  · rw [mul_assoc 4]
    apply Real.sqrt_le_iff.mpr
    change 0 ≤ 4 * B ∧ _ ≤ (4 * B)^2
    refine ⟨by positivity, (sum_le_sum (s := Finset.univ) (fun i _ => h₂ i)).trans ?_⟩
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
    nlinarith [sq_nonneg B]

/-- Both geometric requirements for one transverse patch. The offset
can vary with n and change sign. The constants for the six distances are
min(d,1/2) and 4(2M+1). -/
theorem geometry {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    {p : ℕ → Probe} {j : Fin 3} (hj : j ≠ 2) {m : ℕ → ℤ}
    {d M : ℝ} (hd : 0 < d) (hdM : d ≤ M)
    (bounds : ∀ᶠ n in atTop, d * R n ≤ |(m n : ℝ)| ∧ |(m n : ℝ)| ≤ M * R n)
    (mirrors : ∀ᶠ n in atTop, (p n).mirror = axial j (2*m n))
    (support : ∀ᶠ n in atTop, ∀ x ∈ (p n).U, 0 ≤ height j (m n) x) :
    (∀ᶠ n in atTop, ∃ r : Site → ℤ, (p n).Plane (-third (R n)) 0 (third (R n)) r) ∧
    SixApart R (fun n => (p n).six (-third (R n)) 0 (third (R n))) := by
  constructor
  · filter_upwards [mirrors,support] with n hn hs
    exact ⟨_,plane hj hn hs _⟩
  · have hM := hd.le.trans hdM
    refine ⟨min d (1/2), 4 * (2*M + 1), by positivity,
      (min_le_left _ _).trans (by linarith), ?_⟩
    filter_upwards [hR.eventually (eventually_ge_atTop 2),bounds,mirrors] with n hr hb hm
    have hn : m n ≠ 0 := by
      intro he
      have h := (mul_pos hd (by linarith : 0 < R n)).trans_le hb.1
      simp [he] at h
    obtain ⟨hc,hx⟩ := six_data hj hn hm (show 1 ≤ R n by linarith)
    exact ⟨hc,fun x ix y iy hne => mark_sep hr hM hb.1 hb.2 (hx x ix) (hx y iy) hne⟩

/-- Rounding the absolute offset upward by less than one lattice spacing
works for either sign of the desired continuum offset. -/
def rounded (d R : ℝ) (negative : Bool) : ℤ :=
  if negative then -(⌈d*R⌉₊ : ℤ) else ⌈d*R⌉₊

theorem rounded_geometry {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    {j : Fin 3} (hj : j ≠ 2) {d : ℝ} (hd : 0 < d)
    (negative : Bool) (U : ℕ → Finset Site) (w : ℕ → Site → ℝ)
    (support : ∀ᶠ n in atTop, ∀ x ∈ U n, 0 ≤ height j (rounded d (R n) negative) x) :
    let p : ℕ → Probe := fun n => ⟨U n,w n,axial j (2 * rounded d (R n) negative)⟩
    (∀ᶠ n in atTop, ∃ r : Site → ℤ, (p n).Plane (-third (R n)) 0 (third (R n)) r) ∧
    SixApart R (fun n => (p n).six (-third (R n)) 0 (third (R n))) := by
  intro p
  apply geometry hR (p := p) hj (m := fun n => rounded d (R n) negative)
    hd (M := d+1) (by linarith) _ (Eventually.of_forall fun _ => rfl) support
  filter_upwards [hR.eventually (eventually_ge_atTop 1)] with n hr
  have he : |(rounded d (R n) negative : ℝ)| = (⌈d * R n⌉₊ : ℝ) := by
    cases negative <;> simp [rounded]
  rw [he]
  refine ⟨Nat.le_ceil _,?_⟩
  linarith [Nat.ceil_lt_add_one (mul_nonneg hd.le (by linarith : 0 ≤ R n))]

/-- The gap to the plane supplies the lower distance bound in the
reflected Newton sum. The entire support and offset lie in a scaled
cube of radius M. -/
theorem reflected_band {R d M : ℝ} (hR : 0 < R) (hM : 0 < M) {j : Fin 3} {m : ℤ}
    (hm : |(m : ℝ)| ≤ M * R) {x y : Site}
    (hx : d * R ≤ (height j m x : ℝ)) (hy : d * R ≤ (height j m y : ℝ))
    (bx : ∀ i, |(x i : ℝ)| ≤ M * R) (by' : ∀ i, |(y i : ℝ)| ≤ M * R) :
    2*d ≤ separation x (axial j (2*m) y) R ∧
      separation x (axial j (2*m) y) R ≤ 8*M := by
  let v (i : Fin 3) := (x i : ℝ) - (axial j (2*m) y i : ℝ)
  have hlo : 2*d * R ≤ |v j| := by
    unfold height at hx hy
    simp only [v, axial, if_true,Int.cast_sub,Int.cast_mul,Int.cast_ofNat]
    split_ifs at hx hy <;> push_cast at hx hy
    · linarith [le_abs_self ((x j : ℝ) - (2 * m - y j))]
    · linarith [neg_le_abs ((x j : ℝ) - (2 * m - y j))]
  have hh (i : Fin 3) : v i ^ 2 ≤ (4*M*R)^2 := by
    have ha := abs_le.mp (bx i)
    have hb := abs_le.mp (by' i)
    have hc := abs_le.mp hm
    have hp := mul_pos hM hR
    by_cases he : i = j
    · subst i
      apply sq_le_sq' <;> simp [v,axial] <;> linarith
    · apply sq_le_sq' <;> simp [v,axial,he] <;> linarith
  change 2*d ≤ Real.sqrt (∑ i, v i^2) / R ∧ Real.sqrt (∑ i, v i^2) / R ≤ 8*M
  rw [le_div_iff₀ hR,div_le_iff₀ hR]
  constructor
  · apply hlo.trans
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (single_le_sum (f := fun i => v i ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ j))
  · apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, (sum_le_sum (s := Finset.univ) (fun i _ => hh i)).trans ?_⟩
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
    linarith [sq_nonneg (M * R)]

/-- For bounded patches with a uniform gap, a bound on total variation
and cancellation on a potential net give both geometric fields in
NewtonTest. The same d can be a lower bound for both offset and gap. -/
theorem sampled_of_net {R : ℕ → ℝ} (hr : ∀ n, 0 < R n) (hR : Tendsto R atTop atTop)
    {p : ℕ → Probe} {j : Fin 3} (hj : j ≠ 2) {m : ℕ → ℤ}
    {d M C : ℝ} (hd : 0 < d) (hdM : d ≤ M) (hc : 0 < C)
    (bounds : ∀ᶠ n in atTop, d * R n ≤ |(m n : ℝ)| ∧ |(m n : ℝ)| ≤ M * R n)
    (mirrors : ∀ᶠ n in atTop, (p n).mirror = axial j (2*m n))
    (support : ∀ᶠ n in atTop, ∀ x ∈ (p n).U, d * R n ≤ (height j (m n) x : ℝ) ∧
      ∀ i, |(x i : ℝ)| ≤ M * R n)
    (variation : ∀ᶠ n in atTop, ∑ x ∈ (p n).U, |(p n).w x| ≤ C)
    (net : PotentialNet R p) :
    (∀ᶠ n in atTop, ∃ r : Site → ℤ, (p n).Plane (-third (R n)) 0 (third (R n)) r) ∧
    Sampled R p (fun n => -third (R n)) (fun _ => 0) (fun n => third (R n)) := by
  have side : ∀ᶠ n in atTop, ∀ x ∈ (p n).U, 0 ≤ height j (m n) x := by
    filter_upwards [support] with n hn
    intro x hx
    exact_mod_cast (mul_pos hd (hr n)).le.trans (hn x hx).1
  obtain ⟨hp,hs⟩ := geometry hR hj hd hdM bounds mirrors side
  refine ⟨hp, Sampled.of_net hr hc (by positivity : 0 < 2*d)
    (by linarith : 2*d ≤ 8*M) variation ?_ net hs⟩
  filter_upwards [bounds,mirrors,support] with n hb hm hn
  intro x hx y hy
  rw [hm]
  exact reflected_band (hr n) (hd.trans_le hdM) hb.2
    (hn x hx).1 (hn y hy).1 (hn x hx).2 (hn y hy).2

end StrictIsing.Cubic.PatchPlane
