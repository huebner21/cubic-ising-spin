import StrictIsing.Reduction

/-! Geometry for the observation cube in the moving-mark argument. -/
noncomputable section
namespace StrictIsing.Cubic
open Filter IsingModel IsingModel.Ambient
open scoped Topology symmDiff Classical

def center (m : ℕ) : Site := fun i => if i = 0 then 4*(m : ℤ) else 0
def cube (m : ℕ) := (cubicBox 3 m).image (fun y => y + center m)

/-- Independent of any scaling sequence. Only distinct marks are required. -/
def CurrentInput : Prop :=
  ∀ k : ℝ, 0 < k → ∀ (U : Finset Site) (a b c d : Site),
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    (∀ z ∈ U, a ≠ z ∧ b ≠ z ∧ c ≠ z ∧ d ≠ z) →
    FiniteCurrents k U a b c d

def Stationary : Prop := ∀ k : ℝ, 0 < k → ∀ z y, pair k z y = pair k 0 (y-z)

theorem third_ne {R : ℝ} (hr : 1 ≤ R) :
    -(third R) ≠ 0 ∧ -(third R) ≠ third R ∧ (0 : Site) ≠ third R := by
  have hn : 1 ≤ ⌊R⌋₊ := Nat.le_floor (by simpa)
  have hp : (0 : ℤ) < ⌊R⌋₊ := by omega
  have hm : (third R) 2 = (⌊R⌋₊ : ℤ) := by simp [third]
  refine ⟨?_, ?_, ?_⟩ <;> intro he <;> have he' := congrFun he 2 <;>
    simp only [Pi.neg_apply, Pi.zero_apply, hm] at he' <;> omega

theorem cube_band {R : ℝ} (hr : 2 ≤ R) {x z : Site}
    (hx : x ∈ cubicBox 3 ⌊R⌋₊) (hz : z ∈ cube ⌊R⌋₊) : band x z R := by
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
  have hf := Nat.floor_le (by linarith : 0 ≤ R)
  have he := Nat.lt_floor_add_one R
  let d : Fin 3 → ℝ := fun i => (x i : ℝ) - (y + center ⌊R⌋₊) i
  have hb (i : Fin 3) : -(⌊R⌋₊ : ℝ) ≤ x i ∧ (x i : ℝ) ≤ ⌊R⌋₊ ∧
      -(⌊R⌋₊ : ℝ) ≤ y i ∧ (y i : ℝ) ≤ ⌊R⌋₊ := by
    obtain ⟨p,q⟩ := mem_cubicBox.mp hx i
    obtain ⟨s,t⟩ := mem_cubicBox.mp hy i
    exact_mod_cast And.intro p (And.intro q (And.intro s t))
  have hl : d 0 ≤ -R := by
    simp [d, center]
    linarith [hb 0]
  have hu (i : Fin 3) : d i ^ 2 ≤ (6*R)^2 := by
    apply sq_le_sq'
    · unfold d
      by_cases h : i = 0 <;> simp [center,h] <;> linarith [hb i, hb 0]
    · unfold d
      by_cases h : i = 0 <;> simp [center,h] <;> linarith [hb i, hb 0]
  have hsum : R ^ 2 ≤ ∑ i, d i ^ 2 := by
    exact le_trans (by nlinarith : R^2 ≤ d 0 ^ 2)
      (Finset.single_le_sum (f := fun i => d i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ 0))
  have hs : ∑ i, d i ^ 2 ≤ (12 * R)^2 := by
    refine le_trans (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hu i)) ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
    nlinarith [sq_nonneg R]
  have hp : 0 < R := by linarith
  change 1 ≤ Real.sqrt (∑ i, d i ^ 2) / R ∧ Real.sqrt (∑ i, d i ^ 2) / R ≤ 12
  rw [le_div_iff₀ hp, div_le_iff₀ hp, one_mul]
  exact ⟨Real.le_sqrt_of_sq_le hsum, Real.sqrt_le_iff.mpr ⟨by positivity,hs⟩⟩

theorem geom {R : ℝ} (hr : 2 ≤ R) :
    R ^ 3 ≤ ((cube ⌊R⌋₊).card : ℝ) ∧
    ∀ z ∈ cube ⌊R⌋₊, ∀ y ∈ cube ⌊R⌋₊, y-z ∈ cubicBox 3 ⌊2 * R⌋₊ := by
  constructor
  · have hin : Function.Injective (fun y => y + center ⌊R⌋₊) :=
      fun _ _ he => add_right_cancel he
    unfold cube
    rw [Finset.card_image_of_injective _ hin, card_cubicBox]
    push_cast
    apply pow_le_pow_left₀ (by linarith)
    linarith [Nat.lt_floor_add_one R]
  · intro z hz y hy
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
    have hh : 2 * ⌊R⌋₊ ≤ ⌊2 * R⌋₊ := Nat.le_floor (by
      push_cast; linarith [Nat.floor_le (by linarith : (0 : ℝ) ≤ R)])
    apply mem_cubicBox.mpr
    intro i
    obtain ⟨p,q⟩ := mem_cubicBox.mp hu i
    obtain ⟨s,t⟩ := mem_cubicBox.mp hv i
    simp only [Pi.sub_apply, Pi.add_apply]
    omega


theorem window_of_current (c : CurrentInput) (st : Stationary) : WindowInput := by
  intro K R h A ha hs hc
  filter_upwards [hs.2.1.eventually (eventually_ge_atTop 2), band_bounds ha hs hc] with n hr hn
  have hp : 0 < R n := by linarith
  have hz : (0 : Site) ∈ cubicBox 3 ⌊R n⌋₊ := mem_cubicBox.mpr (by intro i; simp)
  have no (x y : Site) (hb : band x y (R n)) : x ≠ y := by
    rintro rfl
    norm_num [band,separation] at hb
  have hk : 0 < K n := by
    rcases (hs.1 n).1.eq_or_lt with he|ht
    · have hmem : center ⌊R n⌋₊ ∈ cube ⌊R n⌋₊ :=
        Finset.mem_image.mpr ⟨0,hz,zero_add _⟩
      have hb := cube_band hr hz hmem
      have hl := (hn _ _ hb).1
      have hd := no _ _ hb
      have hset : (({0} : Finset Site) ∆ {center ⌊R n⌋₊}).Nonempty :=
        ⟨0, by simp [symmDiff,hd]⟩
      have heq : pair (K n) 0 (center ⌊R n⌋₊) = 0 := by
        rw [← he]
        exact correlationInfinite_beta_zero_vanish (latticeGraph 3) (cubicExhaustion 3) 1 0 _ hset
      have hh := (hs.1 n).2.2.2
      exact False.elim ((by positivity : 0 < A/24 * h n).not_ge (hl.trans_eq heq))
    · exact ht
  refine ⟨hk, ?_⟩
  intro a ha'
  obtain ⟨hm,ha0⟩ := Finset.mem_filter.mp ha'
  have ha1 : a ∈ cubicBox 3 ⌊R n⌋₊ := cubicBox_mono 3 (Nat.floor_mono (by linarith)) hm
  have hplus : third (R n) ∈ cubicBox 3 ⌊R n⌋₊ := by
    apply mem_cubicBox.mpr
    intro i
    by_cases hi : i = 2 <;> simp [third,hi]
  have hminus : -third (R n) ∈ cubicBox 3 ⌊R n⌋₊ := by
    apply mem_cubicBox.mpr
    intro i
    obtain ⟨hl,hu⟩ := mem_cubicBox.mp hplus i
    simp only [Pi.neg_apply]
    omega
  have ha2 : 0 < (a 0 : ℝ) := by linarith
  have hm' : a ≠ -third (R n) := by intro e; rw [e] at ha2; simp [third] at ha2
  have hz' : a ≠ 0 := by intro e; rw [e] at ha2; simp at ha2
  have hp' : a ≠ third (R n) := by intro e; rw [e] at ha2; simp [third] at ha2
  obtain ⟨p,q,s⟩ := third_ne (show 1 ≤ R n by linarith)
  refine ⟨⟨cube ⌊R n⌋₊,(geom hr).1,(geom hr).2,?_,fun z _ y _ => st _ hk z y,
    c _ hk _ _ _ _ _ hm' hz' hp' p q s ?_⟩⟩
  · intro z hmem
    exact ⟨cube_band hr ha1 hmem,cube_band hr hminus hmem,cube_band hr hz hmem,cube_band hr hplus hmem⟩
  · intro z hmem
    exact ⟨no _ _ (cube_band hr ha1 hmem),no _ _ (cube_band hr hminus hmem),
      no _ _ (cube_band hr hz hmem),no _ _ (cube_band hr hplus hmem)⟩

end StrictIsing.Cubic
