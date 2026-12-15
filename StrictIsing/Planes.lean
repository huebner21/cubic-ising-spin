import StrictIsing.MirrorOrder

/-! Reflection geometry for the axis and diagonal comparisons. -/
noncomputable section
namespace StrictIsing.Cubic
open IsingModel IsingModel.Ambient Finset
open scoped symmDiff Classical

def ReflectedOrder : Prop :=
  ∀ {θ : Site → Site} {H : Site → Prop}, MirrorOrder θ H →
    ∀ {k : ℝ}, 0 < k → ∀ {x y : Site}, H x → H y → pair k x (θ y) ≤ pair k x y

theorem reflected_order : ReflectedOrder := by
  intro θ H m k hk x y hx hy
  exact m.le hk hx hy

namespace Folding

def axial (i : Fin 3) (m : ℤ) (x : Site) : Site :=
  fun l => if l = i then m - x i else x l

theorem two_steps {x y : Site} (ha : (latticeGraph 3).Adj x y)
    {i j : Fin 3} (h : i ≠ j) : |x i - y i| + |x j - y j| ≤ 1 := by
  change (∑ l, |x l - y l|) = 1 at ha
  have he := sum_le_sum_of_subset_of_nonneg (f := fun l => |x l - y l|)
    (subset_univ ({i,j} : Finset (Fin 3))) (fun _ _ _ => abs_nonneg _)
  rwa [sum_pair h, ha] at he

theorem axial_order (i : Fin 3) (m : ℤ) :
    MirrorOrder (axial i m) (fun x => 2 * x i ≤ m) := by
  constructor
  · intro x; ext l
    by_cases h : l = i <;> simp [axial,h]
  · intro x y
    change (∑ l, |axial i m x l - axial i m y l|) = 1 ↔ (∑ l, |x l - y l|) = 1
    have e : (∑ l, |axial i m x l - axial i m y l|) = ∑ l, |x l - y l| := by
      apply sum_congr rfl
      intro l _
      by_cases hl : l = i
      · subst l
        simp only [axial, if_true, sub_sub_sub_cancel_left, abs_sub_comm (y i)]
      · simp [axial,hl]
    rw [e]
  · intro x
    simp only [axial, if_true]
    omega
  · intro x hx hx'
    simp only [axial, if_true] at hx'
    funext l
    by_cases hl : l = i
    · subst l; simp only [axial, if_true]; omega
    · simp [axial,hl]
  · intro x y ha hx hne hy
    have he : 2 * x i ≠ m := by
      intro eq
      apply hne
      funext l
      by_cases hl : l = i
      · subst l; simp only [axial, if_true]; omega
      · simp [axial,hl]
    have hb : |x i - y i| ≤ 1 :=
      (single_le_sum (f := fun l => |x l - y l|) (fun _ _ => abs_nonneg _) (mem_univ i)).trans
        (show (∑ l, |x l - y l|) = 1 from ha).le
    rw [abs_le] at hb
    ext l
    by_cases hl : l = i
    · subst l; simp only [axial, if_true]; omega
    · have h2 := two_steps ha hl
      have hh := le_abs_self (x l - y l)
      have hh' := neg_le_abs (x l - y l)
      have hi := neg_le_abs (x i - y i)
      simp only [axial,if_neg hl]
      omega

def flip (b : Bool) (x : ℤ) := if b then -x else x

def diag (i j : Fin 3) (b : Bool) (m : ℤ) (x : Site) : Site :=
  fun l => if l = i then m + flip b (x j) else if l = j then flip b (x i - m) else x l

theorem diag_order {i j : Fin 3} (h : i ≠ j) (b : Bool) (m : ℤ) :
    MirrorOrder (diag i j b m) (fun x => x i - flip b (x j) ≤ m) := by
  have fixed (x : Site) (hx : x i - flip b (x j) = m) : diag i j b m x = x := by
    funext l
    by_cases hl : l = i
    · subst l; simp only [diag, if_true]; omega
    by_cases hl' : l = j
    · subst l; cases b <;> simp [diag, flip, h.symm] at hx ⊢ <;> omega
    · simp [diag,hl,hl']
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro x; funext l
    by_cases hi : l = i
    · subst l; cases b <;> simp [diag,h.symm,flip]
    by_cases hj : l = j
    · subst l; cases b <;> simp [diag,h.symm,flip]
    · simp [diag,hi,hj]
  · intro x y
    change (∑ l, |diag i j b m x l - diag i j b m y l|) = 1 ↔ (∑ l, |x l - y l|) = 1
    have e : (∑ l, |diag i j b m x l - diag i j b m y l|) = ∑ l, |x l - y l| := by
      apply Fintype.sum_equiv (Equiv.swap i j)
      intro l
      by_cases hi : l = i
      · subst l; cases b <;> simp [diag,flip]
        rw [show -x j + y j = y j - x j by ring, abs_sub_comm]
      by_cases hj : l = j
      · subst l; cases b <;> simp [diag,flip,h.symm,abs_sub_comm (y i)]
      · simp [Equiv.swap_apply_of_ne_of_ne hi hj,diag,hi,hj]
    rw [e]
  · intro x
    cases b <;> simp [diag,flip,h.symm] <;> omega
  · intro x hx hx'
    apply fixed
    cases b <;> simp [diag,flip,h.symm] at hx hx' ⊢ <;> omega
  · intro x y ha hx hne hy
    have hm : x i - flip b (x j) ≠ m := fun e => hne (fixed x e)
    have h2 := two_steps ha h
    have hi := neg_le_abs (x i - y i)
    have hj := le_abs_self (x j - y j)
    have hj' := neg_le_abs (x j - y j)
    cases b <;> simp [flip] at hm hx hy <;> omega

variable (ord : ReflectedOrder)
include ord

theorem axis_step {k : ℝ} (hk : 0 < k) (i : Fin 3) (z : Site) (h : 0 ≤ z i) :
    pair k 0 (z + Pi.single i (1:ℤ)) ≤ pair k 0 z := by
  have he : z + Pi.single i (1:ℤ) = axial i (2*z i+1) z := by
    funext l; by_cases hl : l = i
    · subst l; simp [axial]; omega
    · simp [axial,hl]
  rw [he]
  exact ord (axial_order i _) hk (by simp; omega) (by omega)

theorem diagonal_step {k : ℝ} (hk : 0 < k) (i j : Fin 3) (z : Site)
    (h : i ≠ j) (hz : |z j| ≤ z i) :
    pair k 0 (z + Pi.single i (1:ℤ)) ≤ pair k 0 (z + Pi.single j (1:ℤ)) ∧
    pair k 0 (z + Pi.single i (1:ℤ)) ≤ pair k 0 (z - Pi.single j (1:ℤ)) := by
  rw [abs_le] at hz
  constructor
  · have he : z + Pi.single i (1:ℤ) = diag i j false (z i - z j) (z + Pi.single j 1) := by
      funext l
      by_cases hl : l = i
      · subst l; simp [diag,flip]; omega
      by_cases hm : l = j
      · subst l; simp [diag,flip,h,h.symm]
      · simp [diag,hl,hm]
    rw [he]
    exact ord (diag_order h false _) hk (by simp [flip]; omega) (by simp [flip,h]; omega)
  · have he : z + Pi.single i (1:ℤ) = diag i j true (z i + z j) (z - Pi.single j 1) := by
      funext l
      by_cases hl : l = i
      · subst l; simp [diag,flip]
      by_cases hm : l = j
      · subst l; simp [diag,flip,h,h.symm]
      · simp [diag,hl,hm]
    rw [he]
    exact ord (diag_order h true _) hk (by simp [flip]; omega) (by simp [flip,h])

end Folding
end StrictIsing.Cubic
