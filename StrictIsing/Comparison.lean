import StrictIsing.Planes

/-!
## Free-state comparison from separating mirrors

A single axial reflection compares two sites differing in one coordinate.
Diagonal reflections then move the entire one-norm of a site to one
chosen axis. The result holds for the infinite-volume pair function at
every nonnegative coupling.
-/

noncomputable section
namespace StrictIsing.Cubic
open IsingModel IsingModel.Ambient
open scoped symmDiff Classical

/-- Either closed half-space can be taken as the near side. -/
theorem MirrorOrder.opposite {θ : Site → Site} {H : Site → Prop}
    (m : MirrorOrder θ H) : MirrorOrder θ (fun x => H (θ x)) := by
  refine ⟨m.inv,m.adj,fun x => m.cover (θ x),?_,?_⟩
  · intro x hx hx'
    rw [m.inv] at hx'
    exact m.unique x hx' hx
  · intro x y he hx hne hy
    have hne' : θ (θ x) ≠ θ x := by rw [m.inv]; exact hne.symm
    have ht := m.cross (θ x) (θ y) ((m.adj x y).mpr he) hx hne' hy
    exact m.inv.injective ht

namespace Folding

/-- Moving one coordinate towards zero can only increase the pair
correlation. The signs of the old and new coordinates may differ. -/
theorem replace_coord {k : ℝ} (hk : 0 < k) {x y : Site} (i : Fin 3)
    (h : |y i| ≤ |x i|) (same : ∀ j, j ≠ i → x j = y j) :
    pair k 0 x ≤ pair k 0 y := by
  let m := x i + y i
  have he : x = axial i m y := by
    funext j
    by_cases hj : j = i
    · subst j; simp [axial,m]
    · simp [axial,hj,same j hj]
  rw [he]
  rcases le_total 0 (x i) with hpos | hneg
  · rw [abs_of_nonneg hpos, abs_le] at h
    exact reflected_order (axial_order i m) hk
      (by simp only [Pi.zero_apply,m]; omega) (by unfold m; omega)
  · rw [abs_of_nonpos hneg, abs_le] at h
    exact reflected_order (axial_order i m).opposite hk
      (by simp only [axial,if_true,Pi.zero_apply,m]; omega)
      (by simp only [axial,if_true,m]; omega)

/-- Coordinatewise comparison, including arbitrary sign changes. -/
theorem compare_abs {k : ℝ} (hk : 0 < k) {x y : Site}
    (h : ∀ i, |y i| ≤ |x i|) : pair k 0 x ≤ pair k 0 y := by
  let v (s : Finset (Fin 3)) : Site := fun i => if i ∈ s then y i else x i
  have step (s : Finset (Fin 3)) : pair k 0 x ≤ pair k 0 (v s) := by
    induction s using Finset.induction_on with
    | empty =>
      have he : v ∅ = x := by ext i; simp [v]
      rw [he]
    | @insert i s hi ih =>
      apply ih.trans
      apply replace_coord hk i
      · simpa [v,hi] using h i
      · intro j hj
        simp [v,hj]
  have hu : v Finset.univ = y := by ext i; simp [v]
  simpa only [hu] using step Finset.univ

private def collect (i : Fin 3) (y : Site) (s : Finset (Fin 3)) : Site :=
  fun l => if l = i then ∑ j ∈ insert i s, |y j| else if l ∈ s then 0 else |y l|

private theorem collect_nonneg (i : Fin 3) (y : Site) (s : Finset (Fin 3)) (l : Fin 3) :
    0 ≤ collect i y s l := by
  unfold collect
  split
  · exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  · split
    · exact le_rfl
    · exact abs_nonneg _

private theorem collect_insert {i j : Fin 3} (h : i ≠ j) (y : Site)
    {s : Finset (Fin 3)} (hj : j ∉ s) :
    collect i y (insert j s) = diag i j false (collect i y s i) (collect i y s) := by
  funext l
  by_cases hi : l = i
  · subst l
    have hn : j ∉ insert i s := by simp [h.symm,hj]
    have he : insert i (insert j s) = insert j (insert i s) := Finset.insert_comm _ _ _
    simp only [diag, if_true, flip, Bool.false_eq_true, if_false, collect,
      if_neg h.symm, if_neg hj, he, Finset.sum_insert hn]
    rw [add_comm]
  · by_cases hj' : l = j
    · subst l; simp [diag,flip,h.symm,collect]
    · simp [collect,diag,hi,hj']

private theorem collect_order {k : ℝ} (hk : 0 < k) (i : Fin 3) (y : Site)
    (s : Finset (Fin 3)) (hi : i ∉ s) :
    pair k 0 (collect i y s) ≤ pair k 0 y := by
  induction s using Finset.induction_on with
  | empty =>
    apply compare_abs hk
    intro l
    by_cases h : l = i
    · subst l; simp [collect]
    · simp [collect,h]
  | @insert j s hj ih =>
    have hn : i ≠ j ∧ i ∉ s := by simpa using hi
    have h0 := collect_nonneg i y s i
    have h1 := collect_nonneg i y s j
    rw [collect_insert hn.1 y hj]
    apply le_trans _ (ih hn.2)
    apply reflected_order (diag_order hn.1 false (collect i y s i)) hk
    · simpa [flip] using h0
    · simpa [flip] using h1

/-- The full one-norm versus one large coordinate comparison. -/
theorem compare_one_norm {k : ℝ} (hk : 0 < k) {x y : Site} (i : Fin 3)
    (h : (∑ j, |y j|) ≤ |x i|) : pair k 0 x ≤ pair k 0 y := by
  let s := Finset.univ.erase i
  refine le_trans (compare_abs hk ?_) (collect_order hk i y s (by simp [s]))
  intro j
  rw [abs_of_nonneg (collect_nonneg _ _ _ _)]
  by_cases hj : j = i
  · subst j
    have he : insert i s = Finset.univ := Finset.insert_erase (Finset.mem_univ _)
    simpa only [collect, if_true, he] using h
  · have hs : j ∈ s := Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩
    simp [collect,hj,hs]

end Folding

/-- Spin comparison for the infinite-volume free state. The outer point
has a coordinate of magnitude at least r. The inner point has one-norm
at most r, including when r is not divisible by three. -/
theorem comparison_free (k : ℝ) (hk : 0 ≤ k) : Comparison k := by
  intro r hr x hx y hy
  have hlarge : ∃ i, (r : ℤ) ≤ |x i| := by
    by_contra! h
    apply hx
    apply mem_cubicBox.mpr
    intro i
    have := abs_lt.mp (h i)
    omega
  obtain ⟨i,hi⟩ := hlarge
  rcases hk.eq_or_lt with rfl | hk
  · have hne : (0 : Site) ≠ x := by
      intro he
      rw [← he,Pi.zero_apply,abs_zero] at hi
      omega
    have ha : (({0} : Finset Site) ∆ {x}).Nonempty := ⟨0, by simp [symmDiff,hne]⟩
    exact (correlationInfinite_beta_zero_vanish (latticeGraph 3)
      (cubicExhaustion 3) 1 0 _ ha).le.trans (pair_bounds le_rfl 0 y).1
  apply Folding.compare_one_norm hk i
  calc
    _ ≤ ∑ _j : Fin 3, ((r/3 : ℕ) : ℤ) :=
      Finset.sum_le_sum fun j _ => abs_le.mpr (mem_cubicBox.mp hy j)
    _ = 3 * ((r/3 : ℕ) : ℤ) := by simp
    _ ≤ (r : ℤ) := by omega
    _ ≤ _ := hi

end StrictIsing.Cubic
