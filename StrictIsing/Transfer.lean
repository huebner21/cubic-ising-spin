import StrictIsing.Atoms

/-! Transfer from restrictions on the occupied edge set to arbitrary
observables on that finite set. Every infinite sum is an unordered HasSum. -/
noncomputable section
namespace StrictIsing.Words
open StrictIsing.Cubic Finset HigherVoa.Ising
open scoped Classical symmDiff

def below (D H : Pool) : ℝ := if H ⊆ D then 1 else 0
def atSet (D H : Pool) : ℝ := if H = D then 1 else 0

theorem below_eq (D H : Pool) : below D H = ∑ L ∈ D.powerset, atSet L H := by
  simp [below,atSet,eq_comm (a := H)]

theorem mean_below (N : ℕ) (k : ℝ) (A B : Finset Site) {D : Pool} (hd : D ⊆ pool N) :
    mean N k A B (below D) = restricted N k D A * restricted N k D B := by
  unfold mean below
  simp only [mul_ite,mul_one,mul_zero,← sum_filter]
  have he : ((pool N).powerset.filter fun H => H ⊆ D) = D.powerset := by
    ext H
    simp only [mem_filter,mem_powerset]
    exact and_iff_right_of_imp (fun h => h.trans hd)
  rw [he,atom_sum]

theorem mean_at (N : ℕ) (k : ℝ) (A B : Finset Site) {D : Pool} (hd : D ⊆ pool N) :
    mean N k A B (atSet D) = atom N k A B D := by
  simp [mean,atSet,hd]

/-- Equality of cumulative mass functions determines equality of exact
support sums, by finite subtraction, without rearranging an infinite series. -/
theorem cumulative {ι : Type*} (P : Pool) (a : Pool → ℝ) (b : ι → Pool → ℝ)
    (h : ∀ D ⊆ P, HasSum (fun i => ∑ H ∈ D.powerset, b i H) (∑ H ∈ D.powerset, a H))
    {D : Pool} (hd : D ⊆ P) : HasSum (fun i => b i D) (a D) := by
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    have ht := hasSum_sum (s := D.powerset.erase D) (fun H hH =>
      ih H (strict_of_erase hH) ((strict_of_erase hH).1.trans hd))
    have hu := (h D hd).sub ht
    have hm := mem_powerset.mpr (Subset.refl D)
    simp only [← add_sum_erase _ _ hm, add_sub_cancel_right] at hu
    exact hu

variable {N : ℕ} {k : ℝ}

theorem contained (t : BoxWord N) (c : Fin t.1 → Colour) (P : Finset Colour) :
    occ (ends t) c P ⊆ pool N := by
  intro e he
  obtain ⟨i,_,rfl⟩ := mem_occ.mp he
  exact mem_image.mpr ⟨t.2 i,mem_univ _,rfl⟩

theorem support_transfer (s : Colour → Finset Site) (P : Finset Colour)
    (g : ∀ t : BoxWord N, (Fin t.1 → Colour) → ℝ)
    (A B : Finset Site) (M : ℝ)
    (h : ∀ D ⊆ pool N, HasSum (fun t : BoxWord N =>
      mass k t * ∑ c ∈ colourings (ends t) s, below D (occ (ends t) c P) * g t c)
      (restricted N k D A * restricted N k D B * M))
    (f : Pool → ℝ) :
    HasSum (fun t : BoxWord N => mass k t *
      ∑ c ∈ colourings (ends t) s, f (occ (ends t) c P) * g t c)
      (mean N k A B f * M) := by
  let a := fun H => atom N k A B H * M
  let b := fun (t : BoxWord N) H => mass k t *
    ∑ c ∈ colourings (ends t) s, atSet H (occ (ends t) c P) * g t c
  have hh (D : Pool) (hd : D ⊆ pool N) :
      HasSum (fun t => ∑ H ∈ D.powerset, b t H) (∑ H ∈ D.powerset, a H) := by
    unfold a
    rw [← sum_mul,atom_sum]
    apply (h D hd).congr_fun
    intro t
    unfold b
    rw [← mul_sum, sum_comm (s := D.powerset)]
    refine congrArg (mass k t * ·) (sum_congr rfl fun c _ => ?_)
    rw [below_eq,sum_mul]
  have hv := hasSum_sum (s := (pool N).powerset)
    (fun H hH => (cumulative _ a b hh (mem_powerset.mp hH)).mul_left (f H))
  have hz : (∑ H ∈ (pool N).powerset, f H * a H) = mean N k A B f * M := by
    rw [mean,sum_mul]
    exact sum_congr rfl fun H _ => by unfold a; ring
  rw [hz] at hv
  apply hv.congr_fun
  intro t
  unfold b
  simp only [mul_sum]
  rw [sum_comm (s := (pool N).powerset)]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_eq_single_of_mem (occ (ends t) c P) (mem_powerset.mpr (contained t c P))]
  · simp [atSet]; ring
  · intro H _ he
    simp [atSet, Ne.symm he]

end StrictIsing.Words
