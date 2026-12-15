import StrictIsing.MaskDef

/-! Recover masses on exact edge supports from cumulative restrictions. -/
noncomputable section
namespace StrictIsing.Words
open StrictIsing.Cubic Finset
open scoped symmDiff Classical

def subInverse (f : Pool → ℝ) (D : Pool) : ℝ :=
  D.strongInductionOn (p := fun _ => ℝ) fun H ih =>
    f H - ∑ L ∈ H.powerset.erase H, if h : L ⊂ H then ih L h else 0

theorem strict_of_erase {L H : Pool} (hl : L ∈ H.powerset.erase H) : L ⊂ H := by
  obtain ⟨hlh,hL⟩ := mem_erase.mp hl
  exact ⟨mem_powerset.mp hL,fun he => hlh (Subset.antisymm (mem_powerset.mp hL) he)⟩

theorem subInverse_sum (f : Pool → ℝ) (D : Pool) :
    ∑ H ∈ D.powerset, subInverse f H = f D := by
  rw [← add_sum_erase _ _ (mem_powerset.mpr (Subset.refl D))]
  conv_lhs =>
    lhs
    unfold subInverse
    rw [strongInductionOn_eq]
  rw [sub_add_eq_add_sub, sub_eq_iff_eq_add]
  apply congrArg (f D + ·)
  symm
  exact sum_congr rfl fun L hl => by rw [dif_pos (strict_of_erase hl)]; rfl

theorem sub_unique {f g : Pool → ℝ} (D : Pool)
    (h : ∀ L ⊆ D, ∑ H ∈ L.powerset, f H = ∑ H ∈ L.powerset, g H) : f D = g D := by
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    have he := h D (Subset.refl _)
    have hm := mem_powerset.mpr (Subset.refl D)
    rw [← add_sum_erase _ _ hm, ← add_sum_erase _ g hm] at he
    have hu : ∑ H ∈ D.powerset.erase D, f H = ∑ H ∈ D.powerset.erase D, g H := by
      exact sum_congr rfl fun L hl => ih L (strict_of_erase hl)
        (fun H hH => h H (hH.trans (strict_of_erase hl).1))
    exact add_right_cancel (he.trans (congrArg (g D + ·) hu.symm))

def atom (N : ℕ) (k : ℝ) (A B : Finset Site) : Pool → ℝ :=
  subInverse (fun D => restricted N k D A * restricted N k D B)

theorem atom_sum (N : ℕ) (k : ℝ) (A B : Finset Site) (D : Pool) :
    ∑ H ∈ D.powerset, atom N k A B H = restricted N k D A * restricted N k D B :=
  subInverse_sum _ _

def mean (N : ℕ) (k : ℝ) (A B : Finset Site) (f : Pool → ℝ) :=
  ∑ H ∈ (pool N).powerset, atom N k A B H * f H

def visitsMass (N : ℕ) (k : ℝ) (a b z y : Site) :=
  mean N k ∅ (two a b) (fun H => HigherVoa.Ising.connInd H a z * HigherVoa.Ising.connInd H a y)

end StrictIsing.Words
