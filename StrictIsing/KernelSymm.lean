import StrictIsing.KernelDef
import StrictIsing.Comparison
import Mathlib.GroupTheory.Perm.Sign

/-! Signed permutations of the displacement preserve the free two-point
kernel. At a mirror through the origin both closed sides are available. -/
noncomputable section
namespace StrictIsing.Cubic
open Folding
open scoped Classical

private theorem fixed_reflection {k : ℝ} (hk : 0 < k) {θ : Site → Site} {H : Site → Prop}
    (m : MirrorOrder θ H) (ho : θ 0 = 0) (x : Site) : pair k 0 (θ x) = pair k 0 x := by
  have hn : H 0 := (m.cover 0).elim id (fun h => ho ▸ h)
  have he (z : Site) : pair k 0 (θ z) ≤ pair k 0 z := by
    rcases m.cover z with h | h
    · exact reflected_order m hk hn h
    · exact reflected_order m.opposite hk (show H (θ 0) by rwa [ho]) h
  exact le_antisymm (he x) (by simpa only [m.inv x] using he (θ x))

private theorem pair_swap {k : ℝ} (hk : 0 < k) {i j : Fin 3} (h : i ≠ j) (x : Site) :
    pair k 0 (x ∘ Equiv.swap i j) = pair k 0 x := by
  have he : x ∘ Equiv.swap i j = diag i j false 0 x := by
    ext l
    by_cases hi : l = i
    · subst l; simp [diag,Folding.flip]
    by_cases hj : l = j
    · subst l; simp [diag,Folding.flip,h.symm]
    · simp [Equiv.swap_apply_of_ne_of_ne hi hj,diag,hi,hj]
  rw [he]
  apply fixed_reflection hk (diag_order h false 0)
  ext l
  simp [diag,Folding.flip]

theorem pair_perm {k : ℝ} (hk : 0 < k) (σ : Equiv.Perm (Fin 3)) (x : Site) :
    pair k 0 (x ∘ σ) = pair k 0 x := by
  induction σ using Equiv.Perm.swap_induction_on' with
  | one => rfl
  | mul_swap σ i j h ih => exact (pair_swap hk h (x ∘ σ)).trans ih

theorem pair_signed_perm {k : ℝ} (hk : 0 < k) : SignedPerm (pair k 0) := by
  intro σ x y h
  refine Eq.trans ?_ (pair_perm hk σ x)
  exact le_antisymm (compare_abs hk fun i => (h i).ge) (compare_abs hk fun i => (h i).le)

theorem doubled_symm {k : ℝ} (hk : 0 < k) : SignedPerm (doubled k) := by
  intro σ x y h
  apply pair_signed_perm hk σ (twice x) (twice y)
  intro i
  simp only [twice,abs_mul,h i]

end StrictIsing.Cubic
