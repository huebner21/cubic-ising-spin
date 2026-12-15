import StrictIsing.Spheres
import StrictIsing.Euclidean
import StrictIsing.Evolution

/-! A finite list of targets can be fixed before constructing the walk. -/
noncomputable section
namespace StrictIsing.Cubic.Quad
open Finset IsingModel.Ambient PatchPlane Folding
open scoped Classical

def plus (i : Fin 4) : Prop := i.val % 2 = 0

def facing (x : Pt) (i : Fin 4) : Prop :=
  if plus i then 2/3 * rho x ≤ x (transverseAxis i) else x (transverseAxis i) ≤ -(2/3 * rho x)

theorem has_face (x : Pt) : ∃ i, facing x i := by
  rcases dominant x with a | b
  · rcases le_abs.mp a with h|h
    · exact ⟨0,by norm_num [facing,plus,transverseAxis]; exact h⟩
    · exact ⟨1,by norm_num [facing,plus,transverseAxis]; linarith⟩
  · rcases le_abs.mp b with h|h
    · exact ⟨2,by norm_num [facing,plus,transverseAxis]; exact h⟩
    · exact ⟨3,by norm_num [facing,plus,transverseAxis]; linarith⟩

def slot (x : Pt) := Classical.choose (has_face x)

def offset (δ R : ℝ) (i : Fin 4) : ℤ :=
  if plus i then ⌈δ/8 * R⌉₊ else -(⌈δ/8 * R⌉₊ : ℤ)

def refl (δ R : ℝ) (i : Fin 4) := axial (transverseAxis i) (2 * offset δ R i)
def heightAt (δ R : ℝ) (i : Fin 4) := height (transverseAxis i) (offset δ R i)
def width (T : ℝ) (N : ℕ) := 2 + N*T
def sites (T : ℝ) (N : ℕ) (R : ℝ) := cubicBox 3 ⌈width T N * R⌉₊
def targets (δ T : ℝ) (N : ℕ) (R : ℝ) (x : Pt) : Finset Pt :=
  ((sites T N R).filter fun z => 0 ≤ heightAt δ R (slot x) z).image
    (fun z => realPoint R (refl δ R (slot x) z))

structure Mesh (δ T : ℝ) (N : ℕ) (R : ℝ) : Prop where
  hd : 0 < δ
  hδ : δ < 3/16
  ht : 3/16 < T
  hr : 16 ≤ R
  fine : 1/R ≤ δ/16

namespace Mesh
variable {δ T R : ℝ} {N : ℕ} (H : Mesh δ T N R)
include H

theorem pos : 0 < R := by linarith [H.hr]
theorem wide : 2 ≤ width T N := by
  have ht : 0 ≤ T := by linarith [H.ht]
  exact le_add_of_nonneg_right (by positivity)

theorem off (i : Fin 4) :
    δ/8 * R ≤ |(offset δ R i : ℝ)| ∧ |(offset δ R i : ℝ)| ≤ 3*δ/16 * R := by
  have hh : 0 < δ/8 * R := mul_pos (by linarith [H.hd]) H.pos
  have h : |(offset δ R i : ℝ)| = (⌈δ/8 * R⌉₊ : ℝ) := by
    unfold offset
    split <;> simp
  rw [h]
  exact ⟨Nat.le_ceil _,by linarith [Nat.ceil_lt_add_one hh.le, (div_le_iff₀ H.pos).mp H.fine]⟩

theorem off_dir (i : Fin 4) : (0 < offset δ R i) ↔ plus i := by
  have hp : (0 : ℝ) < |(offset δ R i : ℝ)| :=
    (mul_pos (by linarith [H.hd] : 0 < δ/8) H.pos).trans_le (H.off i).1
  have hn : offset δ R i ≠ 0 := by intro h; simp [h] at hp
  unfold offset at hn ⊢
  split <;> simp_all

theorem in_front {x u : Pt} (ha : active δ T x) (hu : sqD u x ≤ (rho x/4)^2) :
    δ/8 * R ≤ (heightAt δ R (slot x) (lattice R u) : ℝ) := by
  let i := slot x
  let j := transverseAxis i
  have hc := abs_le.mp (near_coord hu j)
  have he := abs_le.mp (rounding H.pos u j)
  have hf : facing x i := Classical.choose_spec (has_face x)
  have hm := abs_le.mp (H.off i).2
  have hb := ha.1
  have hh := H.fine
  unfold facing at hf
  change _ ≤ (height j (offset δ R i) (lattice R u) : ℝ)
  unfold height
  simp only [H.off_dir]
  by_cases h : plus i
  · rw [if_pos h] at hf ⊢
    have e : (5*δ/16) ≤ realPoint R (lattice R u) j := by
      change 2/3 * rho x ≤ x j at hf
      linarith
    have h' := (le_div_iff₀ H.pos).mp e
    push_cast
    linarith
  · rw [if_neg h] at hf ⊢
    have e : realPoint R (lattice R u) j ≤ -(5*δ/16) := by
      change x j ≤ -(2/3 * rho x) at hf
      linarith
    have h' := (div_le_iff₀ H.pos).mp e
    push_cast
    linarith

theorem exterior {x u : Pt} (ha : active δ T x) (hu : sqD u x ≤ (rho x/4)^2)
    {z : Site} (hz : 0 ≤ heightAt δ R (slot x) z) :
    δ/8 ≤ D u (realPoint R (refl δ R (slot x) z)) := by
  let i := slot x
  let j := transverseAxis i
  have hc := abs_le.mp (near_coord hu j)
  have hf : facing x i := Classical.choose_spec (has_face x)
  have hm := abs_le.mp (H.off i).2
  have hb := ha.1
  unfold facing at hf
  change 0 ≤ height j (offset δ R i) z at hz
  unfold height at hz
  simp only [H.off_dir] at hz
  apply le_trans _ (D_coord _ _ j)
  change _ ≤ |u j - (((axial j (2 * offset δ R i) z j : ℤ) : ℝ) / R)|
  simp only [axial,if_true,Int.cast_sub,Int.cast_mul,Int.cast_ofNat]
  by_cases h : plus i
  · rw [if_pos h] at hf hz
    change 2/3 * rho x ≤ x j at hf
    have hv : (offset δ R i : ℝ) ≤ z j := by exact_mod_cast sub_nonneg.mp hz
    have hw : (2 * (offset δ R i : ℝ) - z j)/R ≤ 3*δ/16 :=
      (div_le_iff₀ H.pos).mpr (by linarith)
    exact le_trans (by linarith [H.hd]) (le_abs_self _)
  · rw [if_neg h] at hf hz
    change x j ≤ -(2/3 * rho x) at hf
    have hv : (z j : ℝ) ≤ offset δ R i := by exact_mod_cast sub_nonneg.mp hz
    have hw : -(3*δ/16) ≤ (2 * (offset δ R i : ℝ) - z j)/R :=
      (le_div_iff₀ H.pos).mpr (by linarith)
    exact le_trans (by linarith [H.hd]) (neg_le_abs _)

theorem poles {x : Pt} (ha : active δ T x) (y : Pt) (hy : y ∈ targets δ T N R x)
    (u : Pt) (hu : sqD u x ≤ (rho x/4)^2) : 0 < sqD u y := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
  exact Real.sqrt_pos.mp ((by linarith [H.hd] : 0 < δ/8).trans_le
    (H.exterior ha hu (mem_filter.mp hz).2))

end Mesh
end StrictIsing.Cubic.Quad
