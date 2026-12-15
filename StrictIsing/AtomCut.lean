import StrictIsing.Cut
import StrictIsing.Atoms
import StrictIsing.Cluster

/-!
## Exact support identities after exposing the interior

Fix the interior support, allow all exterior supports, and forbid
crossing edges. A source insertion on the exterior contributes its
ordinary exterior correlation. This identity follows first for cumulative
restrictions and then for exact interior supports by subset inversion.
-/

noncomputable section
namespace StrictIsing.Words
open StrictIsing.Cubic Finset
open scoped symmDiff Classical

def outsideRatio (N : ℕ) (k : ℝ) (C B : Finset Site) : ℝ :=
  restricted N k (outside (pool N) C) B /
    restricted N k (outside (pool N) C) ∅

variable {N : ℕ} {L : Pool} {A B C : Finset Site}

/-- Factor a source insertion on the entire exterior. No sign hypothesis
on either source moment is used. -/
theorem restricted_outside (k : ℝ)
    (ha : A ⊆ region N) (hb : B ⊆ region N) (hac : A ⊆ C) (hbc : Disjoint B C)
    (hl : L ⊆ inside (pool N) C) :
    restricted N k (L ∪ outside (pool N) C) (A ∆ B) =
      outsideRatio N k C B * restricted N k (L ∪ outside (pool N) C) A := by
  have hL : ∀ e ∈ L, ∀ x ∈ e, x ∈ C := fun _ h => (mem_filter.mp (hl h)).2
  have hR : ∀ e ∈ outside (pool N) C, ∀ x ∈ e, x ∉ C := fun _ h => (mem_filter.mp h).2
  have h₁ := restricted_cut k ha hb hac hbc hL hR
  have h₂ := restricted_cut k ha (empty_subset _) hac (disjoint_empty_left _) hL hR
  rw [show A ∆ ∅ = A from symmDiff_bot A] at h₂
  apply mul_right_cancel₀ (restricted_pos N k ∅).ne'
  rw [h₁, mul_assoc,h₂,outsideRatio]
  have hp := restricted_pos N k (outside (pool N) C)
  rw [mul_left_comm, div_mul_cancel₀ _ hp.ne']

/-- Decompose every subset of an interior-exterior union by intersection
with the two disjoint pools. -/
private theorem sum_split {P : Pool} (hl : L ⊆ inside P C) (F : Pool → ℝ) :
    (∑ T ∈ L.powerset, ∑ R ∈ (outside P C).powerset, F (T ∪ R)) =
      ∑ H ∈ (L ∪ outside P C).powerset, F H := by
  rw [← sum_product']
  apply Finset.sum_bij (fun t _ => t.1 ∪ t.2)
  · intro t ht
    obtain ⟨hl',hr⟩ := mem_product.mp ht
    exact mem_powerset.mpr (union_subset_union (mem_powerset.mp hl') (mem_powerset.mp hr))
  · intro t ht u hu he
    obtain ⟨htl,htr⟩ := mem_product.mp ht
    obtain ⟨hul,hur⟩ := mem_product.mp hu
    have ht₁ := (mem_powerset.mp htl).trans hl
    have ht₂ := mem_powerset.mp htr
    have hu₁ := (mem_powerset.mp hul).trans hl
    have hu₂ := mem_powerset.mp hur
    exact Prod.ext
      ((union_inter_inside ht₁ ht₂).symm.trans
        ((congrArg (· ∩ inside P C) he).trans (union_inter_inside hu₁ hu₂)))
      ((union_inter_outside ht₁ ht₂).symm.trans
        ((congrArg (· ∩ outside P C) he).trans (union_inter_outside hu₁ hu₂)))
  · intro H hH
    refine ⟨(H ∩ L, H ∩ outside P C), mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,
      mem_powerset.mpr inter_subset_right⟩, ?_⟩
    change H ∩ L ∪ H ∩ outside P C = H
    rw [← inter_union_distrib_left,inter_eq_left.mpr (mem_powerset.mp hH)]
  · intro t _
    rfl

private theorem atom_proportional (k : ℝ) {S T U V : Finset Site} {q : ℝ}
    (hl : L ⊆ inside (pool N) C)
    (he : ∀ H ⊆ inside (pool N) C,
      restricted N k (H ∪ outside (pool N) C) S * restricted N k (H ∪ outside (pool N) C) T =
        q * (restricted N k (H ∪ outside (pool N) C) U *
          restricted N k (H ∪ outside (pool N) C) V)) :
    (∑ R ∈ (outside (pool N) C).powerset, atom N k S T (L ∪ R)) =
      q * (∑ R ∈ (outside (pool N) C).powerset, atom N k U V (L ∪ R)) := by
  apply sub_unique (f := fun H => ∑ R ∈ (outside (pool N) C).powerset, atom N k S T (H ∪ R))
    (g := fun H => q * ∑ R ∈ (outside (pool N) C).powerset, atom N k U V (H ∪ R)) L
  intro H hH
  have h := hH.trans hl
  rw [← Finset.mul_sum, sum_split h, sum_split h, atom_sum, atom_sum]
  exact he H h

/-- One and two exterior insertions at a fixed exact interior support. -/
theorem atom_cut (k : ℝ)
    (ha : A ⊆ region N) (hb : B ⊆ region N) (hac : A ⊆ C) (hbc : Disjoint B C)
    (hl : L ⊆ inside (pool N) C) :
    (∑ R ∈ (outside (pool N) C).powerset, atom N k B A (L ∪ R)) =
        outsideRatio N k C B * (∑ R ∈ (outside (pool N) C).powerset, atom N k ∅ A (L ∪ R)) ∧
    (∑ R ∈ (outside (pool N) C).powerset, atom N k B (A ∆ B) (L ∪ R)) =
        (outsideRatio N k C B)^2 * (∑ R ∈ (outside (pool N) C).powerset, atom N k ∅ A (L ∪ R)) := by
  have once (H : Pool) (hh : H ⊆ inside (pool N) C) :
      restricted N k (H ∪ outside (pool N) C) B =
        outsideRatio N k C B * restricted N k (H ∪ outside (pool N) C) ∅ := by
    have he := restricted_outside k (empty_subset _) hb (empty_subset _) hbc hh
    rwa [show ∅ ∆ B = B from bot_symmDiff B] at he
  constructor
  · apply atom_proportional k hl
    intro H hh
    rw [once H hh, mul_assoc]
  · apply atom_proportional k hl
    intro H hh
    rw [once H hh, restricted_outside k ha hb hac hbc hh]
    ring

end StrictIsing.Words
