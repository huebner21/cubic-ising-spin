import StrictIsing.Model
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
## A common tail of closed conditions on a convex family of kernels

Baire category supplies a relatively open patch in the closure on which
the entire tail works. Choose its center in the original family by density.
Compactness of the product cube then gives one positive interpolation
parameter that works for every direction, including moving directions.
-/

namespace StrictIsing.Cubic
open Filter Set TopologicalSpace
open scoped Topology

private theorem patch_tail (S : Set (Site → ℝ)) (sn : S.Nonempty)
    (A : ℕ → Set (Site → ℝ)) (closed : ∀ n, IsClosed (A n))
    (all : ∀ g ∈ closure S, ∀ᶠ n in atTop, g ∈ A n) :
    ∃ U : Set (Site → ℝ), IsOpen U ∧ (U ∩ S).Nonempty ∧
      ∀ᶠ n in atTop, ∀ g ∈ S, g ∈ U → g ∈ A n := by
  let C := closure S
  letI : Nonempty C := ⟨⟨sn.choose, subset_closure sn.choose_spec⟩⟩
  letI : IsCompletelyMetrizableSpace C := isClosed_closure.isCompletelyMetrizableSpace
  let B (N : ℕ) : Set C := ⋂ n ≥ N, (Subtype.val : C → Site → ℝ) ⁻¹' A n
  have hc (N : ℕ) : IsClosed (B N) :=
    isClosed_iInter fun n => isClosed_iInter fun _ =>
      (closed n).preimage continuous_subtype_val
  have hu : ⋃ N, B N = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨N,hN⟩ := eventually_atTop.1 (all x.val x.property)
    exact mem_iUnion.mpr ⟨N,mem_iInter.mpr fun n => mem_iInter.mpr fun hn => hN n hn⟩
  obtain ⟨N,x,hx⟩ := nonempty_interior_of_iUnion_of_closed hc hu
  obtain ⟨U,hU,he⟩ := isOpen_induced_iff.mp
    (show IsOpen (interior (B N)) from isOpen_interior)
  rw [← he] at hx
  refine ⟨U, hU, mem_closure_iff.mp x.property U hU hx, ?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  intro g hg hu
  let z : C := ⟨g, subset_closure hg⟩
  have hz : z ∈ interior (B N) := by rw [← he]; exact hu
  have hb : z ∈ B N := interior_subset hz
  exact mem_iInter.mp (mem_iInter.mp hb n) hn

private theorem patch_segment (U : Set (Site → ℝ)) (hU : IsOpen U)
    (g : Site → ℝ) (hg : g ∈ U) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ ∀ u : Site → ℝ, (∀ x, u x ∈ Icc (0:ℝ) 1) →
      (fun x => (1-t) * g x + t * u x) ∈ U := by
  let B : Set (Site → ℝ) := univ.pi (fun _ => Icc (0:ℝ) 1)
  have hc : IsCompact B := isCompact_univ_pi fun _ => isCompact_Icc
  let L (p : ℝ × (Site → ℝ)) (x : Site) := (1-p.1) * g x + p.1 * p.2 x
  have hL : Continuous L := by
    apply continuous_pi
    intro x
    exact ((continuous_const.sub continuous_fst).mul continuous_const).add
      (continuous_fst.mul ((continuous_apply x).comp continuous_snd))
  have hs : ({0} : Set ℝ) ×ˢ B ⊆ L ⁻¹' U := by
    rintro ⟨t,u⟩ ⟨ht,_⟩
    change t = 0 at ht
    subst t
    simpa [L] using hg
  obtain ⟨V,W,hV,_,h₀,hB,hVW⟩ :=
    generalized_tube_lemma isCompact_singleton hc (hU.preimage hL) hs
  have hv : V ∈ 𝓝[>] (0:ℝ) :=
    mem_nhdsWithin_of_mem_nhds (hV.mem_nhds (h₀ rfl))
  obtain ⟨t,ht,ht'⟩ := Filter.nonempty_of_mem
    (inter_mem hv (Ioc_mem_nhdsGT (by norm_num : (0:ℝ) < 1)))
  refine ⟨t,ht'.1,ht'.2,fun u hu => ?_⟩
  exact hVW (show (t,u) ∈ V ×ˢ W from ⟨ht,hB (fun x _ => hu x)⟩)

/-- Eventual membership for each fixed kernel implies simultaneous membership
for one kernel and all its interpolates with a common positive weight. -/
theorem uniform_patch (S : Set (Site → ℝ)) (cv : Convex ℝ S) (sn : S.Nonempty)
    (sb : ∀ g ∈ S, ∀ x, g x ∈ Set.Icc (0:ℝ) 1) (A : ℕ → Set (Site → ℝ))
    (closed : ∀ n, IsClosed (A n)) (all : ∀ g ∈ closure S, ∀ᶠ n in atTop, g ∈ A n) :
    ∃ g ∈ S, ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ ∀ᶠ n in atTop, g ∈ A n ∧
      ∀ u ∈ S, (fun x => (1-t)*g x + t*u x) ∈ A n := by
  obtain ⟨U,hU,⟨g,hg,hgS⟩,hN⟩ := patch_tail S sn A closed all
  obtain ⟨t,ht,ht',hseg⟩ := patch_segment U hU g hg
  refine ⟨g,hgS,t,ht,ht',?_⟩
  filter_upwards [hN] with n hn
  refine ⟨hn g hgS hg, fun u hu => hn _ ?_ (hseg u (sb u hu))⟩
  exact cv hgS hu (sub_nonneg.mpr ht') ht.le (sub_add_cancel _ _)

end StrictIsing.Cubic
