import StrictIsing.Charge
import StrictIsing.TerminalGrid
import StrictIsing.LocalStep

/-! Construction of all four signed probes on every sufficiently fine grid. -/
noncomputable section
namespace StrictIsing.Cubic
namespace Quad
open Finset IsingModel.Ambient PatchPlane
open scoped Classical

variable {δ T R : ℝ} {N : ℕ}

def makePacket (Q : Walk δ T (targets δ T N R)) (i : Fin 4) : Packet :=
  ⟨Q.support slot N i, lattice R, Q.charge slot N i, refl δ R i⟩

namespace Mesh
variable (H : Mesh δ T N R)
include H

theorem walk_exists : Nonempty (Walk δ T (targets δ T N R)) := by
  have E (x : Pt) (ha : active δ T x) :=
    local_step (H.hd.trans ha.1) _ (H.poles ha)
  refine ⟨⟨H.hd,H.hδ,H.ht,fun x => if ha : active δ T x then
    (Classical.choice (E x ha)).toLaw else Walk.stay x, ?_⟩⟩
  intro x ha
  exact ⟨_,dif_pos ha⟩

variable (Q : Walk δ T (targets δ T N R))

theorem patch {i : Fin 4} {x : Site} (hx : x ∈ (makePacket Q i).probe.U) :
    δ/8 * R ≤ (heightAt δ R i x : ℝ) ∧ (∀ j, |(x j : ℝ)| ≤ width T N * R) := by
  change x ∈ (Q.support slot N i).image (lattice R) at hx
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨hb,w,ha,hi,hw⟩ := Q.support_geometry slot N i hu
  exact ⟨hi ▸ H.in_front ha hw, H.scaled_bound hb⟩

theorem side {i : Fin 4} {x : Site} (hx : x ∈ (makePacket Q i).probe.U) :
    0 ≤ heightAt δ R i x := by
  have h : 0 ≤ (heightAt δ R i x : ℝ) :=
    (mul_pos (by linarith [H.hd] : 0 < δ/8) H.pos).le.trans (H.patch Q hx).1
  exact_mod_cast h

theorem band {i : Fin 4} {x y : Site} (hx : x ∈ (makePacket Q i).probe.U)
    (hy : y ∈ (makePacket Q i).probe.U) :
    δ/8 ≤ separation x (refl δ R i y) R ∧ separation x (refl δ R i y) R ≤ 8*width T N := by
  have hm := (H.off i).2.trans (mul_le_mul_of_nonneg_right
    (by linarith [H.wide,H.hδ] : 3*δ/16 ≤ width T N) H.pos.le)
  obtain ⟨hx₁,hx₂⟩ := H.patch Q hx
  obtain ⟨hy₁,hy₂⟩ := H.patch Q hy
  have hh := reflected_band H.pos (by linarith [H.wide] : 0 < width T N) hm
    (j := transverseAxis i) (x := x) (y := y) hx₁ hy₁ hx₂ hy₂
  exact ⟨le_trans (by linarith [H.hd]) hh.1,hh.2⟩

theorem match_kernel {i : Fin 4} {y : Site} (hy : y ∈ (makePacket Q i).probe.U) :
    (∑ u ∈ Q.support slot N i, Q.charge slot N i u * kernel (realPoint R (refl δ R i y)) u) = 0 ∧
      ∀ u ∈ Q.support slot N i,
        |(separation (lattice R u) (refl δ R i y) R)⁻¹ - kernel (realPoint R (refl δ R i y)) u| ≤
          (2/(δ/8)^2)/R := by
  constructor
  · apply Q.charge_kernel
    intro x _ he
    unfold targets
    rw [he]
    exact mem_image_of_mem _ (mem_filter.mpr ⟨box_mem (H.patch Q hy).2,H.side Q hy⟩)
  · intro u hu
    have hu' : lattice R u ∈ (makePacket Q i).probe.U := mem_image_of_mem (lattice R) hu
    refine kernel_round H.pos (by linarith [H.hd] : 0 < δ/8) (H.band Q hu' hy).1 ?_
    obtain ⟨_,x,ha,hi,hx⟩ := Q.support_geometry slot N i hu
    have he := H.side Q hy
    rw [← hi] at he ⊢
    exact H.exterior ha hx he

theorem certificate {L : ℝ} (hl : 8*width T N ≤ L) (hn : 2*(N:ℝ) ≤ L)
    (hk : 2/(δ/8)^2 ≤ L) : Nonempty (SphereData δ T N (δ/8) L R) := by
  obtain ⟨W⟩ := H.walk_exists
  refine ⟨⟨W.tree N, lattice R, lattice R start, H.inside, ?_, ?_, makePacket W,
    offset δ R, ?_, fun _ => rfl, fun _ _ hx => H.side W hx,
    fun i => (W.charge_variation slot N i).trans hn, ?_, ?_,
    fun f => W.charge_telescope slot N (fun x => f (lattice R x))⟩⟩
  · intro u hu
    obtain ⟨hu₀,_,hu₁⟩ := W.reach N u hu
    obtain ⟨a,b,c,h⟩ := H.away hu₀ hu₁
    exact ⟨a,b,c,h.trans hl⟩
  · intro u _ h
    exact H.high h
  · intro i
    exact ⟨(H.off i).1,(H.off i).2.trans (mul_le_mul_of_nonneg_right
      (by linarith [H.hδ,H.wide]) H.pos.le)⟩
  · intro i x hx y hy
    have h := H.band W hx hy
    exact ⟨h.1,h.2.trans hl⟩
  · intro i y hy
    have h := H.match_kernel W hy
    exact ⟨_,h.1,fun u hu => (h.2 u hu).trans (div_le_div_of_nonneg_right hk H.pos.le)⟩

end Mesh
end Quad

open Quad Filter

theorem sphere_free : SphereInput := by
  intro δ T hd hδ ht N _
  let L := max (8 * width T N) (max (2 * (N:ℝ)) (2/(δ/8)^2))
  have hl : 8*width T N ≤ L := le_max_left _ _
  have hn : 2 * (N:ℝ) ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have hk : 2/(δ/8)^2 ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  have hw : 2 ≤ width T N := le_add_of_nonneg_right
    (mul_nonneg (Nat.cast_nonneg _) (by linarith))
  refine ⟨δ/8,L,by linarith,by linarith,by linarith,?_⟩
  filter_upwards [eventually_ge_atTop (16:ℝ),eventually_ge_atTop (16/δ)] with R hr hr'
  have hf : 1/R ≤ δ/16 := by
    rw [div_le_div_iff₀ (by linarith : 0 < R) (by norm_num : (0:ℝ) < 16)]
    linarith [(div_le_iff₀ hd).mp hr']
  exact Mesh.certificate (show Mesh δ T N R from ⟨hd,hδ,ht,hr,hf⟩) hl hn hk

theorem newton_free : NewtonInput := newton_of_spheres sphere_free

end StrictIsing.Cubic
