import StrictIsing.Stopping
import StrictIsing.Packet
import StrictIsing.PatchPlane

/-!
## A finite sufficient condition for the Newton input

A certificate is for one radius only. It has no asymptotic cancellation,
no requested cost, no spin estimates and no infinite sum. The remaining
construction problem is to supply such certificates with uniform constants.
-/
noncomputable section
namespace StrictIsing.Cubic
open Filter Finset Folding PatchPlane
open scoped Classical Topology

def transverseAxis (i : Fin 4) : Fin 3 := if i.val < 2 then 0 else 1

structure SphereData (δ T : ℝ) (N : ℕ) (d L R : ℝ) where
  tree : StoppedTree Quad.Pt δ T (3/16) N
  grid : Quad.Pt → Site
  root : Site
  inside : root ∈ core R
  away : ∀ i ∈ tree.s N, grid i ≠ -third R ∧ grid i ≠ 0 ∧ grid i ≠ third R ∧
    farRadius R (grid i) ≤ L
  high : ∀ i ∈ tree.s N, T ≤ tree.ρ i →
    ∃ j : Fin 3, j ≠ 2 ∧ T/2 ≤ |(grid i j : ℝ)| / R
  p : Fin 4 → Packet
  offset : Fin 4 → ℤ
  offsets : ∀ i, d * R ≤ |(offset i : ℝ)| ∧ |(offset i : ℝ)| ≤ L * R
  axialMirror : ∀ i, (p i).mirror = axial (transverseAxis i) (2 * offset i)
  side : ∀ i, ∀ x ∈ (p i).probe.U, 0 ≤ height (transverseAxis i) (offset i) x
  bounded : ∀ i, ∑ k ∈ (p i).labels, |(p i).coeff k| ≤ L
  apart : ∀ i, ∀ x ∈ (p i).probe.U, ∀ y ∈ (p i).probe.U,
    d ≤ separation x ((p i).mirror y) R ∧ separation x ((p i).mirror y) R ≤ L
  matchKernel : ∀ i, ∀ y ∈ (p i).probe.U, ∃ g : Quad.Pt → ℝ,
    (∑ k ∈ (p i).labels, (p i).coeff k * g k) = 0 ∧ ∀ k ∈ (p i).labels,
      |(separation ((p i).site k) ((p i).mirror y) R)⁻¹ - g k| ≤ L/R
  telescope : ∀ f : Site → ℝ, (∑ i, ∑ k ∈ (p i).labels, (p i).coeff k * f ((p i).site k)) =
    f root - ∑ k ∈ tree.s N, tree.w N k * f (grid k)

def SphereInput : Prop :=
  ∀ δ T : ℝ, 0 < δ → δ < 3/16 → 3/16 < T → ∀ N : ℕ, 0 < N →
    ∃ d L : ℝ, 0 < d ∧ d ≤ L ∧ 3 ≤ L ∧ ∀ᶠ R in atTop, Nonempty (SphereData δ T N d L R)

namespace SphereData
variable {δ T d L R : ℝ} {N : ℕ} (a : SphereData δ T N d L R)

def U := core R ∪ (a.tree.s N).image a.grid
def pos (x : Site) : ℝ := if x = a.root then 1 else 0
def neg (x : Site) : ℝ := a.tree.terminal a.grid x

theorem grid_mem (k : Quad.Pt) (hk : k ∈ a.tree.s N) : a.grid k ∈ a.U :=
  mem_union_right _ (mem_image_of_mem a.grid hk)

theorem signs (x : Site) : 0 ≤ a.pos x ∧ 0 ≤ a.neg x :=
  ⟨by unfold pos; split <;> norm_num,
    sum_nonneg fun k hk => a.tree.nonneg N le_rfl k (mem_filter.mp hk).1⟩

theorem identity (f : Site → ℝ) :
    (∑ i, (a.p i).probe.sum f) = (∑ x ∈ a.U, a.pos x * f x) - ∑ x ∈ a.U, a.neg x * f x := by
  simp_rw [Packet.push_sum]
  rw [a.telescope]
  congr 1
  · have h : a.root ∈ a.U := mem_union_left _ a.inside
    simp [pos, h]
  · symm
    refine Eq.trans ?_ (sum_fiberwise_of_maps_to a.grid_mem (fun k => a.tree.w N k * f (a.grid k)))
    refine sum_congr rfl fun x _ => ?_
    unfold neg StoppedTree.terminal
    rw [sum_mul]
    exact sum_congr rfl fun k hk => by rw [(mem_filter.mp hk).2]

theorem support (hr : 2 ≤ R) {x : Site} (hx : 0 < a.neg x) :
    x ≠ -third R ∧ x ≠ 0 ∧ x ≠ third R ∧ 1/2 ≤ farRadius R x ∧ farRadius R x ≤ L := by
  obtain ⟨k,hk⟩ := nonempty_of_sum_ne_zero hx.ne'
  obtain ⟨hs,he⟩ := mem_filter.mp hk
  subst x
  obtain ⟨u,v,w,h⟩ := a.away k hs
  exact ⟨u,v,w,StoppedTree.far_min hr _,h⟩

end SphereData

theorem newton_of_spheres (S : SphereInput) : NewtonInput := by
  intro R hR htop ε he
  obtain ⟨T,δ,N,hd,hdr,hrt,hn,h₁,h₂,h₃⟩ :=
    StoppedTree.parameters he (by norm_num : (0:ℝ) < 3/16)
  obtain ⟨d,L,hpos,hdl,hl,ha⟩ := S δ T hd hdr hrt N hn
  obtain ⟨M,hm⟩ := eventually_atTop.1 ha
  let s := fun n => max M (R n)
  let a := fun n => Classical.choice (hm (s n) (le_max_left _ _))
  have hs : ∀ᶠ n in atTop, s n = R n :=
    (htop.eventually (eventually_ge_atTop M)).mono fun _ h => max_eq_right h
  have large := htop.eventually (eventually_ge_atTop 2)
  have pl (i : Fin 4) := PatchPlane.geometry htop (p := fun n => ((a n).p i).probe)
    (j := transverseAxis i) (by unfold transverseAxis; split <;> decide)
    (m := fun n => (a n).offset i) hpos hdl
    (hs.mono fun n h => by rw [← h]; exact (a n).offsets i)
    (Eventually.of_forall fun n => (a n).axialMirror i)
    (Eventually.of_forall fun n => (a n).side i)
  refine ⟨⟨fun i n => ((a n).p i).probe, ?_, fun i => (pl i).1, fun n => (a n).U,
    fun n => (a n).pos, fun n => (a n).neg, ?_, ?_, ?_, ⟨L,hl,?_⟩, ?_,
    Eventually.of_forall fun n => (a n).identity⟩⟩
  · intro i
    refine Packet.sampled (p := fun n => (a n).p i) (hpos.trans_le hdl) hpos hdl
      (Eventually.of_forall fun n => (a n).bounded i) ?_ (htop.const_div_atTop L)
      (fun n => div_nonneg (hpos.le.trans hdl) (hR n).le) ?_ (pl i).2
    · filter_upwards [hs] with n h
      rw [← h]
      exact (a n).apart i
    · filter_upwards [hs] with n h
      rw [← h]
      exact (a n).matchKernel i
  · filter_upwards [hs] with n h
    rw [← h]
    exact subset_union_left
  · exact Eventually.of_forall fun n x _ => (a n).signs x
  · filter_upwards [hs] with n h
    rw [← h]
    simp [SphereData.pos, (a n).inside]
  · filter_upwards [hs,large] with n h hr
    rw [← h] at hr ⊢
    exact fun _ _ hx => (a n).support hr hx
  · filter_upwards [hs,large] with n h hr
    rw [← h] at hr ⊢
    exact (a n).tree.grid_cost hd (hdr.trans hrt) hn h₁ h₂ h₃ hr _ _
      (a n).grid_mem (a n).high

end StrictIsing.Cubic
