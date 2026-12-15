import StrictIsing.Spatial
import StrictIsing.Reflect
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
## Two transverse layers in any radial spatial limit

The probe collects coincident sites before reflection. Longitudinal
coordinates are rounded up by one after taking floors to keep them strictly
off the mirror, including at the first scale. Local uniform convergence
then applies to the actual rescaled reflected displacements.
-/

noncomputable section
namespace StrictIsing.Cubic
open Filter Finset IsingModel IsingModel.Ambient
open scoped symmDiff Classical Topology

namespace Transverse

private def flip (x : Site) : Site := fun j => if j = 0 then -x j else x j

private theorem gram {p : Probe} (hm : p.mirror = flip)
    (hs : ∀ x ∈ p.U, 0 < x 0) {k : ℝ} (hk : 0 ≤ k) : 0 ≤ p.single k := by
  rcases hk.eq_or_lt with he | hp
  · subst k
    unfold Probe.single
    refine Finset.sum_nonneg fun x hx => Finset.sum_nonneg fun y hy => ?_
    have hne : x ≠ p.mirror y := by
      intro he
      have hz := congrFun he 0
      rw [hm] at hz
      change x 0 = -y 0 at hz
      have hx' := hs x hx
      have hy' := hs y hy
      omega
    have hn : (({x} : Finset Site) ∆ {p.mirror y}).Nonempty := ⟨x, by simp [symmDiff,hne]⟩
    have hz : pair 0 x (p.mirror y) = 0 :=
      correlationInfinite_beta_zero_vanish (latticeGraph 3) (cubicExhaustion 3) 1 0 _ hn
    rw [hz,mul_zero]
  · have hm' : ∀ x j, p.mirror x j = if j = 0 then 2 * 0 - x j else x j := by
      simp [hm,flip]
    exact (p.schwarz_axis hp 0 0 0 0 0 hm'
      (Or.inl ⟨fun x hx => (hs x hx).le,le_rfl,le_rfl,le_rfl⟩)).1

private def entry (k h : ℝ) (x y : Site) := pair k x (flip y) / h

private theorem two_layers {ι : Type*} (s : Finset ι) (x y : ι → Site) (w : ι → ℝ)
    (hx : ∀ i, 0 < x i 0) (hy : ∀ i, 0 < y i 0) {k h : ℝ} (hk : 0 ≤ k) (hh : 0 < h) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, w i * w j *
      (entry k h (x i) (x j) - entry k h (x i) (y j) -
       entry k h (y i) (x j) + entry k h (y i) (y j)) := by
  let U := s.image x ∪ s.image y
  let δ (v z : Site) : ℝ := if v = z then 1 else 0
  let W (z : Site) := ∑ i ∈ s, w i * (δ (x i) z - δ (y i) z)
  let p : Probe := ⟨U, W, flip⟩
  have hp : ∀ z ∈ p.U, 0 < z 0 := by
    intro z hz
    rcases Finset.mem_union.mp hz with h | h <;>
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    · exact hx i
    · exact hy i
  have hv (v : Site) (hv : v ∈ U) (f : Site → ℝ) : ∑ z ∈ U, δ v z * f z = f v := by
    simp [δ, ite_mul, hv]
  have total (f : Site → ℝ) :
      ∑ z ∈ U, W z * f z = ∑ i ∈ s, w i * (f (x i) - f (y i)) := by
    simp only [W, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [mul_assoc, ← Finset.mul_sum, sub_mul, Finset.sum_sub_distrib]
    rw [hv (x i) (Finset.mem_union_left _ (Finset.mem_image_of_mem x hi)),
      hv (y i) (Finset.mem_union_right _ (Finset.mem_image_of_mem y hi))]
  let row (z : Site) := ∑ v ∈ U, W v * entry k h z v
  have he : p.single k / h = ∑ z ∈ U, W z * row z := by
    simp only [Probe.single,p,entry,row,Finset.mul_sum,Finset.sum_div,mul_assoc,mul_div_assoc]
  have hr (z : Site) : row z = ∑ i ∈ s, w i *
      (entry k h z (x i) - entry k h z (y i)) := total (entry k h z)
  have hn := div_nonneg (gram (p := p) rfl hp hk) hh.le
  rw [he, total] at hn
  apply hn.trans
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro i _
  rw [hr,hr,← Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring


private theorem floor_limit {R : ℕ → ℝ} (ht : Tendsto R atTop atTop)
    (hr : ∀ n, 0 < R n) (x : ℝ) :
    Tendsto (fun n => (⌊x * R n⌋ : ℝ) / R n) atTop (𝓝 x) := by
  have h : Tendsto (fun n => x - (R n)⁻¹) atTop (𝓝 (x - 0)) :=
    tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp ht)
  rw [sub_zero] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds
  · intro n
    rw [le_div_iff₀ (hr n), sub_mul, inv_mul_cancel₀ (hr n).ne']
    linarith [Int.lt_floor_add_one (x * R n)]
  · intro n
    exact (div_le_iff₀ (hr n)).mpr (Int.floor_le _)

private def site (R a : ℝ) (u : ℝ × ℝ) : Site :=
  ![⌊(a/2) * R⌋ + 1, ⌊u.1 * R⌋, ⌊u.2 * R⌋]

private theorem site_pos {R a : ℝ} (hr : 0 < R) (ha : 0 < a) (u : ℝ × ℝ) :
    0 < site R a u 0 := by
  change 0 < ⌊(a/2) * R⌋ + 1
  have : 0 ≤ ⌊(a/2) * R⌋ := Int.floor_nonneg.mpr (by positivity)
  omega

private def displacement (R a c : ℝ) (u v : ℝ × ℝ) : Fin 3 → ℝ :=
  fun i => (((site R a u - flip (site R c v)) i : ℤ) : ℝ) / R

private def point (a c : ℝ) (u v : ℝ × ℝ) : Fin 3 → ℝ :=
  ![(a+c)/2, u.1 - v.1, u.2 - v.2]

private theorem displacement_limit {R : ℕ → ℝ} (ht : Tendsto R atTop atTop)
    (hr : ∀ n, 0 < R n) (a c : ℝ) (u v : ℝ × ℝ) :
    Tendsto (fun n => displacement (R n) a c u v) atTop (𝓝 (point a c u v)) := by
  have hl (b : ℝ) : Tendsto (fun n => ((⌊b/2 * R n⌋ + 1 : ℤ) : ℝ) / R n)
      atTop (𝓝 (b/2)) := by
    simpa only [add_zero, Int.cast_add, Int.cast_one, add_div, one_div, Function.comp_apply]
      using (floor_limit ht hr (b/2)).add (tendsto_inv_atTop_zero.comp ht)
  apply tendsto_pi_nhds.mpr
  intro i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hi with rfl | rfl | rfl
  · change Tendsto (fun n =>
      (((⌊a/2*R n⌋ + 1) - -(⌊c/2*R n⌋ + 1) : ℤ) : ℝ) / R n) atTop (𝓝 ((a+c)/2))
    simp only [sub_neg_eq_add, Int.cast_add, add_div]
    simpa only [Int.cast_add, add_div] using (hl a).add (hl c)
  · change Tendsto (fun n =>
      ((⌊u.1*R n⌋ - ⌊v.1*R n⌋ : ℤ) : ℝ) / R n) atTop (𝓝 (u.1 - v.1))
    simp only [Int.cast_sub, sub_div]
    exact (floor_limit ht hr u.1).sub (floor_limit ht hr v.1)
  · change Tendsto (fun n =>
      ((⌊u.2*R n⌋ - ⌊v.2*R n⌋ : ℤ) : ℝ) / R n) atTop (𝓝 (u.2 - v.2))
    simp only [Int.cast_sub, sub_div]
    exact (floor_limit ht hr u.2).sub (floor_limit ht hr v.2)


private theorem entry_limit {K R h : ℕ → ℝ} {f : Punctured → ℝ} {F : ℝ → ℝ}
    (st : ∀ k : ℝ, 0 ≤ k → ∀ z y, pair k z y = pair k 0 (y-z))
    (hf : SpatialLimit K R h f) (rad : ∀ x : Punctured, f x = F (∑ i, (x.val i)^2))
    {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (u v : ℝ × ℝ) :
    Tendsto (fun n => entry (K n) (h n) (site (R n) a u) (site (R n) c v)) atTop
      (𝓝 (F (((a+c)/2)^2 + (u.1-v.1)^2 + (u.2-v.2)^2))) := by
  have hr (n : ℕ) := (hf.scales.1 n).2.2.1
  have hne (n : ℕ) : displacement (R n) a c u v ≠ 0 := by
    intro he
    have hz := congrFun he 0
    have hpos : 0 < site (R n) a u 0 - flip (site (R n) c v) 0 := by
      change 0 < site (R n) a u 0 - -(site (R n) c v 0)
      rw [sub_neg_eq_add]
      exact add_pos (site_pos (hr n) ha u) (site_pos (hr n) hc v)
    have hpos' : 0 < displacement (R n) a c u v 0 :=
      div_pos (Int.cast_pos.mpr hpos) (hr n)
    exact hpos'.ne hz.symm
  have hn : point a c u v ≠ 0 := by
    intro he
    have hz : (a+c)/2 = 0 := congrFun he 0
    linarith
  let d (n : ℕ) : Punctured := ⟨_, hne n⟩
  let q : Punctured := ⟨_, hn⟩
  have hd : Tendsto d atTop (𝓝 q) := tendsto_subtype_rng.mpr
    (displacement_limit hf.scales.2.1 hr a c u v)
  have he : f q = F (((a+c)/2)^2 + (u.1-v.1)^2 + (u.2-v.2)^2) := by
    rw [rad, Fin.sum_univ_three]
    rfl
  have ht := hf.convergence.tendsto_comp hf.continuous.continuousAt hd
  rw [he] at ht
  apply ht.congr'
  filter_upwards with n
  have hg : grid (R n) (d n) = site (R n) a u - flip (site (R n) c v) := by
    ext i
    change ⌊R n * ((((site (R n) a u - flip (site (R n) c v)) i : ℤ) : ℝ) / R n)⌋ = _
    rw [mul_div_cancel₀ _ (hr n).ne', Int.floor_intCast]
  have sym (x y : Site) : pair (K n) x y = pair (K n) y x := by
    unfold pair
    rw [symmDiff_comm]
  unfold sample entry
  rw [hg, sym (site (R n) a u), st _ (hf.scales.1 n).1 (flip _) _]

end Transverse

open Transverse

/-- Reflection positivity for two transverse layers with opposite weights.
No smoothness of the radial profile, nor distinctness of the marks,
is assumed. The profile argument is squared Euclidean distance. -/
theorem SpatialLimit.transverse {ι : Type*} {K R h : ℕ → ℝ} {f : Punctured → ℝ}
    {F : ℝ → ℝ} (st : ∀ k : ℝ, 0 ≤ k → ∀ z y, pair k z y = pair k 0 (y-z))
    (hf : SpatialLimit K R h f) (rad : ∀ x : Punctured, f x = F (∑ i, (x.val i)^2))
    (a c : ℝ) (ha : 0 < a) (hc : 0 < c) (s : Finset ι) (u : ι → ℝ × ℝ) (w : ι → ℝ) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, w i * w j *
      (F (a^2 + ((u i).1-(u j).1)^2 + ((u i).2-(u j).2)^2) -
       2 * F (((a+c)/2)^2 + ((u i).1-(u j).1)^2 + ((u i).2-(u j).2)^2) +
       F (c^2 + ((u i).1-(u j).1)^2 + ((u i).2-(u j).2)^2)) := by
  let G (n : ℕ) (b d : ℝ) (i j : ι) :=
    entry (K n) (h n) (site (R n) b (u i)) (site (R n) d (u j))
  let H (b : ℝ) (i j : ι) := F (b^2 + ((u i).1-(u j).1)^2 + ((u i).2-(u j).2)^2)
  have he (i j : ι) : Tendsto (fun n => w i * w j *
      (G n a a i j - G n a c i j - G n c a i j + G n c c i j)) atTop
      (𝓝 (w i * w j * (H a i j - 2 * H ((a+c)/2) i j + H c i j))) := by
    have hl {b d : ℝ} (hb : 0 < b) (hd : 0 < d) :
        Tendsto (fun n => G n b d i j) atTop (𝓝 (H ((b+d)/2) i j)) :=
      entry_limit st hf rad hb hd (u i) (u j)
    have ht := (((hl ha ha).sub (hl ha hc)).sub (hl hc ha)).add (hl hc hc)
    rw [show (a+a)/2 = a by ring, show (c+c)/2 = c by ring, add_comm c a,
      show H a i j - H ((a+c)/2) i j - H ((a+c)/2) i j =
        H a i j - 2 * H ((a+c)/2) i j by ring] at ht
    exact ht.const_mul (w i * w j)
  apply ge_of_tendsto (tendsto_finset_sum s (fun i _ =>
    tendsto_finset_sum s (fun j _ => he i j)))
  filter_upwards with n
  have hn := hf.scales.1 n
  exact two_layers s (fun i => site (R n) a (u i)) (fun i => site (R n) c (u i)) w
    (fun i => site_pos hn.2.2.1 ha (u i)) (fun i => site_pos hn.2.2.1 hc (u i)) hn.1 hn.2.2.2

end StrictIsing.Cubic
