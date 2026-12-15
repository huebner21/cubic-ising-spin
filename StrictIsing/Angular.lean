import StrictIsing.Mixture
import StrictIsing.Baire
import StrictIsing.DoubleGrid
import StrictIsing.Blowup

/-! A fixed-kernel angular estimate implies radiality of moving subcritical tangents.
No uniform error in the kernel is assumed. -/
noncomputable section
namespace StrictIsing.Cubic
open Filter Finset IsingModel.Ambient
open scoped Topology Classical

def AngularAt (x y : Punctured) (ε R : ℝ) (g : Site → ℝ) : Prop :=
  R^3 * |g (grid (R/2) x) - g (grid (R/2) y)| ≤ ε * massAt g ⌊R⌋₊

def FixedAngular : Prop :=
  ∀ g ∈ closure mixtures, ∀ (x y : Punctured), radius x = radius y →
    ∀ R : ℕ → ℝ, Tendsto R atTop atTop → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, AngularAt x y ε (R n) g

theorem angular_closed (x y : Punctured) (ε R : ℝ) :
    IsClosed {g | AngularAt x y ε R g} := by
  apply isClosed_le
  · exact continuous_const.mul (((continuous_apply (grid (R/2) x)).sub (continuous_apply (grid (R/2) y))).abs)
  · exact continuous_const.mul (continuous_finset_sum _ (fun i _ => continuous_apply i))

private theorem transfer_algebra {x y : Punctured} {ε R h t B : ℝ} {g u : Site → ℝ}
    (he : 0 < ε) (hr : 0 < R) (hh : 0 < h) (ht : 0 < t) (ht₁ : t ≤ 1)
    (bound : massAt g ⌊R⌋₊ ≤ B) (small : B ≤ t * (R^3 * h))
    (hu : massAt u ⌊R⌋₊ ≤ 8 * (R^3 * h))
    (hg : AngularAt x y ε R g)
    (hm : AngularAt x y ε R (fun z => (1-t)*g z + t*u z)) :
    |u (grid (R/2) x) / h - u (grid (R/2) y) / h| ≤ 10*ε := by
  let a := grid (R/2) x
  let b := grid (R/2) y
  let D := g a - g b
  let E := u a - u b
  have hp := sub_nonneg.mpr ht₁
  have h₁ : R^3 * |D| ≤ ε * (t * (R^3 * h)) :=
    le_trans hg (mul_le_mul_of_nonneg_left (bound.trans small) he.le)
  have h₂ : R^3 * |(1-t)*D+t*E| ≤ ε * ((1-t)*massAt g ⌊R⌋₊ + t*massAt u ⌊R⌋₊) := by
    unfold AngularAt massAt at hm
    rw [sum_add_distrib,← mul_sum,← mul_sum] at hm
    rw [show (1-t)*D+t*E = ((1-t)*g a + t*u a) - ((1-t)*g b + t*u b) by
      unfold D E; ring]
    exact hm
  have hg' : (1-t)*massAt g ⌊R⌋₊ ≤ t*(R^3*h) :=
    (mul_le_mul_of_nonneg_left (bound.trans small) hp).trans
      (mul_le_of_le_one_left (by positivity) (by linarith))
  have h₃ := h₂.trans (mul_le_mul_of_nonneg_left
    (add_le_add hg' (mul_le_mul_of_nonneg_left hu ht.le)) he.le)
  have tri := abs_sub ((1-t)*D + t*E) ((1-t)*D)
  rw [add_sub_cancel_left, abs_mul t, abs_of_pos ht, abs_mul (1-t), abs_of_nonneg hp] at tri
  have h₄ := mul_le_mul_of_nonneg_left
    (tri.trans (add_le_add le_rfl (mul_le_of_le_one_left (abs_nonneg D) (by linarith))))
    (by positivity : 0 ≤ R^3)
  rw [← sub_div,abs_div,abs_of_pos hh,div_le_iff₀ hh]
  change |E| ≤ _
  apply le_of_mul_le_mul_left _ (by positivity : 0 < t * R^3)
  linarith only [h₁,h₃,h₄]

theorem SpatialLimit.equal_radius (fixed : FixedAngular)
    {K R h : ℕ → ℝ} {f : Punctured → ℝ} (hf : SpatialLimit K R h f) (hn : ∃ x, 0 < f x)
    (x y : Punctured) (he : radius x = radius y) : f x = f y := by
  have H := hf.scales
  have pos := hf.eventually_pos hn
  have mem (n : ℕ) (hk : 0 < K n) : doubled (K n) ∈ mixtures :=
    subset_convexHull ℝ generators ⟨K n,hk,(H.1 n).2.1,rfl⟩
  have ne : mixtures.Nonempty := by
    obtain ⟨n,hk⟩ := pos.exists
    exact ⟨_,mem n hk⟩
  by_contra hne
  let ε := |f x - f y|/20
  have hp : 0 < ε := div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) (by norm_num)
  let A (n : ℕ) := {u | AngularAt x y ε (R n) u}
  obtain ⟨g,hg,t,ht,ht₁,tail⟩ := uniform_patch mixtures (convex_convexHull ℝ generators)
    ne (fun _ hu => (mixture_bounds hu).1) A (fun n => angular_closed x y ε (R n))
    (fun u hu => fixed u hu x y he R H.2.1 ε hp)
  obtain ⟨B,hB⟩ := (mixture_bounds hg).2
  have lim := ((hf.doubled_limit x).sub (hf.doubled_limit y)).abs
  have small : |f x - f y| ≤ 10*ε := by
    apply le_of_tendsto lim
    filter_upwards [tail,pos,scale_mass H,H.2.1.eventually (eventually_ge_atTop (2*B/t))]
      with n htail hk hb hr
    have Hsmall : B ≤ t * (R n ^ 3 * h n) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hb.1 ht.le)
      linarith [(div_le_iff₀ ht).mp hr]
    exact transfer_algebra hp (H.1 n).2.2.1 (H.1 n).2.2.2 ht ht₁ (hB _)
      Hsmall ((mass_doubled hk _).trans hb.2) (show AngularAt x y ε (R n) g from htail.1)
      (htail.2 _ (mem n hk))
  unfold ε at small hp
  linarith

theorem SpatialLimit.radial (fixed : FixedAngular)
    {K R h : ℕ → ℝ} {f : Punctured → ℝ} (hf : SpatialLimit K R h f) (hn : ∃ x, 0 < f x) :
    Radial f := by
  refine ⟨fun t => f (puncture (Real.sqrt t,0,0)),fun x => hf.equal_radius fixed hn x _ ?_⟩
  let r := radius x
  have hr : r ≠ 0 := (radius_pos x).ne'
  change r = radius (puncture (r,0,0))
  have hh : (![r,0,0] : Fin 3 → ℝ) ≠ 0 := fun h => hr (congrFun h 0)
  rw [puncture,dif_pos hh,radius,Fin.sum_univ_three]
  simp [Real.sqrt_sq (show 0 ≤ r from (radius_pos x).le)]

end StrictIsing.Cubic
