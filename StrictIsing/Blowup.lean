import StrictIsing.Duality

/-! Any nonzero radial limit with decreasing r f(r) has a Coulomb blow-up.
Only compactness and dilation closure in position space are used. -/
noncomputable section
namespace StrictIsing.Cubic
open Filter Set
open scoped Topology Classical

def Radial (f : Punctured → ℝ) : Prop :=
  ∃ F : ℝ → ℝ, ∀ x : Punctured, f x = F (∑ i, x.val i ^ 2)

private theorem rescale_profile {f : Punctured → ℝ} {F : ℝ → ℝ}
    (rad : ∀ x : Punctured, f x = F (∑ i, x.val i ^ 2))
    (x : Punctured) {r : ℝ} (hr : 0 < r) :
    radius x * (r * f (stretch hr x)) = (r * radius x) * F ((r * radius x)^2) := by
  rw [rad, mul_pow, show radius x ^ 2 = ∑ i, x.val i ^ 2 from
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Finset.mul_sum]
  simp only [stretch, Pi.smul_apply, smul_eq_mul, mul_pow]
  ring

theorem radial_blowup (hc : IsCompact spatialFamily)
    {f : ContinuousMap Punctured ℝ} (hf : f ∈ spatialFamily) (hne : f ≠ 0)
    {F : ℝ → ℝ} (rad : ∀ x : Punctured, f x = F (∑ i, x.val i ^ 2))
    (mon : AntitoneOn (fun r : ℝ => r * F (r^2)) (Ioi 0)) :
    ∃ (g : ContinuousMap Punctured ℝ) (A : ℝ), g ∈ spatialFamily ∧ 0 < A ∧
      ∀ x : Punctured, g x = A / radius x := by
  haveI : LocallyCompactSpace Punctured :=
    (show IsOpen {x : Fin 3 → ℝ | x ≠ 0} from isOpen_ne_fun continuous_id continuous_const).locallyCompactSpace
  obtain ⟨K,R,h,hs⟩ := hf
  let t (n : ℕ) := 1/((n:ℝ)+1)
  have ht (n : ℕ) : 0 < t n := by unfold t; positivity
  have ht₀ : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let G (n : ℕ) : ContinuousMap Punctured ℝ :=
    ⟨fun x => t n * f (stretch (ht n) x),(hs.dilate (ht n)).continuous⟩
  have hG (n : ℕ) : G n ∈ spatialFamily := ⟨_,_,_,hs.dilate (ht n)⟩
  obtain ⟨g,hg,φ,hφ,hlim⟩ := hc.tendsto_subseq hG
  let P (r : ℝ) := r * F (r^2)
  have ev (x : Punctured) : Tendsto (fun n => P (t (φ n) * radius x)) atTop
      (𝓝 (radius x * g x)) := by
    have H := ((continuous_eval_const x).tendsto g).comp hlim
    refine (H.const_mul (radius x)).congr (fun n => ?_)
    exact rescale_profile rad x (ht (φ n))
  have top (x : Punctured) (r : ℝ) (hr : 0 < r) : P r ≤ radius x * g x := by
    apply ge_of_tendsto (ev x)
    have he := (ht₀.comp hφ.tendsto_atTop).mul_const (radius x)
    rw [zero_mul] at he
    filter_upwards [he.eventually (gt_mem_nhds hr)] with n hn
    exact mon (mul_pos (ht _) (radius_pos x)) hr (le_of_lt hn)
  have cmp (x y : Punctured) : radius y * g y ≤ radius x * g x :=
    le_of_tendsto (ev y) (Eventually.of_forall fun n =>
      top x _ (mul_pos (ht (φ n)) (radius_pos y)))
  obtain ⟨x,hx⟩ : ∃ x, 0 < f x := by
    by_contra! hbad
    exact hne (ContinuousMap.ext fun x => le_antisymm (hbad x) (hs.envelope x).1)
  refine ⟨g,radius x * g x,hg,?_,fun y => ?_⟩
  · have e := top x (radius x) (radius_pos x)
    unfold P at e
    rw [show radius x ^ 2 = ∑ i, x.val i ^ 2 from
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), ← rad] at e
    exact (mul_pos (radius_pos x) hx).trans_le e
  · rw [eq_div_iff (radius_pos y).ne',mul_comm]
    exact le_antisymm (cmp x y) (cmp y x)

end StrictIsing.Cubic
