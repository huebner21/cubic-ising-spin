import StrictIsing.QuadDef
import StrictIsing.CompactHull

/-! A maximum principle and simultaneous positive finite cubature without integration. -/
noncomputable section
namespace StrictIsing.Cubic.Quad
open Filter Finset
open scoped Topology Classical

private theorem cont_sqD (a : Pt) : Continuous (fun x => sqD x a) := by
  unfold sqD
  exact continuous_finset_sum _ (fun i _ =>
    ((continuous_apply i).sub continuous_const).pow 2)

private theorem compact_ball (a : Pt) {r : ℝ} (hr : 0 < r) :
    IsCompact {x | sqD x a ≤ r^2} := by
  refine (isCompact_closedBall a r).of_isClosed_subset (isClosed_le (cont_sqD a) continuous_const) ?_
  intro x hx
  rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hr.le]
  intro i
  rw [Real.norm_eq_abs]
  exact le_of_sq_le_sq (by
    rw [sq_abs]
    exact (single_le_sum (f := fun j => (x j - a j)^2)
      (fun j _ => sq_nonneg _) (mem_univ i)).trans hx) hr.le

private theorem shift_near (x : Pt) (i : Fin 3) :
    Tendsto (fun t => shift x i t) (𝓝 (0 : ℝ)) (𝓝 x) := by
  apply tendsto_pi_nhds.mpr
  intro j
  by_cases h : j = i
  · subst j
    simpa [shift] using (tendsto_const_nhds (x := x i) (f := 𝓝 (0 : ℝ))).add
      (Filter.tendsto_id (α := ℝ) (x := 𝓝 0))
  · simp [shift,h]

private theorem curvature (x a : Pt) (i : Fin 3) (t : ℝ) :
    sqD (shift x i t) a + sqD (shift x i (-t)) a - 2*sqD x a = 2*t^2 := by
  unfold sqD
  rw [← sum_add_distrib, mul_sum, ← sum_sub_distrib, sum_eq_single i]
  · simp [shift]; ring
  · intro j _ hj
    simp [shift,hj]
    ring
  · simp

private theorem no_max {f : Pt → ℝ} {a x : Pt} {δ r : ℝ} (hd : 0 < δ)
    (hx : sqD x a < r^2) (ht : TraceZero f x)
    (hm : ∀ y, sqD y a ≤ r^2 → f y + δ*sqD y a ≤ f x + δ*sqD x a) : False := by
  have inside (i : Fin 3) : ∀ᶠ t in 𝓝 (0 : ℝ), sqD (shift x i t) a < r^2 :=
    (((cont_sqD a).tendsto x).comp (shift_near x i)).eventually (gt_mem_nhds hx)
  have both : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i ∈ (univ : Finset (Fin 3)),
      sqD (shift x i t) a < r^2 ∧ sqD (shift x i (-t)) a < r^2 := by
    refine (Filter.eventually_all_finset _).mpr fun i _ => (inside i).and ?_
    have hn : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_neg.tendsto (0 : ℝ))
    exact hn.eventually (inside i)
  have htrace : ∀ᶠ t in 𝓝[≠] (0 : ℝ), -6*δ < ∑ i, diff f x i t :=
    ht.eventually (lt_mem_nhds (by linarith : -6*δ < 0))
  obtain ⟨t,hgt,hmem,ht0⟩ :=
    (htrace.and ((both.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin)).exists
  have hne : t ≠ 0 := ht0
  apply hgt.not_ge
  calc
    _ ≤ ∑ _i : Fin 3, -(2*δ) := by
      apply sum_le_sum
      intro i hi
      obtain ⟨h₁,h₂⟩ := hmem i hi
      unfold diff
      apply (div_le_iff₀ (sq_pos_of_ne_zero hne)).mpr
      have hh := congrArg (fun z : ℝ => δ*z) (curvature x a i t)
      linarith only [hm _ h₁.le, hm _ h₂.le, hh]
    _ = _ := by simp; ring

/-- A trace-zero function bounded strictly by u on the boundary cannot
exceed u at the center. This scalar form suffices for strict separation. -/
theorem center_le (a : Pt) {r : ℝ} (hr : 0 < r) (f : Pt → ℝ)
    (hc : ContinuousOn f {x | sqD x a ≤ r^2})
    (ht : ∀ x, sqD x a < r^2 → TraceZero f x)
    (u : ℝ) (hu : ∀ x, sqD x a = r^2 → f x < u) : f a ≤ u := by
  by_contra! h
  let δ := (f a - u) / (r^2 + 1)
  have hd : 0 < δ := div_pos (sub_pos.mpr h) (by positivity)
  have he : δ * (r^2 + 1) = f a - u := div_mul_cancel₀ _ (by positivity)
  have hg : ContinuousOn (fun x => f x + δ * sqD x a) {x | sqD x a ≤ r^2} :=
    hc.add (continuous_const.mul (cont_sqD a)).continuousOn
  have haa : sqD a a = 0 := by simp [sqD]
  have ha : a ∈ {x | sqD x a ≤ r^2} := by
    change sqD a a ≤ r^2
    rw [haa]
    exact sq_nonneg r
  obtain ⟨x,hx,hm⟩ := (compact_ball a hr).exists_isMaxOn ⟨a,ha⟩ hg
  have hh : f a + δ * sqD a a ≤ f x + δ * sqD x a := hm ha
  have hb : sqD x a ≤ r^2 := hx
  rcases hb.eq_or_lt with heq | hlt
  · rw [haa, heq] at hh
    linarith only [hh, hu x heq, hd, he]
  · exact no_max hd hlt (ht _ hlt) (fun _ hy => hm hy)

variable {ι : Type} [Fintype ι]

omit [Fintype ι] in
/-- Passing the trace condition through a continuous linear functional. -/
private theorem trace_comp (f : Pt → ι → ℝ) (x : Pt)
    (ht : ∀ i, TraceZero (fun z => f z i) x) (L : StrongDual ℝ (ι → ℝ)) :
    TraceZero (fun z => L (f z)) x := by
  let D (t : ℝ) (j : Fin 3) : ι → ℝ := (t^2)⁻¹ •
    (f (shift x j t) + f (shift x j (-t)) - (2:ℝ) • f x)
  have he (t : ℝ) (i : ι) : (∑ j, D t j) i = ∑ j, diff (fun z => f z i) x j t := by
    rw [Finset.sum_apply]
    apply sum_congr rfl
    intro j _
    simp only [D, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul, diff,
      div_eq_mul_inv]
    ring
  have hh : Tendsto (fun t => ∑ j, D t j) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    intro i
    simp only [he, Pi.zero_apply]
    exact ht i
  have hl := (L.continuous.tendsto 0).comp hh
  rw [map_zero] at hl
  refine hl.congr' (Eventually.of_forall fun t => ?_)
  rw [Function.comp_apply, map_sum]
  apply sum_congr rfl
  intro j _
  simp only [D, map_smul, map_add, map_sub, smul_eq_mul, diff, div_eq_mul_inv]
  ring

/-- Weak maximum principle for every dual functional places the center
vector in the convex hull of its boundary values. -/
theorem center_mem (a : Pt) {r : ℝ} (hr : 0 < r) (f : Pt → ι → ℝ)
    (hc : ∀ i, ContinuousOn (fun x => f x i) {x | sqD x a ≤ r^2})
    (ht : ∀ i x, sqD x a < r^2 → TraceZero (fun z => f z i) x) :
    f a ∈ convexHull ℝ (f '' {x | sqD x a = r^2}) := by
  let S := {x | sqD x a = r^2}
  have hs : S ⊆ {x | sqD x a ≤ r^2} := fun _ h => le_of_eq h
  have hk : IsCompact S := (compact_ball a hr).of_isClosed_subset
    (isClosed_eq (cont_sqD a) continuous_const) hs
  have hfc : ContinuousOn f {x | sqD x a ≤ r^2} := continuousOn_pi.mpr hc
  have hi := compact_convex_hull (hk.image_of_continuousOn (hfc.mono hs))
  by_contra hn
  obtain ⟨L,u,hu,ha⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ _) hi.isClosed hn
  apply ha.not_ge
  refine center_le a hr (fun z => L (f z)) (L.continuous.comp_continuousOn hfc)
    (fun x hx => trace_comp f x (fun i => ht i x hx) L) u ?_
  intro x hx
  exact hu _ (subset_convexHull ℝ _ ⟨x,hx,rfl⟩)

omit [Fintype ι] in
private theorem law_of_mem {S : Set Pt} (f : Pt → ι → ℝ) (v : ι → ℝ)
    (hv : v ∈ convexHull ℝ (f '' S)) :
    ∃ q : Law, (∀ u ∈ q.s, u ∈ S) ∧ ∀ i, q.avg (fun x => f x i) = v i := by
  rw [Set.image_eq_range, convexHull_range_eq_exists_affineCombination] at hv
  obtain ⟨s,w,hw,hm,hv⟩ := hv
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hm] at hv
  let e : S ↪ Pt := ⟨Subtype.val, Subtype.val_injective⟩
  let W (x : Pt) := if h : x ∈ S then w ⟨x,h⟩ else 0
  have he (x : S) : W (e x) = w x := dif_pos x.property
  have hp : ∀ x ∈ s.map e, 0 ≤ W x := by
    intro x hx
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hx
    rw [he]; exact hw _ hu
  have hmass : ∑ x ∈ s.map e, W x = 1 := by
    rw [sum_map]; simp_rw [he]; exact hm
  refine ⟨⟨s.map e,W,hp,hmass⟩, ?_, ?_⟩
  · intro x hx
    obtain ⟨u,_,rfl⟩ := mem_map.mp hx
    exact u.property
  · intro i
    change (∑ x ∈ s.map e, W x * f x i) = v i
    rw [sum_map]
    simp_rw [he]
    have h := congrFun hv i
    rw [Finset.sum_apply] at h
    exact h

/-- A common positive finite quadrature for any finite list of trace-zero
tests at the center of the Euclidean ball. -/
theorem quadrature (a : Pt) {r : ℝ} (hr : 0 < r) (f : Pt → ι → ℝ)
    (hc : ∀ i, ContinuousOn (fun x => f x i) {x | sqD x a ≤ r^2})
    (ht : ∀ i x, sqD x a < r^2 → TraceZero (fun z => f z i) x) :
    ∃ q : Law, (∀ u ∈ q.s, sqD u a = r^2) ∧ ∀ i, q.avg (fun x => f x i) = f a i :=
  law_of_mem f (f a) (center_mem a hr f hc ht)

end StrictIsing.Cubic.Quad
