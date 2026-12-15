import StrictIsing.Spectral
import Mathlib.Topology.MetricSpace.Equicontinuity

/-!
# Compactness in the topology of pointwise convergence off zero

Pointwise bounds place the profiles in a compact product of intervals.
On an equicontinuous family over a separable domain, testing a sequence
on a countable dense subset suffices. Thus sequential closure suffices
even though the ambient product has uncountably many factors.

The index type need not be topological. We pass to the range of the
profiles, prove joint continuity of evaluation there, and take one
representative for each profile to apply spectral rigidity.
-/

namespace StrictIsing

open Filter Set TopologicalSpace
open scoped Topology
noncomputable section

section Extraction

variable {X ι : Type*} {P : ι → X → ℝ}

/-- Tychonoff's theorem supplies a compact enclosure even if no common
bound over the whole frequency domain is known. -/
theorem profile_closure_compact (hb : ∀ x, ∃ B, ∀ i, |P i x| ≤ B) :
    IsCompact (closure (range P)) := by
  choose B hB using hb
  have hbox : IsCompact {g : X → ℝ | ∀ x, g x ∈ Icc (-B x) (B x)} :=
    isCompact_pi_infinite (s := fun x => Icc (-B x) (B x)) (fun _ => isCompact_Icc)
  apply hbox.closure_of_subset
  rintro _ ⟨i, rfl⟩ x
  exact abs_le.mp (hB x i)

variable [TopologicalSpace X] [SeparableSpace X] [Nonempty X]

/-- Every adherent profile is a sequential limit. We use a countable
dense set of probes and then extend convergence by equicontinuity. -/
theorem profile_approximation (he : Equicontinuous P) {g : X → ℝ}
    (hg : g ∈ closure (range P)) :
    ∃ u : ℕ → ι, ∀ x, Tendsto (fun n => P (u n) x) atTop (𝓝 (g x)) := by
  obtain ⟨d, hd⟩ := exists_dense_seq X
  let probe : (X → ℝ) → ℕ → ℝ := fun f n => f (d n)
  have hc : Continuous probe := continuous_pi fun n => continuous_apply (d n)
  have hg' : probe g ∈ closure (range (probe ∘ P)) := by
    apply hc.closure_preimage_subset
    exact closure_mono (s := range P) (by rintro _ ⟨i, rfl⟩; exact mem_range_self i) hg
  obtain ⟨s, hs, hlim⟩ := mem_closure_iff_seq_limit.mp hg'
  choose u hu using hs
  have hgc := (equicontinuous_iff_range.mp he).closure.continuous_of_mem hg
  refine ⟨u, fun x => hd.induction_on x ((he.comp u).isClosed_setOf_tendsto hgc) ?_⟩
  intro k
  have heq : (fun n => P (u n) (d k)) = fun n => s n k := by
    funext n
    exact congrFun (hu n) k
  rw [heq]
  exact tendsto_pi_nhds.mp hlim k

/-- Only closure under pointwise limits of sequences is needed. -/
theorem profile_compact (hb : ∀ x, ∃ B, ∀ i, |P i x| ≤ B)
    (he : Equicontinuous P)
    (hcl : ∀ (u : ℕ → ι) (g : X → ℝ),
      (∀ x, Tendsto (fun n => P (u n) x) atTop (𝓝 (g x))) → ∃ j, P j = g) :
    IsCompact (range P) := by
  have hclosed : IsClosed (range P) := by
    apply closure_subset_iff_isClosed.mp
    intro g hg
    obtain ⟨u, hu⟩ := profile_approximation he hg
    exact hcl u g hu
  simpa only [hclosed.closure_eq] using profile_closure_compact hb

/-- A subsequence converging at every point exists without requiring
sequential closure. The limit is a continuous point of the closure. -/
theorem profile_extract (hb : ∀ x, ∃ B, ∀ i, |P i x| ≤ B)
    (he : Equicontinuous P) (u : ℕ → ι) :
    ∃ g : X → ℝ, Continuous g ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ x, Tendsto (fun n => P (u (φ n)) x) atTop (𝓝 (g x)) := by
  obtain ⟨d, hd⟩ := exists_dense_seq X
  let probe : (X → ℝ) → ℕ → ℝ := fun f n => f (d n)
  have hc : Continuous probe := continuous_pi fun n => continuous_apply (d n)
  have hm (n : ℕ) : probe (P (u n)) ∈ probe '' closure (range P) :=
    ⟨P (u n), subset_closure (mem_range_self _), rfl⟩
  obtain ⟨_, ⟨g, hg, rfl⟩, φ, hφ, hlim⟩ :=
    ((profile_closure_compact hb).image hc).tendsto_subseq hm
  have hgc := (equicontinuous_iff_range.mp he).closure.continuous_of_mem hg
  refine ⟨g, hgc, φ, hφ, fun x =>
    hd.induction_on x ((he.comp (u ∘ φ)).isClosed_setOf_tendsto hgc) ?_⟩
  intro k
  exact tendsto_pi_nhds.mp hlim k

end Extraction

/-- For an equicontinuous sequence, convergence at every point improves
to local uniform convergence. -/
theorem profile_locally_uniform {X : Type*} [TopologicalSpace X]
    {P : ℕ → X → ℝ} {g : X → ℝ} (he : Equicontinuous P)
    (hlim : ∀ x, Tendsto (fun n => P n x) atTop (𝓝 (g x))) :
    TendstoLocallyUniformly P g atTop := by
  have hc : Continuous g := (tendsto_pi_nhds.mpr hlim).continuous_of_equicontinuous he
  rw [Metric.tendstoLocallyUniformly_iff]
  intro ε hε x
  have hε' : 0 < ε/3 := by positivity
  have hg := Metric.tendsto_nhds.mp (hc.tendsto x) (ε/3) hε'
  have hu := Metric.equicontinuousAt_iff_right.mp (he x) (ε/3) hε'
  refine ⟨{y | dist (g y) (g x) < ε/3 ∧ ∀ n, dist (P n x) (P n y) < ε/3}, hg.and hu, ?_⟩
  filter_upwards [Metric.tendsto_nhds.mp (hlim x) (ε/3) hε'] with n hn
  rintro y ⟨hy, hy'⟩
  rw [dist_comm] at hn
  exact (dist_triangle (g y) (g x) (P n y)).trans_lt
    (by linarith [hy' n, dist_triangle (g x) (P n x) (P n y)])

/-- The sequential closure condition may equivalently be checked only
when convergence is uniform on every compact subset of the domain. -/
theorem profile_closed_of_compact_convergence {X ι : Type*} [TopologicalSpace X]
    {P : ι → X → ℝ} (he : Equicontinuous P)
    (hcl : ∀ (u : ℕ → ι) (g : X → ℝ), Continuous g →
      (∀ K : Set X, IsCompact K → TendstoUniformlyOn (P ∘ u) g atTop K) → ∃ j, P j = g)
    (u : ℕ → ι) (g : X → ℝ) (hlim : ∀ x, Tendsto (fun n => P (u n) x) atTop (𝓝 (g x))) :
    ∃ j, P j = g := by
  have hp : Tendsto (P ∘ u) atTop (𝓝 g) := tendsto_pi_nhds.mpr hlim
  have hu := profile_locally_uniform (he.comp u) hlim
  apply hcl u g (hp.continuous_of_equicontinuous (he.comp u))
  intro K hK
  exact (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp
    hu.tendstoLocallyUniformlyOn

/-- Evaluation on an equicontinuous family is jointly continuous for
the subspace topology inherited from the product of point values. -/
theorem continuous_profile_eval {X : Type*} [TopologicalSpace X] {A : Set (X → ℝ)}
    (he : A.Equicontinuous) :
    Continuous (fun p : A × X => p.1.val p.2) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨f, x⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hε' := half_pos hε
  have hpoint : Continuous (fun p : A × X => p.1.val x) :=
    (continuous_apply x).comp (continuous_subtype_val.comp continuous_fst)
  have heval := Metric.tendsto_nhds.mp (hpoint.tendsto (f, x)) (ε/2) hε'
  have hequi := (continuous_snd.tendsto (f, x)).eventually
    (Metric.equicontinuousAt_iff_right.mp (he x) (ε/2) hε')
  filter_upwards [heval, hequi] with p hp hpx
  have hmove : dist (p.1.val p.2) (p.1.val x) < ε/2 := by
    rw [dist_comm]
    exact hpx p.1
  exact (dist_triangle _ (p.1.val x) _).trans_lt
    (by simpa only [add_halves] using add_lt_add hmove hp)

/-- Frequencies in punctured Euclidean three-space, as coordinate triples. -/
abbrev NonzeroFrequency :=
  {p : ℝ × ℝ × ℝ // 0 < p.1^2+p.2.1^2+p.2.2^2}

/-- The product topology on these profiles ignores the value of F at zero. -/
def spectrumProfile (F : ℝ → ℝ → ℝ → ℝ) (p : NonzeroFrequency) : ℝ :=
  normalizedDensity F p.val.1 p.val.2.1 p.val.2.2

/-- Sufficient data from normalized Fourier transforms. Equicontinuity
is local, with no prescribed modulus as a frequency approaches zero.
Sequential closure only concerns convergence off zero. -/
structure PointwiseFamily {ι : Type*} (F : ι → ℝ → ℝ → ℝ → ℝ) : Prop where
  bound : ∀ p : NonzeroFrequency, ∃ B, ∀ i, |spectrumProfile (F i) p| ≤ B
  equi : Equicontinuous (fun i => spectrumProfile (F i))
  closed : ∀ (u : ℕ → ι) (g : NonzeroFrequency → ℝ),
    (∀ p, Tendsto (fun n => spectrumProfile (F (u n)) p) atTop (𝓝 (g p))) →
      ∃ j, spectrumProfile (F j) = g
  pos : ∃ i x y z, 0 < x^2+y^2+z^2 ∧ 0 < normalizedDensity (F i) x y z
  scale : ∀ i (t : ℝ), 0 < t → ∃ j, ∀ x y z,
    normalizedDensity (F j) x y z = normalizedDensity (F i) (t*x) (t*y) (t*z)

namespace PointwiseFamily

variable {ι : Type*} {F : ι → ℝ → ℝ → ℝ → ℝ}

theorem compact (H : PointwiseFamily F) :
    IsCompact (range fun i => spectrumProfile (F i)) := by
  letI : Nonempty NonzeroFrequency := ⟨⟨(1,0,0), by norm_num⟩⟩
  exact profile_compact H.bound H.equi H.closed

/-- Every sequence has a subsequence converging pointwise off zero to
another member of the same family. -/
theorem extract (H : PointwiseFamily F) (u : ℕ → ι) :
    ∃ (i : ι) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ p : NonzeroFrequency,
      Tendsto (fun n => spectrumProfile (F (u (φ n))) p) atTop
        (𝓝 (spectrumProfile (F i) p)) := by
  letI : Nonempty NonzeroFrequency := ⟨⟨(1,0,0), by norm_num⟩⟩
  obtain ⟨g, _, φ, hφ, hlim⟩ := profile_extract H.bound H.equi u
  obtain ⟨i, hi⟩ := H.closed (u ∘ φ) g hlim
  refine ⟨i, φ, hφ, ?_⟩
  rw [hi]
  exact hlim

/-- The same subsequence works on every compact subset of punctured
space, including the unit sphere. -/
theorem extract_uniformly (H : PointwiseFamily F) (u : ℕ → ι) :
    ∃ (i : ι) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ K : Set NonzeroFrequency, IsCompact K →
      TendstoUniformlyOn (fun n => spectrumProfile (F (u (φ n))))
        (spectrumProfile (F i)) atTop K := by
  obtain ⟨i, φ, hφ, h⟩ := H.extract u
  have hu := profile_locally_uniform (H.equi.comp (u ∘ φ)) h
  refine ⟨i, φ, hφ, fun K hK => ?_⟩
  exact (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp
    hu.tendstoLocallyUniformlyOn

/-- Choose one index per profile. No continuity of the choice is needed
since we only evaluate its normalized density. -/
theorem spectral (H : PointwiseFamily F) :
    SpectralFamily (fun p : range (fun i => spectrumProfile (F i)) =>
      normalizedDensity (F (rangeSplitting (fun i => spectrumProfile (F i)) p))) := by
  let P := fun i => spectrumProfile (F i)
  let A := range P
  let f := fun p : A => normalizedDensity (F (rangeSplitting P p))
  have hs (i : ι) (x y z : ℝ) :
      f (rangeFactorization P i) x y z = normalizedDensity (F i) x y z := by
    by_cases h : 0 < x^2+y^2+z^2
    · exact congrFun (apply_rangeSplitting P (rangeFactorization P i)) ⟨(x, y, z), h⟩
    have hz : x^2+y^2+z^2 = 0 := by
      nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    simp [f, normalizedDensity, hz]
  change SpectralFamily f
  constructor
  · rw [continuousOn_iff_continuous_restrict]
    let S := (univ : Set A) ×ˢ frequencySphere
    have hne (p : S) : 0 < p.val.2.1^2+p.val.2.2.1^2+p.val.2.2.2^2 := by
      have h : p.val.2.1^2+p.val.2.2.1^2+p.val.2.2.2^2 = 1 := p.property.2
      exact h.symm ▸ zero_lt_one
    let q : S → NonzeroFrequency := fun p => ⟨p.val.2, hne p⟩
    have hq : Continuous q := (continuous_snd.comp continuous_subtype_val).subtype_mk hne
    have h₁ : Continuous (fun p : S => p.val.1) :=
      continuous_fst.comp continuous_subtype_val
    have he : A.Equicontinuous := equicontinuous_iff_range.mp H.equi
    have hc := (continuous_profile_eval he).comp (h₁.prodMk hq)
    apply hc.congr
    intro p
    exact (congrFun (apply_rangeSplitting P p.val.1) (q p)).symm
  · obtain ⟨i, x, y, z, h, hpos⟩ := H.pos
    exact ⟨rangeFactorization P i, x, y, z, h, by rw [hs]; exact hpos⟩
  · intro p
    simp [f, normalizedDensity]
  · intro p t ht
    obtain ⟨j, hj⟩ := H.scale (rangeSplitting P p) t ht
    exact ⟨rangeFactorization P j, fun x y z => (hs j x y z).trans (hj x y z)⟩

/-- Spectral extremization from local conditions, with neither compactness
nor the existence of a maximizer assumed. -/
theorem exists_coulomb_member (H : PointwiseFamily F) (lines : ∀ i, MirrorLines (F i)) :
    ∃ i M, 0 < M ∧ ∀ x y z : ℝ, 0 < x^2+y^2+z^2 →
      F i x y z = M/(x^2+y^2+z^2) := by
  let P := fun i => spectrumProfile (F i)
  letI : CompactSpace (range P) := isCompact_iff_compactSpace.mp H.compact
  obtain ⟨p, M, hM, h⟩ := StrictIsing.exists_coulomb_member
    (F := fun p : range P => F (rangeSplitting P p)) H.spectral
    (fun p => lines (rangeSplitting P p))
  exact ⟨rangeSplitting P p, M, hM, h⟩

end PointwiseFamily

end
end StrictIsing
