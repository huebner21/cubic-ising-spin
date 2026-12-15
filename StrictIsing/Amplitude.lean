import StrictIsing.Spatial
import StrictIsing.Shells

/-!
## Cutoffs of spatial limits as Fourier shell amplitudes

The cutoff vanishes on a neighborhood of the origin, where the spatial
limits are undefined. We extend each product by zero there. Each shell
admits one integrable bound independent of the chosen tangent.
-/

noncomputable section
namespace StrictIsing.Cubic
open Filter MeasureTheory
open scoped Topology Classical

abbrev Tangent := ↥spatialFamily

/-- Each shell has compact support disjoint from the origin. -/
structure Cutoff (cut : ℤ → (ℝ × ℝ × ℝ) → ℝ) : Prop where
  continuous : ∀ k, Continuous (cut k)
  compact : ∀ k, HasCompactSupport (cut k)
  away : ∀ k, (0 : ℝ × ℝ × ℝ) ∉ tsupport (cut k)

/-- Identify the coordinates used in the cosine transform with the ones
used for the lattice samples. -/
def shellCoords (x : ℝ × ℝ × ℝ) : Fin 3 → ℝ :=
  fun i => if i = 0 then x.1 else if i = 1 then x.2.1 else x.2.2

theorem shellCoords_continuous : Continuous shellCoords := by
  apply continuous_pi
  intro i
  unfold shellCoords
  by_cases hi : i = 0
  · simp only [if_pos hi]
    exact continuous_fst
  · by_cases hj : i = 1
    · simp only [if_neg hi, if_pos hj]
      exact continuous_fst.comp continuous_snd
    · simp only [if_neg hi, if_neg hj]
      exact continuous_snd.comp continuous_snd

theorem shellCoords_ne {x : ℝ × ℝ × ℝ} (hx : x ≠ 0) : shellCoords x ≠ 0 := by
  intro he
  apply hx
  exact Prod.ext (congrFun he 0) (Prod.ext (congrFun he 1) (congrFun he 2))

def shellPoint (x : ℝ × ℝ × ℝ) (hx : x ≠ 0) : Punctured := ⟨_,shellCoords_ne hx⟩

private def extendShell (c : (ℝ × ℝ × ℝ) → ℝ) (f : Punctured → ℝ)
    (x : ℝ × ℝ × ℝ) : ℝ :=
  c x * (if hx : x ≠ 0 then f (shellPoint x hx) else 0)

/-- Real-space amplitude for one unnormalized cosine integral. -/
def amplitude (cut : ℤ → (ℝ × ℝ × ℝ) → ℝ) (i : Tangent) (k : ℤ)
    (x : ℝ × ℝ × ℝ) : ℝ := extendShell (cut k) i.val x

@[simp] theorem amplitude_zero (cut : ℤ → (ℝ × ℝ × ℝ) → ℝ) (i : Tangent) (k : ℤ) :
    amplitude cut i k 0 = 0 := by simp [amplitude, extendShell]

theorem amplitude_ne (cut : ℤ → (ℝ × ℝ × ℝ) → ℝ) (i : Tangent) (k : ℤ)
    {x : ℝ × ℝ × ℝ} (hx : x ≠ 0) :
    amplitude cut i k x = cut k x * i.val (shellPoint x hx) := by
  simp [amplitude, extendShell, hx]

private theorem extendShell_continuous {c : (ℝ × ℝ × ℝ) → ℝ} (hc : Continuous c)
    (hz : 0 ∉ tsupport c) {f : Punctured → ℝ} (hf : Continuous f) :
    Continuous (extendShell c f) := by
  let S := {x : ℝ × ℝ × ℝ | x ≠ 0}
  have hs : IsOpen S := isOpen_ne_fun continuous_id continuous_const
  have ha : ContinuousOn (extendShell c f) S := by
    apply continuousOn_iff_continuous_restrict.mpr
    let g : S → Punctured := fun x => shellPoint x.val x.property
    have hg : Continuous g := (shellCoords_continuous.comp continuous_subtype_val).subtype_mk _
    have he : S.restrict (extendShell c f) = fun x : S => c x.val * f (g x) := by
      funext x
      exact congrArg (c x.val * ·) (dif_pos (show x.val ≠ 0 from x.property))
    rw [he]
    exact (hc.comp continuous_subtype_val).mul (hf.comp hg)
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz] with y hy
    simp [extendShell,hy]
  · exact hs.continuousOn_iff.mp ha hx

variable {cut : ℤ → (ℝ × ℝ × ℝ) → ℝ}

theorem Cutoff.amplitude_continuous (h : Cutoff cut) (i : Tangent) (k : ℤ) :
    Continuous (amplitude cut i k) :=
  extendShell_continuous (h.continuous k) (h.away k) i.val.continuous

theorem Cutoff.meas (h : Cutoff cut) (i : Tangent) (k : ℤ) :
    AEStronglyMeasurable (amplitude cut i k) volume :=
  (h.amplitude_continuous i k).aestronglyMeasurable

private theorem extendShell_compact {c : (ℝ × ℝ × ℝ) → ℝ}
    (hc : HasCompactSupport c) (f : Punctured → ℝ) :
    HasCompactSupport (extendShell c f) := by
  apply hc.mono
  intro x hx
  change c x ≠ 0
  intro he
  exact hx (by simp [extendShell,he])

theorem Cutoff.integrable (h : Cutoff cut) (i : Tangent) (k : ℤ) :
    Integrable (amplitude cut i k) volume :=
  (h.amplitude_continuous i k).integrable_of_hasCompactSupport
    (extendShell_compact (h.compact k) i.val)

/-- A single integrable majorant for the entire spatial family on this
shell follows from the pointwise envelope of the spatial extraction. -/
theorem Cutoff.dom (h : Cutoff cut) (k : ℤ) :
    ∃ B : (ℝ × ℝ × ℝ) → ℝ, Integrable B volume ∧
      ∀ i, ∀ᵐ x ∂volume, ‖amplitude cut i k x‖ ≤ B x := by
  let g : Punctured → ℝ := fun x => 21 / ‖x.val‖
  have hg : Continuous g :=
    continuous_const.div continuous_subtype_val.norm fun x => norm_ne_zero_iff.mpr x.property
  have hb : Integrable (extendShell (cut k) g) volume :=
    (extendShell_continuous (h.continuous k) (h.away k) hg).integrable_of_hasCompactSupport
      (extendShell_compact (h.compact k) g)
  refine ⟨fun x => ‖extendShell (cut k) g x‖,hb.norm,?_⟩
  intro i
  obtain ⟨_,_,_,hf⟩ := i.property
  filter_upwards with x
  by_cases hx : x ≠ 0
  · rw [amplitude_ne cut i k hx]
    unfold extendShell
    rw [dif_pos hx, norm_mul, norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    obtain ⟨hn, hu⟩ := hf.envelope (shellPoint x hx)
    rw [Real.norm_of_nonneg hn]
    exact hu.trans (Real.le_norm_self _)
  · simp [not_ne_iff.mp hx, extendShell]

/-- Compact-open convergence of one spatial subsequence implies pointwise
convergence for every cutoff and scale, even at the assigned zero value. -/
theorem amplitude_extract (cut : ℤ → (ℝ × ℝ × ℝ) → ℝ)
    (hc : IsCompact spatialFamily) (u : ℕ → Tangent) :
    ∃ (j : Tangent) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ k, ∀ᵐ x ∂volume,
      Tendsto (fun n => amplitude cut (u (φ n)) k x) atTop (𝓝 (amplitude cut j k x)) := by
  haveI : LocallyCompactSpace Punctured :=
    (show IsOpen {x : Fin 3 → ℝ | x ≠ 0} from isOpen_ne_fun continuous_id continuous_const).locallyCompactSpace
  obtain ⟨f,hf,φ,hm,ht⟩ := hc.tendsto_subseq
    (x := fun n => (u n).val) (fun n => (u n).property)
  refine ⟨⟨f,hf⟩,φ,hm,?_⟩
  intro k
  filter_upwards with x
  by_cases hx : x ≠ 0
  · have he : Continuous (fun g : ContinuousMap Punctured ℝ => g (shellPoint x hx)) :=
      continuous_eval_const _
    simp only [amplitude_ne _ _ _ hx]
    exact ((he.tendsto f).comp ht).const_mul (cut k x)
  · simp [not_ne_iff.mp hx]

end StrictIsing.Cubic
