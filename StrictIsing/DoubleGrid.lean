import StrictIsing.KernelDef
import StrictIsing.Transverse
import StrictIsing.Endpoint

/-!
## Exact sampling on the even sublattice

Rounding at half the radius and then doubling incurs an error of less
than two lattice units per coordinate. Rescaling those integer sites
recovers the original point in the limit. The rescaled sites eventually
avoid the origin, which also excludes zero coupling for a nonzero limit.
-/

noncomputable section
namespace StrictIsing.Cubic
open Filter
open scoped Topology Classical

private def evenPoint (r : ℝ) (x : Punctured) : Fin 3 → ℝ :=
  fun i => (twice (grid (r/2) x) i : ℝ) / r

private theorem evenPoint_limit {R : ℕ → ℝ} (ht : Tendsto R atTop atTop)
    (hr : ∀ n, 0 < R n) (x : Punctured) :
    Tendsto (fun n => evenPoint (R n) x) atTop (𝓝 x.val) := by
  apply tendsto_pi_nhds.mpr
  intro i
  have hl : Tendsto (fun n => x.val i - 2 * (R n)⁻¹) atTop (𝓝 (x.val i)) := by
    simpa using ((tendsto_inv_atTop_zero.comp ht).const_mul 2).const_sub (x.val i)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
  · intro n
    unfold evenPoint twice grid
    rw [le_div_iff₀ (hr n), sub_mul, mul_assoc (2 : ℝ), inv_mul_cancel₀ (hr n).ne',
      Int.cast_mul, Int.cast_ofNat]
    linarith only [Int.lt_floor_add_one (R n/2 * x.val i)]
  · intro n
    unfold evenPoint twice grid
    rw [div_le_iff₀ (hr n), Int.cast_mul, Int.cast_ofNat]
    linarith only [Int.floor_le (R n/2 * x.val i)]

variable {K R h : ℕ → ℝ} {f : Punctured → ℝ}

/-- The even sublattice preserves the spatial profile with unchanged normalization. -/
theorem SpatialLimit.doubled_limit (hf : SpatialLimit K R h f) (x : Punctured) :
    Tendsto (fun n => doubled (K n) (grid (R n/2) x) / h n) atTop (𝓝 (f x)) := by
  have hr (n : ℕ) := (hf.scales.1 n).2.2.1
  have ht := evenPoint_limit hf.scales.2.1 hr x
  have hn : ∀ᶠ n in atTop, evenPoint (R n) x ≠ 0 :=
    ht.eventually (eventually_ne_nhds x.property)
  let d (n : ℕ) : Punctured :=
    if hne : evenPoint (R n) x ≠ 0 then ⟨_,hne⟩ else x
  have hd : Tendsto d atTop (𝓝 x) := by
    apply tendsto_subtype_rng.mpr
    apply ht.congr'
    filter_upwards [hn] with n he
    simp [d, he]
  apply (hf.convergence.tendsto_comp hf.continuous.continuousAt hd).congr'
  filter_upwards [hn] with n he
  have hg : grid (R n) (d n) = twice (grid (R n/2) x) := by
    ext i
    simp only [grid, d, dif_pos he, evenPoint, mul_div_cancel₀ _ (hr n).ne',
      Int.floor_intCast]
  rw [sample, hg]
  rfl

/-- A positive value of the limit rules out zero coupling on the tail. -/
theorem SpatialLimit.eventually_pos (hf : SpatialLimit K R h f) (hn : ∃ x, 0 < f x) :
    ∀ᶠ n in atTop, 0 < K n := by
  obtain ⟨x,hx⟩ := hn
  have ht := evenPoint_limit hf.scales.2.1 (fun n => (hf.scales.1 n).2.2.1) x
  filter_upwards [ht.eventually (eventually_ne_nhds x.property),
    (hf.doubled_limit x).eventually (lt_mem_nhds hx)] with n he hp
  have hn : 0 ≠ twice (grid (R n/2) x) := by
    intro hz
    apply he
    ext i
    simp [evenPoint, ← hz]
  rcases (hf.scales.1 n).1.eq_or_lt with hz | hk
  · change 0 < doubled (K n) (grid (R n/2) x) / h n at hp
    rw [← hz, doubled, pair_zero_of_ne hn, zero_div] at hp
    exact (lt_irrefl _ hp).elim
  · exact hk

end StrictIsing.Cubic
