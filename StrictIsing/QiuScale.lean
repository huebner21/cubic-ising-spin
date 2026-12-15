import StrictIsing.QiuBase
import StrictIsing.Mixture
import StrictIsing.Duality
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
## Matching the two lattice normalizations

The susceptibility cubes agree exactly. A grid at half a real scale R,
embedded using the integer scale floor R, converges to the Euclidean
point x/2. For two equal radii, reflection in the perpendicular bisector
of these limiting points supplies a single linear isometry.
-/

noncomputable section
namespace StrictIsing.Cubic
open Filter
open scoped Topology

theorem mass_susceptibility (g : Site → ℝ) (n : ℕ) :
    IsingScaling.susceptibility g n = massAt g n := rfl

private def halfPoint (x : Punctured) : IsingScaling.Space :=
  WithLp.toLp 2 (fun i => x.val i / 2)

private theorem halfPoint_norm (x : Punctured) : ‖halfPoint x‖ = radius x / 2 := by
  have he : ‖halfPoint x‖ ^ 2 = (radius x / 2)^2 := by
    rw [EuclideanSpace.real_norm_sq_eq, div_pow]
    unfold radius
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    change (∑ i, (x.val i / 2)^2) = _
    simp only [div_pow, ← Finset.sum_div]
  nlinarith [norm_nonneg (halfPoint x),radius_pos x]

private theorem halfPoint_coordinate {R : ℕ → ℝ} (hr : Tendsto R atTop atTop)
    (z : ℝ) : Tendsto (fun n => (⌊R n / 2 * z⌋ : ℝ) / (⌊R n⌋₊ : ℝ)) atTop
      (𝓝 (z/2)) := by
  have hp := hr.eventually (eventually_gt_atTop 0)
  have h : Tendsto (fun n => (⌊R n / 2 * z⌋ : ℝ) / R n) atTop (𝓝 (z/2)) := by
    have hl : Tendsto (fun n => z/2 - (R n)⁻¹) atTop (𝓝 (z/2)) := by
      simpa using (tendsto_inv_atTop_zero.comp hr).const_sub (z/2)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
    · filter_upwards [hp] with n hn
      rw [le_div_iff₀ hn, sub_mul, inv_mul_cancel₀ hn.ne']
      linarith only [Int.lt_floor_add_one (R n / 2 * z)]
    · filter_upwards [hp] with n hn
      rw [div_le_iff₀ hn]
      linarith only [Int.floor_le (R n / 2 * z)]
  have ht := h.div (tendsto_nat_floor_div_atTop.comp hr) one_ne_zero
  rw [div_one] at ht
  apply ht.congr'
  filter_upwards [hp] with n hn using div_div_div_cancel_right₀ hn.ne' _ _

private theorem halfPoint_limit {R : ℕ → ℝ} (hr : Tendsto R atTop atTop) (x : Punctured) :
    Tendsto (fun n => IsingScaling.scaledSite ⌊R n⌋₊ (grid (R n/2) x))
      atTop (𝓝 (halfPoint x)) := by
  have ht : Tendsto (fun n i => ((grid (R n/2) x) i : ℝ) / (⌊R n⌋₊ : ℝ))
      atTop (𝓝 (fun i => x.val i / 2)) :=
    tendsto_pi_nhds.mpr fun i => halfPoint_coordinate hr (x.val i)
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).continuousAt.tendsto.comp ht

/-- The equal-radius samples match the moving-point hypotheses of the
fixed-kernel rotation theorem, with a common integer radius sequence. -/
theorem qiu_scale (x y : Punctured) (he : radius x = radius y)
    (R : ℕ → ℝ) (hr : Tendsto R atTop atTop) :
    ∃ O : IsingScaling.Space ≃ₗᵢ[ℝ] IsingScaling.Space, ∃ u : IsingScaling.Space,
      u ≠ 0 ∧ Tendsto (fun n => ⌊R n⌋₊) atTop atTop ∧
      Tendsto (fun n => IsingScaling.scaledSite ⌊R n⌋₊ (grid (R n/2) x)) atTop (𝓝 u) ∧
      Tendsto (fun n => IsingScaling.scaledSite ⌊R n⌋₊ (grid (R n/2) y)) atTop (𝓝 (O u)) := by
  have hnorm : ‖halfPoint x‖ = ‖halfPoint y‖ := by rw [halfPoint_norm,halfPoint_norm,he]
  have ho : ∃ O : IsingScaling.Space ≃ₗᵢ[ℝ] IsingScaling.Space, O (halfPoint x) = halfPoint y :=
    ⟨_, Submodule.reflection_sub hnorm⟩
  obtain ⟨O,hO⟩ := ho
  have hne : halfPoint x ≠ 0 := norm_pos_iff.mp
    (by rw [halfPoint_norm]; exact half_pos (radius_pos x))
  refine ⟨O,halfPoint x,hne,tendsto_nat_floor_atTop.comp hr,halfPoint_limit hr x,?_⟩
  rw [hO]
  exact halfPoint_limit hr y

end StrictIsing.Cubic
