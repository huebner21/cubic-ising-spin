import StrictIsing.Angular
import StrictIsing.KernelClosure
import StrictIsing.KernelGram
import StrictIsing.KernelSymm

/-! Verify the lattice hypotheses on mixtures and compare the real and
integer radii in the fixed-kernel limit. -/
noncomputable section
namespace StrictIsing.Cubic
open Filter Finset IsingModel.Ambient
open scoped Topology Classical

theorem mixture_strong (st : ∀ k : ℝ, 0 ≤ k → ∀ z y, pair k z y = pair k 0 (y-z))
    (g : Site → ℝ) (hg : g ∈ closure mixtures) : StrongKernel g := by
  refine strong_closure (S := generators) ?_ g hg
  rintro _ ⟨k,hk,_,rfl⟩
  refine ⟨doubled_forms st hk,fun x => (pair_bounds hk.le _ _).1,?_,doubled_symm hk⟩
  have he : twice 0 = 0 := by ext; simp [twice]
  simp [doubled,he]

theorem angular_of_normalized {g : Site → ℝ} (hg : StrongKernel g) {x y : Punctured}
    {R : ℕ → ℝ} (hr : Tendsto R atTop atTop)
    (ht : Tendsto (fun n => ((⌊R n⌋₊ : ℝ)^3 / massAt g ⌊R n⌋₊) *
      (g (grid (R n/2) x) - g (grid (R n/2) y))) atTop (𝓝 0)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, AngularAt x y ε (R n) g := by
  have hp (r : ℕ) : 0 < massAt g r := by
    refine (show 0 < g 0 by rw [hg.origin]; norm_num).trans_le ?_
    exact single_le_sum (f := g) (fun z _ => hg.nonneg z)
      (mem_cubicBox.mpr (by intro i; simp))
  filter_upwards [hr.eventually (eventually_ge_atTop 2),
    (ht.abs.eventually (gt_mem_nhds (show |(0 : ℝ)| < ε/8 by rw [abs_zero]; positivity)))]
    with n hn h
  have hR : R n ≤ 2 * (⌊R n⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one (R n)]
  have hm := hp ⌊R n⌋₊
  change |(_ / _) * _| < ε/8 at h
  rw [abs_mul,abs_of_nonneg (div_nonneg (by positivity) hm.le),div_mul_eq_mul_div,
    div_lt_iff₀ hm] at h
  apply le_trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by linarith : 0 ≤ R n) hR 3) (abs_nonneg _))
  linarith only [h]

end StrictIsing.Cubic
