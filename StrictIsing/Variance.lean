import StrictIsing.AtomCut

/-!
## Conditional square in the two-visit estimate

Partition occupied edge sets according to the cluster of the first mark
and the exact occupation of its interior. In a fiber with both observers
outside, the two outside insertions give factors q and q², hence a
nonnegative square. Other fibers need only nonnegativity and the
connectivity constraints on the single-insertion mass.
-/
noncomputable section
namespace StrictIsing.Words
open StrictIsing.Cubic HigherVoa.Ising Finset
open scoped symmDiff Classical

private def contribution (f₀ f₁ f₂ : Pool → ℝ) (a z : Site) (g : ℝ) (H : Pool) :=
  f₀ H * g^2 - 2*g * (f₁ H * (1 - connInd H a z)) + f₂ H * (1 - connInd H a z)

private theorem fiber_square (P : Pool) (a z : Site) (g : ℝ) (f₀ f₁ f₂ : Pool → ℝ)
    {C : Finset Site} {L : Pool} (hl : L ⊆ inside P C) (hc : cluster L a = C)
    (hz : z ∉ C) (h₀ : ∀ H ⊆ P, 0 ≤ f₀ H) (q : ℝ)
    (h₁ : (∑ R ∈ (outside P C).powerset, f₁ (L ∪ R)) =
       q * ∑ R ∈ (outside P C).powerset, f₀ (L ∪ R))
    (h₂ : (∑ R ∈ (outside P C).powerset, f₂ (L ∪ R)) =
       q^2 * ∑ R ∈ (outside P C).powerset, f₀ (L ∪ R)) :
    0 ≤ ∑ R ∈ (outside P C).powerset, contribution f₀ f₁ f₂ a z g (L ∪ R) := by
  have hn : 0 ≤ ∑ R ∈ (outside P C).powerset, f₀ (L ∪ R) := by
    refine sum_nonneg fun R hR => h₀ _ (union_subset (hl.trans (inside_subset _ _)) ?_)
    exact (mem_powerset.mp hR).trans (outside_subset _ _)
  have he (R : Pool) (hR : R ∈ (outside P C).powerset) :
      contribution f₀ f₁ f₂ a z g (L ∪ R) =
      f₀ (L ∪ R) * g^2 - 2*g * f₁ (L ∪ R) + f₂ (L ∪ R) := by
    have hu : ¬ Conn (L ∪ R) a z := by
      rw [← mem_cluster, cluster_union_outside hc (mem_powerset.mp hR)]
      exact hz
    simp [contribution, connInd_of_not_conn hu]
  rw [sum_congr rfl he, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, h₁, h₂]
  exact (mul_nonneg hn (sq_nonneg (g - q))).trans_eq (by ring)

private theorem cluster_variance (P : Pool) (a b z y : Site) (g : ℝ) (f₀ f₁ f₂ : Pool → ℝ)
    (h₀ : ∀ H ⊆ P, 0 ≤ f₀ H) (h₂ : ∀ H ⊆ P, 0 ≤ f₂ H)
    (hab : ∀ H ⊆ P, ¬ Conn H a b → f₁ H = 0)
    (hzy : ∀ H ⊆ P, ¬ Conn H z y → f₁ H = 0)
    (cut : ∀ C : Finset Site, a ∈ C → b ∈ C → z ∉ C → y ∉ C →
      ∀ L ⊆ inside P C, ∃ q : ℝ,
      (∑ R ∈ (outside P C).powerset, f₁ (L ∪ R)) =
        q * (∑ R ∈ (outside P C).powerset, f₀ (L ∪ R)) ∧
      (∑ R ∈ (outside P C).powerset, f₂ (L ∪ R)) =
        q^2 * (∑ R ∈ (outside P C).powerset, f₀ (L ∪ R))) :
    0 ≤ (∑ H ∈ P.powerset, f₀ H * g^2) -
      2*g*(∑ H ∈ P.powerset, f₁ H * (1 - connInd H a z)) +
      (∑ H ∈ P.powerset, f₂ H * (1 - connInd H a z)) := by
  rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  let F := contribution f₀ f₁ f₂ a z g
  let c (H : Pool) := cluster H a
  change 0 ≤ ∑ H ∈ P.powerset, F H
  have maps : ∀ H ∈ P.powerset, c H ∈ P.powerset.image c :=
    fun H hH => mem_image_of_mem c hH
  rw [← sum_fiberwise_of_maps_to maps F]
  refine sum_nonneg fun C _ => ?_
  unfold c
  rw [sum_by_cluster]
  refine sum_nonneg fun L hL => ?_
  obtain ⟨hl,hc⟩ := mem_filter.mp hL
  have hL' := mem_powerset.mp hl
  have ha : a ∈ C := hc ▸ root_mem_cluster L a
  by_cases good : b ∈ C ∧ z ∉ C ∧ y ∉ C
  · obtain ⟨q,h₁,h₂'⟩ := cut C ha good.1 good.2.1 good.2.2 L hL'
    exact fiber_square P a z g f₀ f₁ f₂ hL' hc good.2.1 h₀ q h₁ h₂'
  refine sum_nonneg fun R hR => ?_
  have hr := mem_powerset.mp hR
  have hh : L ∪ R ⊆ P := union_subset (hL'.trans (inside_subset _ _))
    (hr.trans (outside_subset _ _))
  have he (x : Site) : Conn (L ∪ R) a x ↔ x ∈ C := by
    rw [← mem_cluster, cluster_union_outside hc hr]
  have nn := mul_nonneg (h₀ _ hh) (sq_nonneg g)
  by_cases hz : z ∈ C
  · simpa only [F, contribution, connInd_of_conn ((he z).mpr hz), sub_self, mul_zero,
      sub_zero, add_zero] using nn
  have h₁ : f₁ (L ∪ R) = 0 := by
    by_cases hb : b ∈ C
    · have hy : y ∈ C := by
        by_contra ny
        exact good ⟨hb,hz,ny⟩
      exact hzy _ hh (fun h => hz ((he z).mp (Conn.trans ((he y).mpr hy) h.symm)))
    · exact hab _ hh (fun h => hb ((he b).mp h))
  have nc : ¬ Conn (L ∪ R) a z := fun h => hz ((he z).mp h)
  simpa only [F, contribution, h₁, connInd_of_not_conn nc, sub_zero, mul_one, zero_mul,
    mul_zero] using add_nonneg nn (h₂ _ hh)

private theorem two_in_set {x y : Site} {C : Finset Site} (hx : x ∈ C) (hy : y ∈ C) :
    two x y ⊆ C := by
  intro u hu
  rcases Finset.mem_symmDiff.mp hu with hu | hu
  · exact (mem_singleton.mp hu.1).symm ▸ hx
  · exact (mem_singleton.mp hu.1).symm ▸ hy

private theorem two_disjoint {x y : Site} {C : Finset Site} (hx : x ∉ C) (hy : y ∉ C) :
    Disjoint (two x y) C := by
  apply Finset.disjoint_left.mpr
  intro u hu
  rcases Finset.mem_symmDiff.mp hu with hu | hu
  · exact (mem_singleton.mp hu.1).symm ▸ hx
  · exact (mem_singleton.mp hu.1).symm ▸ hy

/-- The nonnegative square remainder for the conditional two-visit bound.
Only the mixed insertion needs both connectivity constraints. -/
theorem atom_variance {N : ℕ} {k : ℝ} {a b z y : Site}
    (ha : a ∈ region N) (hb : b ∈ region N) (hz : z ∈ region N) (hy : y ∈ region N)
    (g : ℝ)
    (h0 : ∀ H ⊆ pool N, 0 ≤ atom N k ∅ (two a b) H)
    (h2 : ∀ H ⊆ pool N, 0 ≤ atom N k (two z y) (two a b ∆ two z y) H)
    (hab : ∀ H ⊆ pool N, ¬ Conn H a b → atom N k (two z y) (two a b) H = 0)
    (hzy : ∀ H ⊆ pool N, ¬ Conn H z y → atom N k (two z y) (two a b) H = 0) :
    0 ≤ (∑ H ∈ (pool N).powerset, atom N k ∅ (two a b) H * g^2) -
      2*g*(∑ H ∈ (pool N).powerset, atom N k (two z y) (two a b) H * (1 - connInd H a z)) +
      (∑ H ∈ (pool N).powerset, atom N k (two z y) (two a b ∆ two z y) H *
        (1 - connInd H a z)) := by
  refine cluster_variance (pool N) a b z y g _ _ _ h0 h2 hab hzy ?_
  intro C hca hcb hcz hcy L hl
  exact ⟨outsideRatio N k C (two z y), atom_cut k (two_in_set ha hb) (two_in_set hz hy)
    (two_in_set hca hcb) (two_disjoint hcz hcy) hl⟩

end StrictIsing.Words
