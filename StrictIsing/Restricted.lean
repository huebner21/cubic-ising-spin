import StrictIsing.BoxWords
import StrictIsing.MaskDef

/-!
# Colour-dependent edge restrictions on the cubic exhaustion

The partition function remains that of the full box. Each numerator
may retain a different set of edges. A Taylor word contributes precisely
when each letter lies in the permitted pool of its own colour and all
four source constraints hold.
-/

namespace StrictIsing.Words
open StrictIsing.Cubic IsingModel IsingModel.Ambient HigherVoa.Ising
open scoped symmDiff Classical
noncomputable section

variable {N : ℕ} {k : ℝ}

theorem energyOn_pool (N : ℕ) (σ : Config (region N)) :
    energyOn N (pool N) σ =
      ∑ e ∈ (graph N).edgeFinset, (edgeSpin σ e : ℝ) := by
  rw [Finset.sum_subtype (p := fun e => e ∈ (graph N).edgeSet)
    (F := inferInstanceAs (Fintype ↥(graph N).edgeSet))
    (graph N).edgeFinset (fun _ => SimpleGraph.mem_edgeFinset) (edgeSpin (K := ℝ) σ)]
  unfold energyOn
  apply Finset.sum_congr rfl
  intro e he
  exact if_pos (Finset.mem_image_of_mem _ he)

/-- With every edge retained the model is exactly the original free box.
Both sides also vanish for sources outside the box by the stage convention. -/
theorem restricted_pool (N : ℕ) (k : ℝ) (A : Finset Site) :
    restricted N k (pool N) A = stage k A N := by
  by_cases h : A ⊆ region N
  · rw [restricted, dif_pos h, stage_lift k h]
    unfold correlation gibbsExpectation
    congr 1
    apply Finset.sum_congr rfl
    intro σ _
    rw [energyOn_pool]
    simp [boltzmannWeight, hamiltonian, interactionEnergy, externalFieldEnergy]
  · unfold stage
    rw [restricted, dif_neg h, correlationAlongExhaustion_of_not_subset _ _ _ h]

private def permitted {n : ℕ} (e : Fin n → ↥(graph N).edgeSet) (D : Colour → Pool)
    (c : Fin n → Colour) : Prop :=
  ∀ j, (e j).val.map Subtype.val ∈ D (c j)

private def choices {n : ℕ} (e : Fin n → ↥(graph N).edgeSet) (D : Colour → Pool) :
    Finset (Fin n → Colour) :=
  Finset.univ.filter (permitted e D)

private def lifted (s : Colour → Finset Site) (hs : ∀ i, s i ⊆ region N) :
    Colour → Finset (region N) :=
  fun i => liftFinset (s i) (hs i)

private def simultaneous (N : ℕ) (D : Colour → Pool)
    (σ : Colour → Config (region N)) : ℝ :=
  ∑ e : ↥(graph N).edgeSet, ∑ i,
    if e.val.map Subtype.val ∈ D i then (edgeSpin (σ i) e.val : ℝ) else 0

private theorem choices_admissible (s : Colour → Finset Site)
    (hs : ∀ i, s i ⊆ region N) (D : Colour → Pool) {n : ℕ}
    (e : Fin n → ↥(graph N).edgeSet) :
    (choices e D).filter (admissible (graph N) (lifted s hs) e) =
      masked (N := N) ⟨n, e⟩ s D := by
  unfold masked
  rw [box_colourings _ s hs]
  ext c
  simp only [choices, Finset.mem_filter, Finset.mem_univ, true_and,
    admissible_iff_colourings]
  exact and_comm

private theorem masked_orthogonality (s : Colour → Finset Site)
    (hs : ∀ i, s i ⊆ region N) (D : Colour → Pool) {n : ℕ}
    (e : Fin n → ↥(graph N).edgeSet) :
    (∑ c ∈ choices e D, ∑ σ, character (graph N) (lifted s hs) e c σ) =
      (Fintype.card (Colour → Config (region N)) : ℝ) *
        (masked (N := N) ⟨n, e⟩ s D).card := by
  simp only [orthogonality]
  rw [← Finset.sum_filter, choices_admissible]
  simp [mul_comm]

/-- At each Taylor order, a single disallowed letter makes the whole
product zero. No assumptions on overlaps among the pools are needed. -/
private theorem masked_power (A : Colour → Finset (region N)) (D : Colour → Pool)
    (n : ℕ) (σ : Colour → Config (region N)) :
    sources A σ * simultaneous N D σ ^ n =
      ∑ e : Fin n → ↥(graph N).edgeSet, ∑ c ∈ choices e D,
        character (graph N) A e c σ := by
  unfold simultaneous
  rw [Fintype.sum_pow, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [Fintype.prod_sum (κ := fun _ : Fin n => Colour) (fun j i =>
    if (e j).val.map Subtype.val ∈ D i then (edgeSpin (σ i) (e j).val : ℝ) else 0),
    Finset.mul_sum, choices, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro c _
  by_cases h : permitted e D c
  · rw [if_pos h]
    unfold character
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    exact if_pos (h j)
  · rw [if_neg h]
    obtain ⟨j, hj⟩ := not_forall.mp h
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj), mul_zero]

private theorem masked_coefficient (s : Colour → Finset Site)
    (hs : ∀ i, s i ⊆ region N) (D : Colour → Pool) (n : ℕ) :
    (∑ σ, sources (lifted s hs) σ * simultaneous N D σ ^ n) =
      (Fintype.card (Colour → Config (region N)) : ℝ) *
        ∑ e : Fin n → ↥(graph N).edgeSet, ((masked (N := N) ⟨n, e⟩ s D).card : ℝ) := by
  simp only [masked_power]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.sum_comm]
  exact masked_orthogonality s hs D e

set_option maxHeartbeats 800000 in
private theorem restricted_product (k : ℝ) (s : Colour → Finset Site)
    (hs : ∀ i, s i ⊆ region N) (D : Colour → Pool) :
    (∏ i, restricted N k (D i) (s i)) =
      (partitionFunction (graph N) ⟨1, 0, k⟩)⁻¹ ^ 4 *
        ∑ σ, sources (lifted s hs) σ * Real.exp (k * simultaneous N D σ) := by
  have he (i : Colour) : restricted N k (D i) (s i) =
      (partitionFunction (graph N) ⟨1, 0, k⟩)⁻¹ * ∑ τ : Config (region N),
        spinProduct (lifted s hs i) τ * Real.exp (k * energyOn N (D i) τ) := by
    rw [restricted, dif_pos (hs i)]
    rfl
  simp_rw [he]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, card_colour,
    Fintype.prod_sum (κ := fun _ : Colour => Config (region N))
      (fun i τ => spinProduct (lifted s hs i) τ * Real.exp (k * energyOn N (D i) τ))]
  apply congrArg ((partitionFunction (graph N) ⟨1, 0, k⟩)⁻¹ ^ 4 * ·)
  apply Finset.sum_congr rfl
  intro σ _
  rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum]
  unfold simultaneous
  rw [Finset.sum_comm (s := (Finset.univ : Finset ↥(graph N).edgeSet))]
  rfl

/-- Summing the masked terms at each length produces the four
restricted numerators with the fourth power of the full denominator. -/
theorem restricted_by_length (k : ℝ) (s : Colour → Finset Site)
    (hs : ∀ i, s i ⊆ region N) (D : Colour → Pool) :
    HasSum (fun n : ℕ => weight (graph N) k n *
      ∑ e : Fin n → ↥(graph N).edgeSet, ((masked (N := N) ⟨n, e⟩ s D).card : ℝ))
      (∏ i, restricted N k (D i) (s i)) := by
  have hexp (σ : Colour → Config (region N)) :
      HasSum (fun n : ℕ => k^n / n.factorial *
        (sources (lifted s hs) σ * simultaneous N D σ ^ n))
        (sources (lifted s hs) σ * Real.exp (k * simultaneous N D σ)) := by
    rw [Real.exp_eq_exp_ℝ]
    apply ((NormedSpace.expSeries_div_hasSum_exp (k * simultaneous N D σ)).mul_left
      (sources (lifted s hs) σ)).congr_fun
    intro n
    rw [mul_pow]
    ring
  have hsum := hasSum_sum (s := Finset.univ) (fun σ _ => hexp σ)
  rw [restricted_product k s hs D]
  apply (hsum.mul_left ((partitionFunction (graph N) ⟨1, 0, k⟩)⁻¹ ^ 4)).congr_fun
  intro n
  rw [← Finset.mul_sum, masked_coefficient, weight]
  ring

/-- Unconditional summation over all labelled totals for nonnegative k. -/
theorem restricted_sum (hk : 0 ≤ k) (s : Colour → Finset Site)
    (hs : ∀ i, s i ⊆ region N) (D : Colour → Pool) :
    HasSum (fun t : BoxWord N => mass k t * ((masked t s D).card : ℝ))
      (∏ i, restricted N k (D i) (s i)) := by
  let f := fun t : BoxWord N => mass k t * ((masked t s D).card : ℝ)
  have hn (t : BoxWord N) : 0 ≤ f t :=
    mul_nonneg (mass_nonneg hk t) (Nat.cast_nonneg _)
  have hl : HasSum (fun n => ∑' e, f ⟨n, e⟩)
      (∏ i, restricted N k (D i) (s i)) := by
    apply (restricted_by_length k s hs D).congr_fun
    intro n
    rw [tsum_fintype, Finset.mul_sum]
    rfl
  have hi (n : ℕ) : Summable (fun e => f ⟨n, e⟩) := (hasSum_fintype _).summable
  exact hl.sigma_of_hasSum (fun n => (hi n).hasSum)
    ((summable_sigma_of_nonneg hn).mpr ⟨hi, hl.summable⟩)

end
end StrictIsing.Words
