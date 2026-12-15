import IsingModel.GibbsMeasure
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Positivity

/-!
# Four finite-volume Ising correlations as a sum over labelled words

A Taylor term of order n is indexed by a word of n edges, with one of
four colours per letter. Repetitions are allowed. The word positions
already label all copies, so the common factorial is n!, regardless of
the multiplicities of individual edges.

The parity test is by spin characters. At fixed word and colouring the
sum over all four spin configurations vanishes unless the character is
identically one. This includes the empty word and graphs with no edges.
-/

namespace StrictIsing.Words
open IsingModel
open scoped Classical
noncomputable section

abbrev Colour := ZMod 2 × ZMod 2

theorem card_colour : Fintype.card Colour = 4 := by
  simp [Colour, Fintype.card_prod, ZMod.card]

variable {V : Type*}

/-- The source insertions in the four independent replicas. -/
def sources (s : Colour → Finset V) (σ : Colour → Config V) : ℝ :=
  ∏ i, spinProduct (s i) (σ i)

/-- The character for a particular allocation of edge copies to colours. -/
def character (G : SimpleGraph V) (s : Colour → Finset V) {n : ℕ}
    (e : Fin n → ↥G.edgeSet) (c : Fin n → Colour) (σ : Colour → Config V) : ℝ :=
  sources s σ * ∏ j, (edgeSpin (σ (c j)) (e j).val : ℝ)

/-- The source parity test, expressed without choosing edge orientations. -/
def admissible (G : SimpleGraph V) (s : Colour → Finset V) {n : ℕ}
    (e : Fin n → ↥G.edgeSet) (c : Fin n → Colour) : Prop :=
  ∀ σ : Colour → Config V, character G s e c σ = 1

theorem admissible_iff (G : SimpleGraph V) (s : Colour → Finset V) {n : ℕ}
    (e : Fin n → ↥G.edgeSet) (c : Fin n → Colour) :
    admissible G s e c ↔ ∀ σ : Colour → Config V,
      (∏ i, spinProduct (s i) (σ i)) *
        (∏ j, (edgeSpin (σ (c j)) (e j).val : ℝ)) = 1 :=
  Iff.rfl

/-- Count admissible colourings for a fixed labelled total. -/
def count (G : SimpleGraph V) (s : Colour → Finset V) {n : ℕ}
    (e : Fin n → ↥G.edgeSet) : ℕ :=
  (Finset.univ.filter (admissible G s e)).card

/-- Multiplication by a fixed spin configuration is an involution. -/
def translate (τ : Colour → Config V) :
    (Colour → Config V) ≃ (Colour → Config V) where
  toFun σ i x := (τ i x).mul (σ i x)
  invFun σ i x := (τ i x).mul (σ i x)
  left_inv σ := by
    funext i x
    exact Spin.mul_mul_cancel _ _
  right_inv σ := by
    funext i x
    exact Spin.mul_mul_cancel _ _

theorem spin_translate (τ σ : Colour → Config V) (i : Colour) (s : Finset V) :
    spinProduct s (translate τ σ i) = spinProduct s (τ i) * spinProduct s (σ i) := by
  simp only [spinProduct, translate, Equiv.coe_fn_mk, Spin.toSign_mul, Int.cast_mul,
    Finset.prod_mul_distrib]

theorem edge_translate (τ σ : Colour → Config V) (i : Colour) (e : Sym2 V) :
    (edgeSpin (translate τ σ i) e : ℝ) = edgeSpin (τ i) e * edgeSpin (σ i) e := by
  refine Sym2.ind (fun x y => ?_) e
  simp only [edgeSpin, Sym2.lift_mk, Spin.sign, translate, Equiv.coe_fn_mk,
    Spin.toSign_mul, Int.cast_mul]
  ring

theorem character_translate (G : SimpleGraph V) (s : Colour → Finset V) {n : ℕ}
    (e : Fin n → ↥G.edgeSet) (c : Fin n → Colour) (τ σ : Colour → Config V) :
    character G s e c (translate τ σ) =
      character G s e c τ * character G s e c σ := by
  simp only [character, sources, spin_translate, edge_translate, Finset.prod_mul_distrib]
  ring

section Finite

variable [Fintype V] [DecidableEq V]

/-- Orthogonality follows by translating by every possible configuration.
A nonzero sum forces the character to equal one everywhere. -/
theorem orthogonality (G : SimpleGraph V) (s : Colour → Finset V) {n : ℕ}
    (e : Fin n → ↥G.edgeSet) (c : Fin n → Colour) :
    (∑ σ, character G s e c σ) =
      if admissible G s e c then (Fintype.card (Colour → Config V) : ℝ) else 0 := by
  by_cases ha : admissible G s e c
  · rw [if_pos ha]
    unfold admissible at ha
    simp [ha]
  · rw [if_neg ha]
    by_contra hne
    apply ha
    intro τ
    apply mul_right_cancel₀ hne
    rw [one_mul, Finset.mul_sum]
    simp only [← character_translate]
    exact Equiv.sum_comp (translate τ) (character G s e c)

theorem sum_colours (G : SimpleGraph V) (s : Colour → Finset V) {n : ℕ}
    (e : Fin n → ↥G.edgeSet) :
    (∑ c, ∑ σ, character G s e c σ) =
      (Fintype.card (Colour → Config V) : ℝ) * count G s e := by
  simp only [orthogonality]
  rw [← Finset.sum_filter]
  simp [count, mul_comm]

end Finite

/-- Edge contribution to the joint exponent, before multiplication by K.
Each unoriented bond appears once per replica. -/
def interaction (G : SimpleGraph V) [Fintype G.edgeSet] (σ : Colour → Config V) : ℝ :=
  ∑ e : ↥G.edgeSet, ∑ i, (edgeSpin (σ i) e.val : ℝ)

/-- Expand a power of the joint interaction, choosing the edge word first
and then the colours. -/
theorem power (G : SimpleGraph V) [Fintype G.edgeSet] (s : Colour → Finset V)
    (n : ℕ) (σ : Colour → Config V) :
    sources s σ * interaction G σ ^ n =
      ∑ e : Fin n → ↥G.edgeSet, ∑ c, character G s e c σ := by
  unfold interaction
  rw [Fintype.sum_pow, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [Fintype.prod_sum (κ := fun _ : Fin n => Colour)
      (fun j i => (edgeSpin (σ i) (e j).val : ℝ)), Finset.mul_sum]
  rfl

variable [Fintype V] [DecidableEq V]

/-- A Taylor coefficient summed over the four spin configurations is a
count of admissible coloured words times the total number of configurations. -/
theorem coefficient (G : SimpleGraph V) [Fintype G.edgeSet] (s : Colour → Finset V)
    (n : ℕ) :
    (∑ σ, sources s σ * interaction G σ ^ n) =
      (Fintype.card (Colour → Config V) : ℝ) *
        ∑ e : Fin n → ↥G.edgeSet, (count G s e : ℝ) := by
  simp only [power]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.sum_comm]
  exact sum_colours G s e

omit [DecidableEq V] in
/-- The actual zero-field Hamiltonian with J = 1 gives exactly the
joint interaction used in the Taylor series. -/
theorem boltzmann_product (G : SimpleGraph V) [Fintype G.edgeSet] (K : ℝ)
    (σ : Colour → Config V) :
    (∏ i, boltzmannWeight G ⟨1, 0, K⟩ (σ i)) = Real.exp (K * interaction G σ) := by
  unfold boltzmannWeight hamiltonian interactionEnergy externalFieldEnergy interaction
  rw [← Real.exp_sum, Finset.sum_comm (s := (Finset.univ : Finset ↥G.edgeSet)),
    Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_subtype (p := fun e => e ∈ G.edgeSet)
      (F := inferInstanceAs (Fintype ↥G.edgeSet)) G.edgeFinset
      (fun _ => SimpleGraph.mem_edgeFinset) (edgeSpin (K := ℝ) (σ i))]
  simp

/-- Multiply four normalized Gibbs expectations, keeping the partition
function explicit and independent of the source sets. -/
theorem correlation_product (G : SimpleGraph V) [Fintype G.edgeSet] (K : ℝ)
    (s : Colour → Finset V) :
    (∏ i, correlation G ⟨1, 0, K⟩ (s i)) =
      (partitionFunction G ⟨1, 0, K⟩)⁻¹ ^ 4 *
        ∑ σ, sources s σ * Real.exp (K * interaction G σ) := by
  unfold correlation gibbsExpectation
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, card_colour,
    Fintype.prod_sum (κ := fun _ : Colour => Config V)
      (fun i τ => spinProduct (s i) τ * boltzmannWeight G ⟨1, 0, K⟩ τ)]
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  rw [Finset.prod_mul_distrib, boltzmann_product]
  rfl

/-- Weight per labelled edge word and admissible colouring. -/
def weight (G : SimpleGraph V) [Fintype G.edgeSet] (K : ℝ) (n : ℕ) : ℝ :=
  (partitionFunction G ⟨1, 0, K⟩)⁻¹ ^ 4 *
    (Fintype.card (Colour → Config V) : ℝ) * (K^n / n.factorial)

theorem weight_nonneg (G : SimpleGraph V) [Fintype G.edgeSet] {K : ℝ}
    (hK : 0 ≤ K) (n : ℕ) : 0 ≤ weight G K n := by
  have hp := partitionFunction_pos G ⟨1, 0, K⟩
  unfold weight
  positivity

theorem weight_pos (G : SimpleGraph V) [Fintype G.edgeSet] {K : ℝ}
    (hK : 0 < K) (n : ℕ) : 0 < weight G K n := by
  have hp := partitionFunction_pos G ⟨1, 0, K⟩
  have hc := Fintype.card_pos (α := Colour → Config V)
  have hn := Nat.factorial_pos n
  unfold weight
  positivity

/-- The four-correlation word expansion. No high-temperature restriction
is required for the identity. Ferromagnetism makes the weights nonnegative. -/
theorem expansion (G : SimpleGraph V) [Fintype G.edgeSet] (K : ℝ)
    (s : Colour → Finset V) :
    HasSum (fun n : ℕ => weight G K n *
      ∑ e : Fin n → ↥G.edgeSet, (count G s e : ℝ))
      (∏ i, correlation G ⟨1, 0, K⟩ (s i)) := by
  have hexp (σ : Colour → Config V) :
      HasSum (fun n : ℕ => K^n / n.factorial * (sources s σ * interaction G σ ^ n))
        (sources s σ * Real.exp (K * interaction G σ)) := by
    rw [Real.exp_eq_exp_ℝ]
    apply ((NormedSpace.expSeries_div_hasSum_exp (K * interaction G σ)).mul_left
      (sources s σ)).congr_fun
    intro n
    rw [mul_pow]
    ring
  have hsum := hasSum_sum (s := Finset.univ) (fun σ _ => hexp σ)
  rw [correlation_product]
  apply (hsum.mul_left ((partitionFunction G ⟨1, 0, K⟩)⁻¹ ^ 4)).congr_fun
  intro n
  rw [← Finset.mul_sum, coefficient, weight]
  ring

/-- All labelled totals, with the length retained as a dependent index. -/
abbrev Total (G : SimpleGraph V) := Σ n : ℕ, Fin n → ↥G.edgeSet

/-- In the ferromagnetic regime the sum over lengths can be flattened
to an unordered sum over all labelled totals. -/
theorem expansion_total (G : SimpleGraph V) [Fintype G.edgeSet] {K : ℝ} (hK : 0 ≤ K)
    (s : Colour → Finset V) :
    HasSum (fun t : Total G => weight G K t.1 * (count G s t.2 : ℝ))
      (∏ i, correlation G ⟨1, 0, K⟩ (s i)) := by
  let f := fun t : Total G => weight G K t.1 * (count G s t.2 : ℝ)
  have hn (t : Total G) : 0 ≤ f t :=
    mul_nonneg (weight_nonneg G hK _) (Nat.cast_nonneg _)
  have hl : HasSum (fun n => ∑' e, f ⟨n, e⟩)
      (∏ i, correlation G ⟨1, 0, K⟩ (s i)) := by
    apply (expansion G K s).congr_fun
    intro n
    rw [tsum_fintype, Finset.mul_sum]
  have hi (n : ℕ) : Summable (fun e => f ⟨n, e⟩) := (hasSum_fintype _).summable
  exact hl.sigma_of_hasSum (fun n => (hi n).hasSum)
    ((summable_sigma_of_nonneg hn).mpr ⟨hi, hl.summable⟩)

end
end StrictIsing.Words
