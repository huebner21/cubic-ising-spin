import StrictIsing.Huang
import StrictIsing.Current

/-!
## Realizing the fixed-word data by four-colour assignments

The two groupings and their switches come from the port of Huang's
fourth-cumulant proof in `StrictIsing.Huang`. This construction takes the
two observation sites in each first moment to be equal. It counts visits
as natural numbers and expands their squares over ordered pairs of sites.
-/
noncomputable section
namespace StrictIsing.Words
open HigherVoa.Ising StrictIsing.FourColour
open scoped symmDiff Classical

variable {V : Type*} [DecidableEq V] {n : ℕ}

/-- The two visits within each group use the same colouring. -/
def double₀ (e : Fin n → Sym2 V) (a b c d z y : V) : ℝ :=
  ∑ t ∈ colourings e (src4 ∅ ({a} ∆ {b}) ∅ ({c} ∆ {d})),
    (connInd (occ e t {(0,0), (0,1)}) a z * connInd (occ e t {(0,0), (0,1)}) a y) *
    (connInd (occ e t {(1,0), (1,1)}) c z * connInd (occ e t {(1,0), (1,1)}) c y)

/-- Analogous count for the pairing of the first and third marks. -/
def double₁ (e : Fin n → Sym2 V) (a b c d z y : V) : ℝ :=
  ∑ t ∈ colourings e (src4 ∅ ∅ ({a} ∆ {c}) ({b} ∆ {d})),
    (connInd (occ e t {(0,0), (1,0)}) a z * connInd (occ e t {(0,0), (1,0)}) a y) *
    (connInd (occ e t {(0,1), (1,1)}) b z * connInd (occ e t {(0,1), (1,1)}) b y)

private abbrev Assignment (n : ℕ) := Fin n → F2

/-- A common index type for assignments to words of arbitrary length. -/
private def code (n : ℕ) : Assignment n ↪ ℕ :=
  (Fintype.equivFin (Assignment n)).toEmbedding.trans ⟨Fin.val, Fin.val_injective⟩

private def decode (n : ℕ) : ℕ → Assignment n := Function.invFun (code n)

private theorem roundtrip (t : Assignment n) : decode n (code n t) = t :=
  Function.leftInverse_invFun (code n).injective t

private def visits (e : Fin n → Sym2 V) (U : Finset V) (P Q : Finset F2)
    (x w : V) (j : ℕ) : ℕ :=
  ∑ z ∈ U, if Conn (occ e (decode n j) P) x z ∧ Conn (occ e (decode n j) Q) w z then 1 else 0

private theorem visits_cast (e : Fin n → Sym2 V) (U : Finset V) (P Q : Finset F2)
    (x w : V) (t : Assignment n) :
    (visits e U P Q x w (code n t) : ℝ) =
    ∑ z ∈ U, connInd (occ e t P) x z * connInd (occ e t Q) w z := by
  unfold visits
  simp only [roundtrip, Nat.cast_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hp : Conn (occ e t P) x z <;> by_cases hq : Conn (occ e t Q) w z <;>
    simp [connInd, hp, hq]

private theorem visits_sum (e : Fin n → Sym2 V) (U : Finset V) (P Q : Finset F2)
    (x w : V) (s : Finset (Assignment n)) :
    (∑ j ∈ s.map (code n), (visits e U P Q x w j : ℝ)) =
    ∑ z ∈ U, ∑ t ∈ s, connInd (occ e t P) x z * connInd (occ e t Q) w z := by
  rw [Finset.sum_map]
  simp_rw [visits_cast]
  exact Finset.sum_comm

private theorem visits_square (e : Fin n → Sym2 V) (U : Finset V) (P Q : Finset F2)
    (x w : V) (s : Finset (Assignment n)) :
    (∑ j ∈ s.map (code n), (visits e U P Q x w j : ℝ) ^ 2) =
    ∑ z ∈ U, ∑ y ∈ U, ∑ t ∈ s,
      (connInd (occ e t P) x z * connInd (occ e t P) x y) *
      (connInd (occ e t Q) w z * connInd (occ e t Q) w y) := by
  rw [Finset.sum_map]
  simp_rw [visits_cast, sq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun t _ => ?_
  exact mul_mul_mul_comm _ _ _ _

variable (e : Fin n → Sym2 V) (hne : ∀ i, ¬ (e i).IsDiag) (U : Finset V) (a b c d : V)

private def leftSet : Finset ℕ :=
  (colourings e (src4 ∅ ({a} ∆ {b}) ∅ ({c} ∆ {d}))).map (code n)
private def rightSet : Finset ℕ :=
  (colourings e (src4 ∅ ∅ ({a} ∆ {c}) ({b} ∆ {d}))).map (code n)

private def leftVisits : ℕ → ℕ := visits e U {(0,0), (0,1)} {(1,0), (1,1)} a c
private def rightVisits : ℕ → ℕ := visits e U {(0,0), (1,0)} {(0,1), (1,1)} a b

private theorem left_card : ((leftSet e a b c d).card : ℝ) = pairCount e a b c d := by
  rw [leftSet, Finset.card_map, card_colourings_group₀]

private theorem right_card : ((rightSet e a b c d).card : ℝ) = pairCount e a c b d := by
  rw [rightSet, Finset.card_map, card_colourings_group₁]

private def star : ℝ :=
  ∑ z ∈ U, ((colourings e (src4 ({a} ∆ {z}) ({b} ∆ {z}) ({c} ∆ {z}) ({d} ∆ {z}))).card : ℝ)

include hne in
private theorem left_star :
    (∑ j ∈ leftSet e a b c d, (leftVisits e U a c j : ℝ)) = star e U a b c d := by
  unfold leftSet leftVisits star
  rw [visits_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [card_colourings_eq_sum, sum_one_colourings_root₀ e hne a b c d z z]

include hne in
private theorem right_star :
    (∑ j ∈ rightSet e a b c d, (rightVisits e U a b j : ℝ)) = star e U a b c d := by
  unfold rightSet rightVisits star
  rw [visits_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [card_colourings_eq_sum, sum_one_colourings_root₁ e hne a b c d z z]

/-- Fixed labelled word with no diagonal letters. No assumption on the four
marks being distinct or on membership in the observation set is used. -/
def allocation (e : Fin n → Sym2 V) (hne : ∀ i, ¬ (e i).IsDiag)
    (U : Finset V) (a b c d : V) : Splits ℕ where
  left := leftSet e a b c d
  right := rightSet e a b c d
  nLeft := leftVisits e U a c
  nRight := rightVisits e U a b
  L := lineCount e a b c d
  R₂ := pairCount e a d b c
  T := meetCount e a b c d
  nonneg := meetCount_nonneg _ _ _ _ _
  leLeft := by rw [left_card]; exact meetCount_le_pairCount _ _ _ _ _
  leRight := by
    rw [right_card, ← meetCount_swap e hne a b c d]
    exact meetCount_le_pairCount _ _ _ _ _
  leThird := by
    rw [← meetCount_rotate e hne a b c d]
    exact meetCount_le_pairCount _ _ _ _ _
  parity := by
    rw [left_card, right_card]
    linarith only [pairCount_sum_sub e hne a b c d]
  quadratic := by
    rw [left_card, right_card]
    exact sq_lineCount_le e hne a b c d
  visits := (left_star e hne U a b c d).trans (right_star e hne U a b c d).symm

theorem allocation_L :
    (allocation e hne U a b c d).L = lineCount e a b c d := rfl

theorem allocation_left :
    ((allocation e hne U a b c d).left.card : ℝ) = pairCount e a b c d :=
  left_card e a b c d

theorem allocation_right :
    ((allocation e hne U a b c d).right.card : ℝ) = pairCount e a c b d :=
  right_card e a b c d

theorem allocation_R₂ :
    (allocation e hne U a b c d).R₂ = pairCount e a d b c := rfl

theorem allocation_T :
    (allocation e hne U a b c d).T = meetCount e a b c d := rfl

theorem allocation_S :
    (allocation e hne U a b c d).S =
    ∑ z ∈ U, ((colourings e (src4 ({a} ∆ {z}) ({b} ∆ {z}) ({c} ∆ {z}) ({d} ∆ {z}))).card : ℝ) :=
  left_star e hne U a b c d

theorem allocation_Q :
    (allocation e hne U a b c d).Q =
    ∑ z ∈ U, ∑ y ∈ U, (double₀ e a b c d z y + double₁ e a b c d z y) := by
  simp only [Splits.Q, allocation, leftSet, rightSet, leftVisits, rightVisits,
    visits_square, double₀, double₁, Finset.sum_add_distrib]

end StrictIsing.Words
