import StrictIsing.Geometry

/-! A countable set of labelled totals can be coded by natural numbers
without changing any of the six moment sums. -/
noncomputable section
namespace StrictIsing.FourColour
open Function
open scoped Classical

variable {ι : Type*} [Nonempty ι] {V : Type*} {U : Finset V}
    {G : V → V → ℝ} {M : ℝ} {a b c d : V}

def codeMass (e : ι ↪ ℕ) (w : ι → ℝ) (n : ℕ) :=
  if n ∈ Set.range e then w (invFun e n) else 0

theorem code_sum (e : ι ↪ ℕ) {w f : ι → ℝ} {z : ℝ}
    (h : HasSum (fun i => w i * f i) z) :
    HasSum (fun n => codeMass e w n * f (invFun e n)) z := by
  apply (e.injective.hasSum_iff (fun n hn => by simp [codeMass, hn])).mp
  refine h.congr_fun ?_
  intro i
  simp [codeMass, leftInverse_invFun e.injective i]

set_option maxHeartbeats 800000 in
theorem Data.natural [Countable ι] (A : Data ι ℕ V U G M a b c d) :
    Nonempty (Data ℕ ℕ V U G M a b c d) := by
  let e := (nonempty_embedding_nat ι).some
  refine ⟨⟨fun n => A.D (invFun e n),codeMass e A.w,A.P,?_,code_sum e (w := A.w) (f := fun i => (A.D i).L) A.allFour,
    code_sum e (w := A.w) (f := fun i => ((A.D i).left.card : ℝ)) A.first,code_sum e (w := A.w) (f := fun i => ((A.D i).right.card : ℝ)) A.second,code_sum e (w := A.w) (f := fun i => (A.D i).R₂) A.third,code_sum e (w := A.w) (f := fun i => (A.D i).S) A.visits,
    code_sum e (w := A.w) (f := fun i => (A.D i).Q) A.factor,A.pairBound⟩⟩
  intro n
  unfold codeMass
  split
  · exact A.hw _
  · exact le_rfl

end StrictIsing.FourColour
