import StrictIsing.Groups
import StrictIsing.BoxWords
import StrictIsing.Reindex
import IsingModel.AmbientLattice.CorrelationInfinite.GKSSecondPrelude

/-!
## Assemble the four-colour representation on every sufficiently large box

The index type of labelled words includes the empty word. We use the
same weights and splitting data for the four source moments, the first
moment of the visit count, and its second moment. Only the two-visit
bound on a single pair group enters as a parameter.
-/

noncomputable section
namespace StrictIsing.Words
open StrictIsing.Cubic FourColour IsingModel IsingModel.Ambient Filter
open scoped symmDiff Classical

variable {N : ℕ} {k : ℝ} {a b c d : Site} {U : Finset Site}

private def boxVisits (N : ℕ) (k : ℝ) (u v z y : Site) :=
  if u ∈ region N ∧ v ∈ region N then visitsMass N k u v z y else 0

private theorem row_nonneg (hk : 0 < k) (x y : Site) : 0 ≤ rowG N k x y :=
  correlationAlongExhaustion_nonneg (latticeGraph 3) (cubicExhaustion 3)
    ⟨1,0,k⟩ ⟨zero_le_one,le_rfl,hk⟩ (two x y) N

private theorem box_pair_bound (hk : 0 < k)
    (bound : ∀ {u v z y : Site}, u ∈ region N → v ∈ region N →
      z ∈ region N → y ∈ region N → 0 ≤ visitsMass N k u v z y ∧
        visitsMass N k u v z y ≤ pairRow (rowG N k) u v z y)
    (hu : U ⊆ region N) (u v z y : Site) (hz : z ∈ U) (hy : y ∈ U) :
    0 ≤ boxVisits N k u v z y ∧ boxVisits N k u v z y ≤ pairRow (rowG N k) u v z y := by
  unfold boxVisits
  split
  · rename_i h
    exact bound h.1 h.2 (hu hz) (hu hy)
  · have h := row_nonneg (N := N) hk
    exact ⟨le_rfl, mul_nonneg (h _ _) (add_nonneg
      (mul_nonneg (h _ _) (h _ _)) (mul_nonneg (h _ _) (h _ _)))⟩

private theorem box_observation (hk : 0 ≤ k) (hu : U ⊆ region N)
    (ha : a ∈ region N) (hb : b ∈ region N) (hc : c ∈ region N) (hd : d ∈ region N) :
    HasSum (fun t : BoxWord N => mass k t * (allocation (ends t) (not_diag t) U a b c d).S)
      (observation U (rowG N k) a b c d) := by
  have hv := hasSum_sum (s := U) (fun z hz => box_visit hk ha hb hc hd (hu hz))
  apply hv.congr_fun
  intro t
  rw [allocation_S, Finset.mul_sum]

private theorem box_diagram (hk : 0 ≤ k)
    (ha : a ∈ region N) (hb : b ∈ region N) (hc : c ∈ region N) (hd : d ∈ region N) :
    HasSum (fun t : BoxWord N => mass k t * (allocation (ends t) (not_diag t) U a b c d).Q)
      (diagram U (boxVisits N k) a b c d) := by
  have hv := hasSum_sum (s := U) (fun z _ => hasSum_sum (s := U) (fun y _ =>
    (double_zero_sum hk ha hb hc hd z y).add (double_one_sum hk ha hb hc hd z y)))
  simp only [diagram, boxVisits, ha, hb, hc, hd, and_self, if_true]
  apply hv.congr_fun
  intro t
  simp only [allocation_Q, Finset.mul_sum, mul_add]

/-- Every box containing the observations and all sources realizes the
full countable moment data. Repeated marks are allowed. -/
theorem box_current_data (hk : 0 < k)
    (bound : ∀ {u v z y : Site}, u ∈ region N → v ∈ region N →
      z ∈ region N → y ∈ region N → 0 ≤ visitsMass N k u v z y ∧
        visitsMass N k u v z y ≤ pairRow (rowG N k) u v z y)
    (hu : U ⊆ region N) (ha : a ∈ region N) (hb : b ∈ region N)
    (hc : c ∈ region N) (hd : d ∈ region N) :
    Nonempty (Data ℕ ℕ Site U (rowG N k) (stage k (Cubic.marks a b c d) N) a b c d) := by
  letI : Nonempty (BoxWord N) := ⟨⟨0,Fin.elim0⟩⟩
  refine Data.natural (ι := BoxWord N) ?_
  refine ⟨fun t => allocation (ends t) (not_diag t) U a b c d,
    mass k,boxVisits N k,mass_nonneg hk.le,?_,?_,?_,?_,box_observation hk.le hu ha hb hc hd,
    box_diagram hk.le ha hb hc hd,box_pair_bound hk bound hu⟩
  · exact box_line hk.le ha hb hc hd
  · apply (box_pair hk.le ha hb hc hd).congr_fun
    intro t
    rw [allocation_left]
  · apply (box_pair hk.le ha hc hb hd).congr_fun
    intro t
    rw [allocation_right]
  · exact box_pair hk.le ha hd hb hc

/-- Exhaustion is the only step needed to reach all sufficiently large
boxes. All six series on a given box use the same enumeration of words. -/
theorem finite_currents_of_visits
    (bound : ∀ {N : ℕ} {k : ℝ}, 0 < k → ∀ {a b z y : Site},
      a ∈ region N → b ∈ region N → z ∈ region N → y ∈ region N →
        0 ≤ visitsMass N k a b z y ∧ visitsMass N k a b z y ≤ pairRow (rowG N k) a b z y)
    (hk : 0 < k) (U : Finset Site) (a b c d : Site) : FiniteCurrents k U a b c d := by
  obtain ⟨n,hn⟩ := (cubicExhaustion 3).exhaust (U ∪ {a,b,c,d})
  filter_upwards [eventually_ge_atTop n] with N hN
  have h : U ∪ {a,b,c,d} ⊆ region N := hn N hN
  exact box_current_data hk (bound hk) (Finset.subset_union_left.trans h)
    (h (by simp)) (h (by simp)) (h (by simp)) (h (by simp))

theorem current_of_visits
    (bound : ∀ {N : ℕ} {k : ℝ}, 0 < k → ∀ {a b z y : Site},
      a ∈ region N → b ∈ region N → z ∈ region N → y ∈ region N →
        0 ≤ visitsMass N k a b z y ∧ visitsMass N k a b z y ≤ pairRow (rowG N k) a b z y) :
    CurrentInput := by
  intro k hk U a b c d _ _ _ _ _ _ _
  exact finite_currents_of_visits bound hk U a b c d

end StrictIsing.Words
