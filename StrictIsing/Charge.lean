import StrictIsing.Evolution

/-!
## Signed quadrature weights by patch

The parent determines the patch of a whole replacement. All occurrences
of one point in a patch are combined, including occurrences from different
levels. The finite support may retain points with zero net weight.
-/

noncomputable section
namespace StrictIsing.Cubic.Quad.Walk
open Finset
open scoped Classical

variable {δ T : ℝ} {targets : Pt → Finset Pt} (Q : Walk δ T targets)
  (slot : Pt → Fin 4) (N : ℕ) (i : Fin 4)

def parents (n : ℕ) : Finset Pt :=
  ((Q.s n).filter (active δ T)).filter fun x => slot x = i

def support : Finset Pt :=
  (range N).biUnion fun n => (Q.parents slot i n).biUnion fun x => insert x (Q.law x).s

def charge (u : Pt) : ℝ :=
  ∑ n ∈ range N, ∑ x ∈ Q.parents slot i n, Q.w n x *
    ((if u = x then 1 else 0) - if u ∈ (Q.law x).s then (Q.law x).w u else 0)

theorem mem_support {u : Pt} : u ∈ Q.support slot N i ↔
    ∃ n < N, ∃ x ∈ Q.s n, active δ T x ∧ slot x = i ∧ (u = x ∨ u ∈ (Q.law x).s) := by
  simp only [support, mem_biUnion, mem_range, parents, mem_filter, mem_insert, and_assoc]

/-- Geometry needed before rounding. Every support point occurs by time N,
and belongs to the closed ball of an active parent in this patch. -/
theorem support_geometry {u : Pt} (hu : u ∈ Q.support slot N i) :
    (∀ j, |u j| ≤ 3/16 + (N:ℝ)*T/4) ∧
      ∃ x, active δ T x ∧ slot x = i ∧ sqD u x ≤ (rho x/4)^2 := by
  obtain ⟨n,hn,x,hx,ha,hi,hu'⟩ := (Q.mem_support slot N i).mp hu
  have bound (m : ℕ) (hm : m ≤ N) (hm' : u ∈ Q.s m) (j : Fin 3) :
      |u j| ≤ 3/16 + (N:ℝ)*T/4 := by
    refine ((Q.reach m u hm').2.2 j).trans ?_
    have ht : 0 ≤ T := by linarith [Q.hT]
    gcongr
  rcases hu' with rfl | hy
  · exact ⟨bound n hn.le hx, u, ha, hi, by simpa [sqD] using sq_nonneg (rho u/4)⟩
  · have hc : u ∈ Q.s (n+1) := Q.child hx (by rwa [transition, if_pos ha])
    obtain ⟨q,hq⟩ := Q.spec x ha
    rw [hq] at hy
    exact ⟨bound (n+1) hn hc, x, ha, hi, (q.onSphere u hy).le⟩

private theorem replacement (x : Pt) (U : Finset Pt) (hx : x ∈ U) (hy : (Q.law x).s ⊆ U)
    (f : Pt → ℝ) :
    (∑ u ∈ U, ((if u = x then (1:ℝ) else 0) -
        if u ∈ (Q.law x).s then (Q.law x).w u else 0) * f u) =
      f x - (Q.law x).avg f := by
  have he : U.filter (· ∈ (Q.law x).s) = (Q.law x).s := by
    ext y
    simp only [mem_filter]
    exact ⟨And.right, fun h => ⟨hy h,h⟩⟩
  simp only [sub_mul, ite_mul, one_mul, zero_mul, sum_sub_distrib,
    sum_ite_eq', if_pos hx, ← sum_filter, he, Law.avg]

theorem charge_sum (f : Pt → ℝ) :
    (∑ u ∈ Q.support slot N i, Q.charge slot N i u * f u) =
      ∑ n ∈ range N, ∑ x ∈ Q.parents slot i n, Q.w n x * (f x - (Q.law x).avg f) := by
  simp only [charge, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun n hn => ?_
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  have h : insert x (Q.law x).s ⊆ Q.support slot N i :=
    fun _ hu => mem_biUnion.mpr ⟨n,hn,mem_biUnion.mpr ⟨x,hx,hu⟩⟩
  simp_rw [mul_assoc]
  rw [← mul_sum, Q.replacement _ _ (h (mem_insert_self ..)) (subset_insert .. |>.trans h)]

theorem charge_telescope (f : Pt → ℝ) :
    (∑ i, ∑ u ∈ Q.support slot N i, Q.charge slot N i u * f u) =
      f start - ∑ x ∈ Q.s N, Q.w N x * f x := by
  simp_rw [Q.charge_sum]
  rw [sum_comm, ← Q.telescope N f]
  exact sum_congr rfl fun n _ => sum_fiberwise ((Q.s n).filter (active δ T)) slot _

theorem charge_kernel (y : Pt) (hy : ∀ x, active δ T x → slot x = i → y ∈ targets x) :
    (∑ u ∈ Q.support slot N i, Q.charge slot N i u * kernel y u) = 0 := by
  rw [Q.charge_sum]
  refine sum_eq_zero fun n _ => sum_eq_zero fun x hx => ?_
  obtain ⟨hm,hi⟩ := mem_filter.mp hx
  have ha := (mem_filter.mp hm).2
  obtain ⟨q,hq⟩ := Q.spec x ha
  rw [hq, q.matchAvg y (hy x ha hi), sub_self, mul_zero]

private theorem charge_le (f : Pt → ℝ) (hf : ∀ u, -1 ≤ f u ∧ f u ≤ 1) :
    (∑ u ∈ Q.support slot N i, Q.charge slot N i u * f u) ≤ 2 * (N:ℝ) := by
  rw [Q.charge_sum]
  calc
    _ ≤ ∑ _n ∈ range N, (2:ℝ) := by
      refine sum_le_sum fun n _ => ?_
      calc
        _ ≤ ∑ x ∈ Q.parents slot i n, Q.w n x * 2 := by
          refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (Q.nonneg n x)
          have hu : -1 ≤ (Q.law x).avg f := by
            calc
              _ = ∑ u ∈ (Q.law x).s, (Q.law x).w u * (-1) := by
                rw [← sum_mul, Law.mass, one_mul]
              _ ≤ _ := sum_le_sum fun u hu =>
                mul_le_mul_of_nonneg_left (hf u).1 ((Q.law x).pos u hu)
          linarith [(hf x).2]
        _ ≤ ∑ x ∈ Q.s n, Q.w n x * 2 := by
          refine sum_le_sum_of_subset_of_nonneg ?_
            (fun x _ _ => mul_nonneg (Q.nonneg n x) (by norm_num))
          exact (filter_subset ..).trans (filter_subset ..)
        _ = 2 := by rw [← sum_mul, Q.prob, one_mul]
    _ = _ := by simp [mul_comm]

theorem charge_variation :
    (∑ u ∈ Q.support slot N i, |Q.charge slot N i u|) ≤ 2 * (N:ℝ) := by
  let f (u : Pt) : ℝ := if 0 ≤ Q.charge slot N i u then 1 else -1
  refine le_trans ?_ (Q.charge_le slot N i f fun u => by unfold f; split <;> norm_num)
  refine sum_le_sum fun u _ => ?_
  unfold f
  split
  · rename_i h; simp [abs_of_nonneg h]
  · rename_i h; simp [abs_of_neg (lt_of_not_ge h)]

end StrictIsing.Cubic.Quad.Walk
