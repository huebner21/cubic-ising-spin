import StrictIsing.Probe
import IsingModel.Inequalities.Lebowitz.Cor435

/-! A deliberately coarse six-spin Wick bound. We need the cubic power of the
largest off-diagonal correlation, not an optimal numerical constant. -/
noncomputable section
namespace StrictIsing.Cubic
open IsingModel IsingModel.Ambient Filter Finset
open scoped symmDiff Classical Topology

section Finite
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (G : SimpleGraph ι) [Fintype G.edgeSet]

theorem finite_six {k m : ℝ} (hk : 0 < k) (hm : 0 ≤ m)
    (Q : Finset ι) (hQ : Q.card = 6)
    (hp : ∀ i ∈ Q, ∀ j ∈ Q, i ≠ j → correlation G ⟨1,0,k⟩ {i,j} ≤ m) :
    correlation G ⟨1,0,k⟩ Q ≤ 51 * m ^ 3 := by
  let p : IsingParams ℝ := ⟨1,0,k⟩
  have hf : Ferromagnetic p := ⟨zero_le_one, le_rfl, hk⟩
  let g : Finset ι → ℝ := correlation G p
  have hn (S : Finset ι) : 0 ≤ g S := gks_first G p hf S
  have h2 (T : Finset ι) (ht : T ⊆ Q) (hc : T.card = 2) : g T ≤ m := by
    obtain ⟨a,b,h,rfl⟩ := card_eq_two.mp hc
    exact hp a (ht (by simp)) b (ht (by simp)) h
  have h4 (T : Finset ι) (ht : T ⊆ Q) (hc : T.card = 4) : g T ≤ 3*m^2 := by
    obtain ⟨a,b,c,d,ab,ac,ad,bc,bd,cd,rfl⟩ := card_eq_four.mp hc
    have ha := ht (show a ∈ ({a,b,c,d} : Finset ι) by simp)
    have hb := ht (show b ∈ ({a,b,c,d} : Finset ι) by simp)
    have hc' := ht (show c ∈ ({a,b,c,d} : Finset ι) by simp)
    have hd := ht (show d ∈ ({a,b,c,d} : Finset ι) by simp)
    have pp {x y z w : ι} (h : g {x,y} ≤ m) (h' : g {z,w} ≤ m) :
        g {x,y} * g {z,w} ≤ m*m := mul_le_mul h h' (hn _) hm
    have t1 := pp (hp _ ha _ hb ab) (hp _ hc' _ hd cd)
    have t2 := pp (hp _ ha _ hc' ac) (hp _ hb _ hd bd)
    have t3 := pp (hp _ ha _ hd ad) (hp _ hb _ hc' bc)
    apply le_trans (Lebowitz.lebowitz_four_zero_field G 1 k hf a b c d ab ac ad bc bd cd)
    exact (add_le_add (add_le_add t1 t2) t3).trans_eq (by ring)
  obtain ⟨j,L,hj,hL,h5⟩ := card_eq_succ.mp hQ
  obtain ⟨l,S,hl,rfl,hS⟩ := card_eq_succ.mp h5
  have hjl : j ≠ l := fun e => hj (e.symm ▸ mem_insert_self _ _)
  have hjS : j ∉ S := fun he => hj (mem_insert_of_mem he)
  have sj : j ∈ Q := hL ▸ mem_insert_self _ _
  have sl : l ∈ Q := by rw [← hL]; simp
  have ss : S ⊆ Q := by rw [← hL]; exact (subset_insert _ _).trans (subset_insert _ _)
  have prod (T : Finset ι) (ht : T ∈ S.powerset) :
      g (insert j T) * g (insert l (S \ T)) ≤ 3*m^3 := by
    have sub := mem_powerset.mp ht
    have hjt := insert_subset sj (sub.trans ss)
    have hlt : insert l (S \ T) ⊆ Q := insert_subset sl (sdiff_subset.trans ss)
    have left := card_insert_of_notMem (show j ∉ T from fun e => hjS (sub e))
    have right := card_insert_of_notMem (show l ∉ S \ T from fun e => hl (mem_sdiff.mp e).1)
    rw [card_sdiff_of_subset sub, hS] at right
    have size := card_le_card sub
    by_cases h : Odd (insert j T).card
    · have he : g (insert j T) = 0 := correlation_odd_vanish G 1 k _ h
      rw [he, zero_mul]
      positivity
    rw [Nat.odd_iff] at h
    rcases (show T.card = 1 ∨ T.card = 3 by omega) with ht1|ht3
    · exact (mul_le_mul (h2 _ hjt (by omega)) (h4 _ hlt (by omega)) (hn _) hm).trans_eq
        (by ring)
    · exact (mul_le_mul (h4 _ hjt (by omega)) (h2 _ hlt (by omega)) (hn _)
        (by positivity)).trans_eq (by ring)
  change g Q ≤ _
  rw [← hL]
  apply le_trans (Lebowitz.lebowitz_inductive_bound G p hf S j l hjS hl hjl)
  have hmain := mul_le_mul (h4 S ss hS) (hp _ sj _ sl hjl) (hn {j,l}) (by positivity)
  refine (add_le_add hmain (sum_le_sum prod)).trans ?_
  rw [sum_const, card_powerset, hS, nsmul_eq_mul]
  norm_num
  exact le_of_eq (by ring)
end Finite

theorem free_six {k m : ℝ} (hk : 0 < k) (hm : 0 ≤ m)
    (Q : Finset Site) (hQ : Q.card = 6)
    (hp : ∀ i ∈ Q, ∀ j ∈ Q, i ≠ j → pair k i j ≤ m) :
    moment k Q ≤ 51 * m ^ 3 := by
  apply le_of_tendsto (moment_limit hk Q)
  obtain ⟨N,hN⟩ := (cubicExhaustion 3).exhaust Q
  filter_upwards [eventually_ge_atTop N] with n hn
  let V := (cubicExhaustion 3).volume n
  have hsub : Q ⊆ V := hN n hn
  unfold stage
  rw [correlationAlongExhaustion_of_subset _ _ _ hsub]
  apply finite_six (inducedGraph (latticeGraph 3) V) hk hm (liftFinset Q hsub)
    ((liftFinset_card hsub).trans hQ)
  intro x hx y hy hxy
  have hne : x.val ≠ y.val := fun h => hxy (Subtype.ext h)
  have ht : ({x.val,y.val} : Finset Site) ⊆ V :=
    by simp [insert_subset_iff, x.property, y.property]
  have hc := correlationAlongExhaustion_le_correlationInfinite
    (latticeGraph 3) (cubicExhaustion 3) ⟨1,0,k⟩ {x.val,y.val} n
  rw [correlationAlongExhaustion_of_subset _ _ _ ht,
      liftFinset_pair ht x.property y.property] at hc
  have hu := hp x.val ((mem_liftFinset hsub x).mp hx) y.val ((mem_liftFinset hsub y).mp hy) hne
  unfold pair at hu
  rw [Finset.symmDiff_eq_union (by simp [hne])] at hu
  apply hc.trans
  simpa only [singleton_union] using hu

end StrictIsing.Cubic
