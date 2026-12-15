import StrictIsing.CubicCurrent

/-! Lebowitz's inequality in the free infinite-volume cubic state. -/
noncomputable section
open IsingModel IsingModel.Ambient Filter
open scoped symmDiff Classical Topology
namespace StrictIsing.Cubic

private theorem two_sites {x y : Site} (h : x ≠ y) :
    ({x} : Finset Site) ∆ {y} = {x,y} := by
  rw [Finset.symmDiff_eq_union (by simp [h])]
  simp

private theorem lebowitz_distinct {K : ℝ} (h : 0 < K) (a b c d : Site)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    moment K (marks a b c d) - pair K a b * pair K c d ≤
      pair K a c * pair K b d + pair K a d * pair K b c := by
  unfold marks pair
  rw [two_sites hab, two_sites hcd, two_sites hac, two_sites hbd, two_sites had,
    two_sites hbc]
  apply le_of_tendsto_of_tendsto
    ((moment_limit h _).sub ((moment_limit h _).mul (moment_limit h _)))
    (((moment_limit h _).mul (moment_limit h _)).add
      ((moment_limit h _).mul (moment_limit h _)))
  obtain ⟨N, hN⟩ := (cubicExhaustion 3).exhaust {a,b,c,d}
  filter_upwards [eventually_ge_atTop N] with n hn
  let V := (cubicExhaustion 3).volume n
  have ha : a ∈ V := hN n hn (by simp)
  have hb : b ∈ V := hN n hn (by simp)
  have hc : c ∈ V := hN n hn (by simp)
  have hd : d ∈ V := hN n hn (by simp)
  have sub {x y : Site} (hx : x ∈ V) (hy : y ∈ V) : ({x,y} : Finset Site) ⊆ V := by
    simp [Finset.insert_subset_iff, hx, hy]
  have lift {x y : Site} (hx : x ∈ V) (hy : y ∈ V) :
      stage K {x,y} n = correlationΛ (latticeGraph 3) V ⟨1,0,K⟩ {⟨x,hx⟩,⟨y,hy⟩} := by
    unfold stage
    rw [correlationAlongExhaustion_of_subset _ _ _ (sub hx hy),
      liftFinset_pair (sub hx hy) hx hy]
  have h4 : ({a,b} : Finset Site) ∆ {c,d} ⊆ V := fun _ hx =>
    (Finset.mem_symmDiff.mp hx).elim (fun t => sub ha hb t.1) (fun t => sub hc hd t.1)
  rw [lift ha hb, lift hc hd, lift ha hc, lift hb hd, lift ha hd, lift hb hc]
  unfold stage
  rw [correlationAlongExhaustion_of_subset _ _ _ h4,
    ← liftFinset_symmDiff (sub ha hb) (sub hc hd),
    liftFinset_pair (sub ha hb) ha hb, liftFinset_pair (sub hc hd) hc hd]
  exact summand_le_lebowitz_of_disjoint (inducedGraph (latticeGraph 3) V)
    1 K ⟨zero_le_one, le_rfl, h⟩ ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩ ⟨d,hd⟩
    (fun e => hab (congrArg Subtype.val e)) (fun e => hac (congrArg Subtype.val e))
    (fun e => had (congrArg Subtype.val e)) (fun e => hbc (congrArg Subtype.val e))
    (fun e => hbd (congrArg Subtype.val e)) (fun e => hcd (congrArg Subtype.val e))

/-- The moving mark may hit any fixed mark. No current data are assumed. -/
theorem deficit_free_nonneg {K : ℝ} (h : 0 < K) (a b c d : Site)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : 0 ≤ deficit K a b c d := by
  unfold deficit FourColour.J
  apply div_nonneg _ (by norm_num)
  have pp (w x y z : Site) := mul_nonneg (pair_bounds h.le w x).1 (pair_bounds h.le y z).1
  by_cases hab : a = b
  · subst a
    have eq : moment K (marks b b c d) = pair K c d := by unfold marks pair; rw [symmDiff_self, bot_symmDiff]
    rw [eq, pair_self]
    linarith only [pp b c b d, pp b d b c]
  by_cases hac : a = c
  · subst a
    have eq : moment K (marks c b c d) = pair K b d := by
      unfold marks pair
      rw [symmDiff_symmDiff_symmDiff_comm]
      rw [symmDiff_self, bot_symmDiff]
    rw [eq, pair_self]
    linarith only [pp c b c d, pp c d b c]
  by_cases had : a = d
  · subst a
    have eq : moment K (marks d b c d) = pair K b c := by
      unfold marks pair
      rw [symmDiff_comm ({c} : Finset Site) {d}, symmDiff_symmDiff_symmDiff_comm]
      rw [symmDiff_self, bot_symmDiff]
    rw [eq, pair_self]
    linarith only [pp d b c d, pp d c b d]
  linarith only [lebowitz_distinct h a b c d hab hac had hbc hbd hcd]

end StrictIsing.Cubic
