import StrictIsing.Restricted
import StrictIsing.Transfer

/-!
# Exact support of one pair of currents

First retain the edges of a pool in two colours, leaving the other two
unrestricted and sourceless. Cumulative inversion gives the mass on each
exact support. Switching a pair of sources is then a finite operation at
each labelled word, followed by uniqueness of the unordered sum.
-/

namespace StrictIsing.Words
open StrictIsing.Cubic Finset HigherVoa.Ising
open scoped symmDiff Classical
noncomputable section

variable {N : ℕ} {k : ℝ} {A B : Finset Site}

private abbrev firstPair : Finset Colour := {(0, 0), (0, 1)}

private abbrev pairData (A B : Finset Site) :=
  pairSrc ((0, 0) : F2) (0, 1) A B (fun _ => ∅)

private def permitPair (N : ℕ) (D : Pool) (i : Colour) : Pool :=
  if i ∈ firstPair then D else pool N

private theorem pair_allowed (t : BoxWord N) (c : Fin t.1 → Colour) (D : Pool) :
    occ (ends t) c firstPair ⊆ D ↔ ∀ j, ends t j ∈ permitPair N D (c j) := by
  constructor
  · intro h j
    unfold permitPair
    split_ifs with hj
    · exact h (mem_occ.mpr ⟨j, hj, rfl⟩)
    · exact mem_image.mpr ⟨t.2 j, mem_univ _, rfl⟩
  · intro h e he
    obtain ⟨j, hj, rfl⟩ := mem_occ.mp he
    simpa only [permitPair, if_pos hj] using h j

private theorem below_card (t : BoxWord N) (s : Colour → Finset Site) (D : Pool) :
    (∑ c ∈ colourings (ends t) s, below D (occ (ends t) c firstPair) * (1:ℝ)) =
      ((masked t s (permitPair N D)).card : ℝ) := by
  simp only [mul_one, below, pair_allowed, ← sum_filter]
  simp [masked]

private theorem vacuum (N : ℕ) (k : ℝ) : restricted N k (pool N) ∅ = 1 := by
  rw [restricted_pool, stage_lift k (empty_subset (region N))]
  have e : IsingModel.Ambient.liftFinset ∅ (empty_subset (region N)) = ∅ := by
    ext x
    simp [IsingModel.Ambient.mem_liftFinset]
  rw [e, IsingModel.correlation_empty]

private theorem pair_sources_in (ha : A ⊆ region N) (hb : B ⊆ region N) :
    ∀ i, pairData A B i ⊆ region N := by
  intro i
  unfold pairData pairSrc
  split_ifs
  · exact ha
  · exact hb
  · exact empty_subset _

private theorem pair_restricted (N : ℕ) (k : ℝ) (A B : Finset Site) (D : Pool) :
    (∏ i, restricted N k (permitPair N D i) (pairData A B i)) =
      restricted N k D A * restricted N k D B * 1 := by
  rw [prod_F2]
  change restricted N k D A * restricted N k D B *
    restricted N k (pool N) ∅ * restricted N k (pool N) ∅ = _
  simp only [vacuum, mul_one]

/-- Every function of the occupied support of the two colours can be
averaged by the word series with the two remaining colours unrestricted. -/
theorem single_sum (hk : 0 ≤ k) (ha : A ⊆ region N) (hb : B ⊆ region N)
    (f : Pool → ℝ) :
    HasSum (fun t : BoxWord N => mass k t *
      ∑ c ∈ colourings (ends t) (pairSrc ((0, 0) : F2) (0, 1) A B (fun _ => ∅)),
        f (occ (ends t) c {(0, 0), (0, 1)})) (mean N k A B f) := by
  have hD (D : Pool) (_ : D ⊆ pool N) :
      HasSum (fun t : BoxWord N => mass k t *
        ∑ c ∈ colourings (ends t) (pairData A B),
          below D (occ (ends t) c firstPair) * (1:ℝ))
        (restricted N k D A * restricted N k D B * 1) := by
    have h := restricted_sum hk (pairData A B) (pair_sources_in ha hb) (permitPair N D)
    rw [pair_restricted] at h
    apply h.congr_fun
    intro t
    rw [below_card]
  simpa only [mul_one] using
    (support_transfer (N := N) (k := k) (pairData A B) firstPair
      (fun _ _ => 1) A B 1 hD f)

private theorem atom_sum_words (hk : 0 ≤ k) (ha : A ⊆ region N) (hb : B ⊆ region N)
    {H : Pool} (hh : H ⊆ pool N) :
    HasSum (fun t : BoxWord N => mass k t *
      ∑ c ∈ colourings (ends t) (pairData A B), atSet H (occ (ends t) c firstPair))
      (atom N k A B H) := by
  have h := single_sum hk ha hb (atSet H)
  rw [mean_at N k A B hh] at h
  exact h

theorem atom_nonneg (hk : 0 ≤ k) (ha : A ⊆ region N) (hb : B ⊆ region N)
    {H : Pool} (hh : H ⊆ pool N) : 0 ≤ atom N k A B H := by
  apply HasSum.nonneg _ (atom_sum_words hk ha hb hh)
  intro t
  apply mul_nonneg (mass_nonneg hk t)
  apply sum_nonneg
  intro c _
  unfold atSet
  split <;> simp

private theorem marks_in {x y : Site} (hx : x ∈ region N) (hy : y ∈ region N) :
    two x y ⊆ region N := by
  intro a ha
  exact (mem_symmDiff.mp ha).elim (fun h => singleton_subset_iff.mpr hx h.1)
    (fun h => singleton_subset_iff.mpr hy h.1)

/-- A support carrying the sources x and y in its first colour connects
them, including the convention of cancellation for x = y. -/
theorem atom_forced_left (hk : 0 ≤ k) {x y : Site}
    (hx : x ∈ region N) (hy : y ∈ region N) (hb : B ⊆ region N)
    {H : Pool} (hh : H ⊆ pool N) (hn : ¬Conn H x y) :
    atom N k (two x y) B H = 0 := by
  apply (atom_sum_words hk (marks_in hx hy) hb hh).unique
  apply hasSum_zero.congr_fun
  intro t
  rw [sum_eq_zero, mul_zero]
  intro c hc
  have hconn := conn_of_mem_colourings (not_diag t) hc
    (p := ((0, 0) : F2)) (x := x) (y := y) (P := firstPair) rfl (by decide)
  unfold atSet
  exact if_neg (fun (h : occ (ends t) c firstPair = H) => hn (h ▸ hconn))

private theorem switch_at (t : BoxWord N) (z y : Site) (B : Finset Site) (H : Pool) :
    (∑ c ∈ colourings (ends t) (pairData (two z y) (B ∆ two z y)),
      atSet H (occ (ends t) c firstPair)) =
    connInd H z y *
      ∑ c ∈ colourings (ends t) (pairData ∅ B), atSet H (occ (ends t) c firstPair) := by
  have he : pairData ∅ B (0, 1) =
      pairData (two z y) (B ∆ two z y) (0, 1) ∆ ({z} ∆ {y}) := by
    change B = B ∆ two z y ∆ two z y
    rw [symmDiff_symmDiff_cancel_right]
  have hq : ∀ q : Colour, q ≠ (0, 0) → q ≠ (0, 1) →
      pairData ∅ B q = pairData (two z y) (B ∆ two z y) q := by
    intro q h₁ h₂
    simp only [pairData, pairSrc, if_neg h₁, if_neg h₂]
  have sw := sum_colourings_pair (not_diag t)
    (p := ((0, 0) : F2)) (p' := (0, 1)) (by decide) z y
    (A := pairData (two z y) (B ∆ two z y)) (A₀ := pairData ∅ B)
    rfl rfl he hq (fun c => atSet H (occ (ends t) c firstPair))
    (fun c I => congrArg (atSet H) (occ_recolour (ends t)
      (p := ((0, 0) : F2)) (p' := (0, 1)) (P := firstPair) (by decide) I c))
  rw [sw, mul_sum]
  apply sum_congr rfl
  intro c _
  change connInd (occ (ends t) c firstPair) z y * atSet H (occ (ends t) c firstPair) =
    connInd H z y * atSet H (occ (ends t) c firstPair)
  by_cases h : occ (ends t) c firstPair = H
  · rw [h]
  · simp only [atSet, if_neg h, mul_zero]

/-- Pair switching on an exact occupied support. -/
theorem atom_switch (hk : 0 ≤ k) {z y : Site}
    (hz : z ∈ region N) (hy : y ∈ region N) (hb : B ⊆ region N)
    {H : Pool} (hh : H ⊆ pool N) :
    atom N k (two z y) (B ∆ two z y) H = connInd H z y * atom N k ∅ B H := by
  have hzy := marks_in hz hy
  have hB : B ∆ two z y ⊆ region N := by
    intro a ha
    exact (mem_symmDiff.mp ha).elim (fun h => hb h.1) (fun h => hzy h.1)
  apply (atom_sum_words hk hzy hB hh).unique
  apply ((atom_sum_words hk (empty_subset _) hb hh).mul_left (connInd H z y)).congr_fun
  intro t
  rw [switch_at, mul_left_comm]

end
end StrictIsing.Words
