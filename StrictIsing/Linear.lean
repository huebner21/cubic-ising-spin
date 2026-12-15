import StrictIsing.Reflect
import StrictIsing.Quadrature

/-!
For a probe localized on one side of a plane we only need cancellation
of its reflected double sum. Applying Schwarz to repeated marks gives
cancellation against each of the three individual opposite spins.
-/
noncomputable section
namespace StrictIsing.Cubic
open Filter Finset
open scoped symmDiff Classical Topology

/-- Six surviving sources force all the original labelled sites to be distinct. -/
theorem Probe.six_pair {p : Probe} {b c d : Site} (hc : (p.six b c d).card = 6)
    (y : Site) (hy : y ∈ ({b,c,d} : Finset Site)) :
    y ∈ p.six b c d ∧ p.mirror y ∈ p.six b c d ∧ y ≠ p.mirror y := by
  let L : List Site := [b,c,d,p.mirror b,p.mirror c,p.mirror d]
  have tri {x i j k : Site} (hx : x ∈ tripleMarks i j k) : x = i ∨ x = j ∨ x = k := by
    rcases Finset.mem_symmDiff.mp hx with hx | hx
    · rcases Finset.mem_symmDiff.mp hx.1 with h | h
      · exact Or.inl (Finset.mem_singleton.mp h.1)
      · exact Or.inr (Or.inl (Finset.mem_singleton.mp h.1))
    · exact Or.inr (Or.inr (Finset.mem_singleton.mp hx.1))
  have sub : p.six b c d ⊆ L.toFinset := by
    intro x hx
    rcases Finset.mem_symmDiff.mp hx with hx | hx
    · rcases tri hx.1 with rfl | rfl | rfl <;> simp [L]
    · rcases tri hx.1 with rfl | rfl | rfl <;> simp [L]
  have he : p.six b c d = L.toFinset := by
    refine eq_of_subset_of_card_le sub ?_
    rw [hc]
    exact List.toFinset_card_le L
  have hn : L.Nodup := by
    apply Multiset.coe_nodup.mp
    apply Multiset.toFinset_card_eq_card_iff_nodup.mp
    change L.toFinset.card = 6
    rwa [← he]
  rw [he]
  simp only [L, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl | rfl
  · exact ⟨by simp [L], by simp [L], hn.1.2.2.1⟩
  · exact ⟨by simp [L], by simp [L], hn.2.1.2.2.1⟩
  · exact ⟨by simp [L], by simp [L], hn.2.2.1.2.2⟩

variable {K R h : ℕ → ℝ} {A : ℝ} {p : ℕ → Probe} {b c d : ℕ → Site}

/-- No separate quadrature identity against any of the three point sources is needed. -/
theorem Sampled.linear_zero (q : Sampled R p b c d) (ha : 0 < A) (hc : Coulomb K R h A)
    (hk : ∀ᶠ n in atTop, 0 < K n) (hs : ∀ n, 0 < h n)
    (hp : ∀ᶠ n in atTop, ∃ r : Site → ℤ, (p n).Plane (b n) (c n) (d n) r)
    (v : ℕ → Site) (hv : v ∈ ({b,c,d} : Finset (ℕ → Site))) :
    Tendsto (fun n => (p n).linear (K n) (v n) / h n) atTop (𝓝 0) := by
  have hm (n : ℕ) : v n ∈ ({b n,c n,d n} : Finset Site) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
    rcases hv with rfl | rfl | rfl <;> simp
  obtain ⟨l,L,hl,hlL,hq⟩ := q.six.apart
  let t (n : ℕ) := pair (K n) (v n) ((p n).mirror (v n)) / h n
  apply reflected_zero (triple := t) (C := A / l + 1) (q.single_zero hc)
  · filter_upwards [hq, hc l L 1 hl hlL one_pos] with n hn he
    obtain ⟨hy, hz, hne⟩ := Probe.six_pair hn.1 (v n) (hm n)
    obtain ⟨hd,hD⟩ := hn.2 _ hy _ hz hne
    have hu := (abs_lt.mp (he _ _ hd hD)).2
    unfold t
    linarith [div_le_div_of_nonneg_left ha.le hl hd]
  · filter_upwards [hk,hp] with n kn pn
    obtain ⟨r, hr⟩ := pn
    exact div_nonneg ((p n).schwarz kn _ _ _ hr).1 (hs n).le
  · filter_upwards [hk,hp] with n kn pn
    obtain ⟨r, hr⟩ := pn
    have hy : r (v n) ≤ 0 := by
      have hvn := hm n
      simp only [Finset.mem_insert, Finset.mem_singleton] at hvn
      rcases hvn with e | e | e
      · rw [e]; exact hr.marks.1
      · rw [e]; exact hr.marks.2.1
      · rw [e]; exact hr.marks.2.2
    unfold t
    rw [div_pow, div_mul_div_comm, ← sq (h n)]
    exact div_le_div_of_nonneg_right ((p n).linear_schwarz kn hr _ hy) (sq_nonneg _)

end StrictIsing.Cubic
