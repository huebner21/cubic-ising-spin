import StrictIsing.PatchGrid

/-! Initial and terminal geometry for rounded finite walks. -/
noncomputable section
namespace StrictIsing.Cubic.Quad.Mesh
open Finset IsingModel.Ambient
open scoped Classical

variable {δ T R : ℝ} {N : ℕ} (H : Mesh δ T N R)
include H

theorem inside : lattice R start ∈ core R := by
  have hp := H.pos
  have hr := H.hr
  have hb : (⌊R * (3/16)⌋ : ℤ) ≤ ⌊R/4⌋₊ := by
    have hc : R * (3/16) ≤ R/4 := by linarith
    have he := Int.floor_mono hc
    rwa [Int.natCast_floor_eq_floor (by positivity : 0 ≤ R/4)]
  have hlo : R/8 ≤ (⌊R * (3/16)⌋ : ℤ) := by linarith [Int.lt_floor_add_one (R * (3/16))]
  have hn : (0 : ℤ) ≤ ⌊R * (3/16)⌋ := Int.floor_nonneg.mpr (by positivity)
  refine mem_filter.mpr ⟨mem_cubicBox.mpr ?_,?_⟩
  · intro j
    by_cases hj : j = 0
    · simp only [lattice,start,hj,if_true]
      constructor <;> omega
    · simp [lattice,start,hj]
  · simpa only [lattice,start,if_true] using hlo

theorem scaled_bound {u : Pt} (hu : ∀ j, |u j| ≤ 3/16 + (N:ℝ)*T/4) (j : Fin 3) :
    |(lattice R u j : ℝ)| ≤ width T N * R := by
  have hf := H.fine
  have hd := H.hδ
  have ha := abs_le.mp (hu j)
  have hb := abs_le.mp (rounding H.pos u j)
  have ht : 0 ≤ T := by linarith [H.ht]
  have hw : |realPoint R (lattice R u) j| ≤ width T N := by
    unfold width
    exact abs_le.mpr ⟨by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) N) ht],
      by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) N) ht]⟩
  unfold realPoint at hw
  rw [abs_div,abs_of_pos H.pos] at hw
  exact (div_le_iff₀ H.pos).mp hw

omit H in
theorem box_mem {z : Site} (hz : ∀ j, |(z j : ℝ)| ≤ width T N * R) : z ∈ sites T N R := by
  apply mem_cubicBox.mpr
  intro j
  have h := abs_le.mp ((hz j).trans (Nat.le_ceil _))
  exact_mod_cast h

theorem trans_coord (u : Pt) :
    ∃ j : Fin 3, j ≠ 2 ∧ 2/3 * rho u - δ/16 ≤ |(lattice R u j : ℝ)| / R := by
  obtain ⟨j,hj,h⟩ : ∃ j : Fin 3, j ≠ 2 ∧ 2/3 * rho u ≤ |u j| := by
    rcases dominant u with a|b
    · exact ⟨0,by decide,a⟩
    · exact ⟨1,by decide,b⟩
  refine ⟨j,hj,?_⟩
  rw [show |(lattice R u j : ℝ)| / R = |(lattice R u j : ℝ) / R| by rw [abs_div,abs_of_pos H.pos]]
  change _ ≤ |realPoint R (lattice R u) j|
  have e := abs_le.mp (rounding H.pos u j)
  rcases le_abs.mp h with k|k
  · exact le_trans (by linarith [H.fine]) (le_abs_self _)
  · exact le_trans (by linarith [H.fine]) (neg_le_abs _)

theorem high {u : Pt} (hu : T ≤ rho u) :
    ∃ j : Fin 3, j ≠ 2 ∧ T/2 ≤ |(lattice R u j : ℝ)| / R := by
  obtain ⟨j,hj,h⟩ := H.trans_coord u
  exact ⟨j,hj,by linarith [H.hδ,H.ht]⟩

theorem upper_separation {x y : Site}
    (hx : ∀ j, |(x j : ℝ)| ≤ width T N * R)
    (hy : ∀ j, |(y j : ℝ)| ≤ width T N * R) : separation x y R ≤ 8*width T N := by
  have hw := H.wide
  have hr := H.pos
  have hv (j : Fin 3) : ((x j : ℝ) - y j)^2 ≤ (2*width T N * R)^2 := by
    apply sq_le_sq' <;> linarith [abs_le.mp (hx j),abs_le.mp (hy j)]
  unfold separation
  rw [div_le_iff₀ hr]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, (sum_le_sum (s := Finset.univ)
    (fun j _ => hv j)).trans ?_⟩
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  linarith [sq_nonneg (width T N * R)]

theorem away {u : Pt} (hl : 3*δ/4 ≤ rho u)
    (hu : ∀ j, |u j| ≤ 3/16 + (N:ℝ)*T/4) :
    lattice R u ≠ -third R ∧ lattice R u ≠ 0 ∧ lattice R u ≠ third R ∧
       farRadius R (lattice R u) ≤ 8*width T N := by
  obtain ⟨j,hj,h⟩ := H.trans_coord u
  have hn : lattice R u j ≠ 0 := by
    intro he
    rw [he, Int.cast_zero,abs_zero,zero_div] at h
    linarith [H.hd]
  have hb (i : Fin 3) : |(third R i : ℝ)| ≤ width T N * R := by
    have hr := H.pos
    have hw := H.wide
    have he : R ≤ width T N * R := le_mul_of_one_le_left hr.le (by linarith)
    unfold third
    split
    · simpa using (Nat.floor_le hr.le).trans he
    · simpa using hr.le.trans he
  refine ⟨fun h => hn (by rw [h]; simp [third,hj]),fun h => hn (by rw [h]; rfl),
    fun h => hn (by rw [h]; simp [third,hj]),max_le ?_ (H.upper_separation (H.scaled_bound hu) hb)⟩
  exact H.upper_separation (H.scaled_bound hu) (by intro i; simpa using hb i)

end StrictIsing.Cubic.Quad.Mesh
