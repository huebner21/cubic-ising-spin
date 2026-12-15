/-
Adapted from Tzu Chen Huang, ising-fourth-cumulant,
25d4b98ded2f2e8093a53fb0a7ac6d5cbd1ff416, lean/HigherVoa/Ising.
Apache-2.0. See third_party/Huang/LICENSE and third_party/Huang/README.md.
Modified for Lean 4.29.0, combined modules and adjusted imports and proofs.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Sym
import Mathlib.Data.Finset.Interval
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Logic.Relation
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! ## Basic -/
section
/-!
# The zero-field Ising model on a finite set of sites

Section 1.1 sets the conventions for spins and couplings. This file proves
the parity expansion (5) and the nonnegativity of spin moments.

The sites form a type `V`, which may be infinite. A model lives on a finite
set `Λ` of sites with a coupling `K e` for each unordered pair `e`. The pairs
of distinct sites of `Λ` are the edges, so a missing edge is a zero coupling.
A spin configuration on `Λ` is given by its set `S ⊆ Λ` of down spins.

## Main definitions

* `Ising.spin`, `Ising.bond`, `Ising.energy`: spins, edge products and
  `∑_e K_e σ_x σ_y`.
* `Ising.spinSum K Λ A`: the unnormalized sum `∑_σ σ_A exp (∑_e K_e σ_x σ_y)`.
* `Ising.corr K Λ A`: the Gibbs expectation of `σ_A = ∏_{x ∈ A} σ_x` on `Λ`
  with free boundary. It is zero when `A` is not contained in `Λ`.
* `Ising.bdry F`: the sites of odd degree in a set `F` of edges.
* `Ising.htSum K Λ A`: the sum over edge sets `F` with `bdry F = A` of
  `∏_{e ∈ F} sinh K_e ∏_{e ∉ F} cosh K_e`.

## Main statements

* `Ising.spinSum_eq_htSum`: `spinSum K Λ A = 2 ^ #Λ * htSum K Λ A`. Summing
  a current over its multiplicities at fixed parities turns (5) of the
  manuscript into this finite identity.
* `Ising.corr_nonneg`: Griffiths' first inequality at zero field.
-/


noncomputable section

open Finset

namespace HigherVoa.Ising

variable {V : Type*} [DecidableEq V]

/-! ### Spins and the Gibbs state -/

/-- The spin at `x` in the configuration whose set of down spins is `S`. -/
def spin (S : Finset V) (x : V) : ℝ := if x ∈ S then -1 else 1

/-- The product of the two spins at the ends of an unordered pair. -/
def bond (S : Finset V) (e : Sym2 V) : ℝ :=
  Sym2.lift ⟨fun x y => spin S x * spin S y, fun _ _ => mul_comm _ _⟩ e

/-- The edges on `Λ`: the unordered pairs of distinct sites of `Λ`. -/
def edges (Λ : Finset V) : Finset (Sym2 V) := {e ∈ Λ.sym2 | ¬ e.IsDiag}

/-- The exponent `∑_e K_e σ_x σ_y` of the Gibbs weight of the configuration
`S` on `Λ`. The inverse temperature is part of `K`. -/
def energy (K : Sym2 V → ℝ) (Λ S : Finset V) : ℝ := ∑ e ∈ edges Λ, K e * bond S e

/-- The unnormalized sum `∑_σ σ_A exp (∑_e K_e σ_x σ_y)` over the spin
configurations on `Λ`. -/
def spinSum (K : Sym2 V → ℝ) (Λ A : Finset V) : ℝ :=
  ∑ S ∈ Λ.powerset, (∏ x ∈ A, spin S x) * Real.exp (energy K Λ S)

/-- The expectation of `∏_{x ∈ A} σ_x` in the zero-field Gibbs state on `Λ`
with free boundary. A moment with an argument outside `Λ` is zero. -/
def corr (K : Sym2 V → ℝ) (Λ A : Finset V) : ℝ :=
  if A ⊆ Λ then spinSum K Λ A / spinSum K Λ ∅ else 0

theorem spin_eq_one_or (S : Finset V) (x : V) : spin S x = 1 ∨ spin S x = -1 := by
  unfold spin; split_ifs <;> simp

theorem spin_of_mem {S : Finset V} {x : V} (h : x ∈ S) : spin S x = -1 := by
  simp [spin, h]

theorem spin_of_notMem {S : Finset V} {x : V} (h : x ∉ S) : spin S x = 1 := by
  simp [spin, h]

@[simp] theorem bond_mk (S : Finset V) (x y : V) : bond S s(x, y) = spin S x * spin S y := rfl

theorem bond_eq_one_or (S : Finset V) (e : Sym2 V) : bond S e = 1 ∨ bond S e = -1 := by
  induction e using Sym2.ind with
  | _ x y =>
    rcases spin_eq_one_or S x with hx | hx <;> rcases spin_eq_one_or S y with hy | hy <;>
      simp [hx, hy]

theorem abs_prod_spin (S A : Finset V) : |∏ x ∈ A, spin S x| = 1 := by
  rw [Finset.abs_prod]
  exact Finset.prod_eq_one fun x _ => by rcases spin_eq_one_or S x with h | h <;> simp [h]

theorem mk_mem_edges {Λ : Finset V} {x y : V} : s(x, y) ∈ edges Λ ↔ x ∈ Λ ∧ y ∈ Λ ∧ x ≠ y := by
  simp [edges, and_assoc]

theorem mem_of_mem_edges {Λ : Finset V} {e : Sym2 V} (he : e ∈ edges Λ) {x : V} (hx : x ∈ e) :
    x ∈ Λ :=
  mem_sym2_iff.mp (mem_filter.mp he).1 x hx

theorem edges_mono {Λ Λ' : Finset V} (h : Λ ⊆ Λ') : edges Λ ⊆ edges Λ' := by
  intro e he
  rw [edges, mem_filter] at he ⊢
  exact ⟨sym2_mono h he.1, he.2⟩

theorem spinSum_empty_pos (K : Sym2 V → ℝ) (Λ : Finset V) : 0 < spinSum K Λ ∅ := by
  unfold spinSum
  refine Finset.sum_pos (fun S _ => ?_) ⟨∅, empty_mem_powerset Λ⟩
  simpa using Real.exp_pos _

theorem corr_empty (K : Sym2 V → ℝ) (Λ : Finset V) : corr K Λ ∅ = 1 := by
  simp [corr, (spinSum_empty_pos K Λ).ne']

theorem corr_of_subset (K : Sym2 V → ℝ) {Λ A : Finset V} (h : A ⊆ Λ) :
    corr K Λ A = spinSum K Λ A / spinSum K Λ ∅ := by
  simp [corr, h]

/-- The convention outside the region: a correlation of spins that are not
all in `Λ` is zero. -/
theorem corr_of_not_subset (K : Sym2 V → ℝ) {Λ A : Finset V} (h : ¬ A ⊆ Λ) : corr K Λ A = 0 := by
  simp [corr, h]

theorem abs_corr_le_one (K : Sym2 V → ℝ) (Λ A : Finset V) : |corr K Λ A| ≤ 1 := by
  unfold corr
  split_ifs
  · rw [abs_div, abs_of_pos (spinSum_empty_pos K Λ), div_le_one (spinSum_empty_pos K Λ)]
    unfold spinSum
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun S _ => ?_)
    simp only [abs_mul, abs_prod_spin, Finset.prod_empty, one_mul, abs_of_pos (Real.exp_pos _),
      le_refl]
  · simp

/-! ### Edge sets and their odd sites -/

/-- The number of edges of `F` at the site `x`. -/
def deg (F : Finset (Sym2 V)) (x : V) : ℕ := #{e ∈ F | x ∈ e}

/-- The sites of odd degree in the edge set `F`. -/
def bdry (F : Finset (Sym2 V)) : Finset V := {x ∈ F.biUnion Sym2.toFinset | Odd (deg F x)}

theorem mem_bdry {F : Finset (Sym2 V)} {x : V} : x ∈ bdry F ↔ Odd (deg F x) := by
  rw [bdry, mem_filter, and_iff_right_iff_imp]
  intro h
  have hpos : 0 < deg F x := h.pos
  obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
  rw [mem_filter] at he
  exact mem_biUnion.mpr ⟨e, he.1, Sym2.mem_toFinset.mpr he.2⟩

theorem deg_eq_zero {Λ : Finset V} {F : Finset (Sym2 V)} (hF : F ⊆ edges Λ) {x : V}
    (hx : x ∉ Λ) : deg F x = 0 := by
  rw [deg, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun e he hxe => hx (mem_of_mem_edges (hF he) hxe)

theorem bdry_subset {Λ : Finset V} {F : Finset (Sym2 V)} (hF : F ⊆ edges Λ) : bdry F ⊆ Λ := by
  intro x hx
  by_contra hxΛ
  rw [mem_bdry, deg_eq_zero hF hxΛ] at hx
  exact Nat.not_odd_zero hx

@[simp] theorem bdry_empty : bdry (∅ : Finset (Sym2 V)) = ∅ := by
  ext x; simp [mem_bdry, deg]

/-! ### The sum over spins of a product of spins and edge products -/

theorem bond_eq_prod {Λ : Finset V} (S : Finset V) {e : Sym2 V} (he : e ∈ edges Λ) :
    bond S e = ∏ x ∈ Λ, if x ∈ e then spin S x else 1 := by
  induction e using Sym2.ind with
  | _ a b =>
    obtain ⟨ha, hb, hab⟩ := mk_mem_edges.mp he
    have hfilter : {x ∈ Λ | x ∈ s(a, b)} = {a, b} := by
      ext x
      simp only [mem_filter, Sym2.mem_iff, mem_insert, mem_singleton]
      constructor
      · exact fun h => h.2
      · rintro (rfl | rfl)
        · exact ⟨ha, Or.inl rfl⟩
        · exact ⟨hb, Or.inr rfl⟩
    rw [← Finset.prod_filter, hfilter, Finset.prod_pair hab, bond_mk]

theorem prod_bond {Λ : Finset V} (S : Finset V) {F : Finset (Sym2 V)} (hF : F ⊆ edges Λ) :
    ∏ e ∈ F, bond S e = ∏ x ∈ Λ, spin S x ^ deg F x := by
  calc ∏ e ∈ F, bond S e
      = ∏ e ∈ F, ∏ x ∈ Λ, if x ∈ e then spin S x else 1 :=
        Finset.prod_congr rfl fun e he => bond_eq_prod S (hF he)
    _ = ∏ x ∈ Λ, ∏ e ∈ F, if x ∈ e then spin S x else 1 := Finset.prod_comm
    _ = ∏ x ∈ Λ, spin S x ^ deg F x := by
        refine Finset.prod_congr rfl fun x _ => ?_
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, deg]

theorem prod_spin_eq {Λ A : Finset V} (S : Finset V) (hA : A ⊆ Λ) :
    ∏ x ∈ A, spin S x = ∏ x ∈ Λ, spin S x ^ (if x ∈ A then 1 else 0) := by
  have h : ∀ x ∈ Λ, spin S x ^ (if x ∈ A then 1 else 0) = if x ∈ A then spin S x else 1 := by
    intro x _; split_ifs <;> simp
  rw [Finset.prod_congr rfl h, ← Finset.prod_filter, Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.mpr hA]

/-- Summing a monomial in the spins over all configurations on `Λ`. -/
theorem sum_prod_spin_pow (Λ : Finset V) (n : V → ℕ) :
    ∑ S ∈ Λ.powerset, ∏ x ∈ Λ, spin S x ^ n x = ∏ x ∈ Λ, ((-1 : ℝ) ^ n x + 1) := by
  rw [Finset.prod_add]
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [mem_powerset] at hS
  have h1 : ∏ x ∈ Λ \ S, spin S x ^ n x = 1 :=
    Finset.prod_eq_one fun x hx => by rw [spin_of_notMem (mem_sdiff.mp hx).2, one_pow]
  have h2 : ∏ x ∈ S, spin S x ^ n x = ∏ x ∈ S, (-1 : ℝ) ^ n x :=
    Finset.prod_congr rfl fun x hx => by rw [spin_of_mem hx]
  rw [Finset.prod_const_one, mul_one, ← Finset.prod_sdiff hS, h1, h2, one_mul]

omit [DecidableEq V] in
theorem prod_neg_one_pow_add_one (Λ : Finset V) (n : V → ℕ) :
    ∏ x ∈ Λ, ((-1 : ℝ) ^ n x + 1) = if ∀ x ∈ Λ, Even (n x) then 2 ^ #Λ else 0 := by
  split_ifs with h
  · rw [Finset.prod_congr rfl fun x hx => by rw [(h x hx).neg_one_pow], Finset.prod_const]
    norm_num
  · push Not at h
    obtain ⟨x, hx, hodd⟩ := h
    refine Finset.prod_eq_zero hx ?_
    rw [(Nat.not_even_iff_odd.mp hodd).neg_one_pow]
    norm_num

theorem forall_even_iff_bdry_eq {Λ A : Finset V} {F : Finset (Sym2 V)} (hA : A ⊆ Λ)
    (hF : F ⊆ edges Λ) :
    (∀ x ∈ Λ, Even (deg F x + if x ∈ A then 1 else 0)) ↔ bdry F = A := by
  constructor
  · intro h
    ext x
    rw [mem_bdry]
    by_cases hx : x ∈ Λ
    · have hx' := h x hx
      by_cases hxA : x ∈ A
      · simp only [hxA, ite_true, Nat.even_add_one, Nat.not_even_iff_odd] at hx'
        exact iff_of_true hx' hxA
      · simp only [hxA, ite_false, add_zero] at hx'
        exact iff_of_false (Nat.not_odd_iff_even.mpr hx') hxA
    · rw [deg_eq_zero hF hx]
      exact iff_of_false Nat.not_odd_zero fun hxA => hx (hA hxA)
  · rintro rfl x _
    by_cases hxA : x ∈ bdry F
    · simp only [hxA, ite_true, Nat.even_add_one, Nat.not_even_iff_odd]
      exact mem_bdry.mp hxA
    · simp only [hxA, ite_false, add_zero, ← Nat.not_odd_iff_even]
      exact fun h => hxA (mem_bdry.mpr h)

/-- The sum over spin configurations of `σ_A ∏_{e ∈ F} σ_x σ_y` is `2 ^ #Λ`
when `A` is the set of odd sites of `F`, and zero otherwise. -/
theorem sum_spin_mul_bond {Λ A : Finset V} {F : Finset (Sym2 V)} (hA : A ⊆ Λ)
    (hF : F ⊆ edges Λ) :
    ∑ S ∈ Λ.powerset, (∏ x ∈ A, spin S x) * ∏ e ∈ F, bond S e =
      if bdry F = A then 2 ^ #Λ else 0 := by
  have h : ∀ S ∈ Λ.powerset, (∏ x ∈ A, spin S x) * ∏ e ∈ F, bond S e =
      ∏ x ∈ Λ, spin S x ^ (deg F x + if x ∈ A then 1 else 0) := by
    intro S _
    rw [prod_spin_eq S hA, prod_bond S hF, mul_comm, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun x _ => (pow_add _ _ _).symm
  rw [Finset.sum_congr rfl h, sum_prod_spin_pow, prod_neg_one_pow_add_one]
  simp only [forall_even_iff_bdry_eq hA hF]

/-! ### The expansion in edge parities -/

/-- The weight `∏_{e ∈ F} sinh K_e ∏_{e ∈ E \ F} cosh K_e` of the set `F` of
edges of odd multiplicity. -/
def htWeight (K : Sym2 V → ℝ) (E F : Finset (Sym2 V)) : ℝ :=
  (∏ e ∈ F, Real.sinh (K e)) * ∏ e ∈ E \ F, Real.cosh (K e)

/-- The sum of `htWeight` over the edge sets on `Λ` whose odd sites are `A`. -/
def htSum (K : Sym2 V → ℝ) (Λ A : Finset V) : ℝ :=
  ∑ F ∈ (edges Λ).powerset with bdry F = A, htWeight K (edges Λ) F

theorem exp_mul_bond (k : ℝ) (S : Finset V) (e : Sym2 V) :
    Real.exp (k * bond S e) = bond S e * Real.sinh k + Real.cosh k := by
  rcases bond_eq_one_or S e with h | h
  · rw [h, mul_one, one_mul, add_comm, Real.cosh_add_sinh]
  · rw [h, mul_neg_one, neg_one_mul, add_comm, ← sub_eq_add_neg, Real.cosh_sub_sinh]

/-- Equation (5) of the manuscript after summing each multiplicity at fixed
parity: `∑_σ σ_A exp (∑_e K_e σ_x σ_y) = 2 ^ #Λ ∑_{∂F = A} ∏_F sinh K_e ∏_{F^c} cosh K_e`. -/
theorem spinSum_eq_htSum (K : Sym2 V → ℝ) {Λ A : Finset V} (hA : A ⊆ Λ) :
    spinSum K Λ A = 2 ^ #Λ * htSum K Λ A := by
  have hexp : ∀ S, Real.exp (energy K Λ S) = ∑ F ∈ (edges Λ).powerset,
      (∏ e ∈ F, bond S e * Real.sinh (K e)) * ∏ e ∈ edges Λ \ F, Real.cosh (K e) := by
    intro S
    rw [energy, Real.exp_sum, ← Finset.prod_add]
    exact Finset.prod_congr rfl fun e _ => exp_mul_bond _ _ _
  have hterm : ∀ S F, (∏ x ∈ A, spin S x) *
      ((∏ e ∈ F, bond S e * Real.sinh (K e)) * ∏ e ∈ edges Λ \ F, Real.cosh (K e)) =
      ((∏ x ∈ A, spin S x) * ∏ e ∈ F, bond S e) * htWeight K (edges Λ) F := by
    intro S F
    rw [Finset.prod_mul_distrib, htWeight]
    ring
  unfold spinSum htSum
  simp_rw [hexp, Finset.mul_sum, hterm]
  rw [Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl fun F hF => ?_
  rw [← Finset.sum_mul, sum_spin_mul_bond hA (mem_powerset.mp hF)]
  split_ifs <;> ring

theorem htWeight_nonneg {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (E F : Finset (Sym2 V)) :
    0 ≤ htWeight K E F :=
  mul_nonneg (Finset.prod_nonneg fun e _ => Real.sinh_nonneg_iff.mpr (hK e))
    (Finset.prod_nonneg fun _ _ => (Real.cosh_pos _).le)

theorem htSum_nonneg {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (Λ A : Finset V) :
    0 ≤ htSum K Λ A :=
  Finset.sum_nonneg fun _ _ => htWeight_nonneg hK _ _

theorem htSum_empty_pos (K : Sym2 V → ℝ) (Λ : Finset V) : 0 < htSum K Λ ∅ := by
  have h := spinSum_empty_pos K Λ
  rw [spinSum_eq_htSum K (empty_subset Λ)] at h
  exact (mul_pos_iff_of_pos_left (by positivity)).mp h

/-- The Gibbs expectation of a product of spins as a ratio of sums over edge
sets with prescribed odd sites. -/
theorem corr_eq_htSum (K : Sym2 V → ℝ) {Λ A : Finset V} (hA : A ⊆ Λ) :
    corr K Λ A = htSum K Λ A / htSum K Λ ∅ := by
  have h2 : (2 : ℝ) ^ #Λ ≠ 0 := by positivity
  simp only [corr, hA, ite_true]
  rw [spinSum_eq_htSum K hA, spinSum_eq_htSum K (empty_subset Λ), mul_div_mul_left _ _ h2]

/-- **Griffiths' first inequality** at zero field: with nonnegative couplings
every product of spins has a nonnegative expectation. -/
theorem corr_nonneg {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (Λ A : Finset V) : 0 ≤ corr K Λ A := by
  by_cases hA : A ⊆ Λ
  · rw [corr_eq_htSum K hA]
    exact div_nonneg (htSum_nonneg hK Λ A) (htSum_empty_pos K Λ).le
  · simp [corr, hA]

theorem corr_le_one (K : Sym2 V → ℝ) (Λ A : Finset V) : corr K Λ A ≤ 1 :=
  (le_abs_self _).trans (abs_corr_le_one K Λ A)

end HigherVoa.Ising
end

/-! ## Switching -/
section
/-!
# Two currents and the switching lemma

Section 2.1 for two colours, with each multiplicity summed at fixed parity.

For two currents on the same edges, let `H` be the set of edges that carry a
positive total and `F₁, F₂ ⊆ H` the sets of edges of odd multiplicity in each
current. Summing the multiplicities gives the edge `e ∈ H` the weight
`sinh K_e cosh K_e` when `e` lies in exactly one of `F₁, F₂` and
`(sinh K_e)^2` otherwise, because `(cosh K)^2 - 1 = (sinh K)^2`. So the
weight depends on `F₁, F₂` only through `F₁ ∆ F₂`. Adding a fixed
`F₀ ⊆ H` to both `F₁` and `F₂` then preserves the weight and adds the odd
sites of `F₀` to both sets of sources. This is the switching lemma.

## Main statements

* `Ising.bdry_symmDiff`: the odd sites of a symmetric difference.
* `Ising.htSum_mul_htSum`: the product of two spin sums as a sum over
  `(H, F₁, F₂)`.
* `Ising.dcInner_switch`: the switching lemma at a fixed occupied set `H`.
* `Ising.corr_mul_le`: Griffiths' second inequality at zero field,
  `⟨σ_A⟩⟨σ_B⟩ ≤ ⟨σ_A σ_B⟩`.
-/


noncomputable section

open Finset
open scoped symmDiff

namespace HigherVoa.Ising

variable {V : Type*} [DecidableEq V]

/-! ### Odd sites of a symmetric difference -/

theorem deg_union {F F' : Finset (Sym2 V)} (h : Disjoint F F') (x : V) :
    deg (F ∪ F') x = deg F x + deg F' x := by
  unfold deg
  rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter h)]

theorem deg_symmDiff_add (F F' : Finset (Sym2 V)) (x : V) :
    deg (F ∆ F') x + 2 * deg (F ∩ F') x = deg F x + deg F' x := by
  have h1 : deg F x = deg (F \ F') x + deg (F ∩ F') x := by
    rw [← deg_union (Finset.disjoint_sdiff_inter F F'), Finset.sdiff_union_inter]
  have h2 : deg F' x = deg (F' \ F) x + deg (F ∩ F') x := by
    rw [Finset.inter_comm, ← deg_union (Finset.disjoint_sdiff_inter F' F), Finset.sdiff_union_inter]
  have h3 : deg (F ∆ F') x = deg (F \ F') x + deg (F' \ F) x := by
    rw [symmDiff_def, Finset.sup_eq_union, deg_union disjoint_sdiff_sdiff]
  omega

/-- The odd sites of `F ∆ F'` are the symmetric difference of the odd sites
of `F` and of `F'`. -/
theorem bdry_symmDiff (F F' : Finset (Sym2 V)) : bdry (F ∆ F') = bdry F ∆ bdry F' := by
  ext x
  have h := deg_symmDiff_add F F' x
  simp only [mem_bdry, mem_symmDiff, Nat.odd_iff]
  omega

theorem symmDiff_symmDiff_symmDiff_right (X Y Z : Finset (Sym2 V)) :
    (X ∆ Z) ∆ (Y ∆ Z) = X ∆ Y := by
  ext e
  simp only [mem_symmDiff]
  tauto

/-! ### The weight of two currents -/

/-- The weight of the occupied set `H` when `Q ⊆ H` is the set of edges on
which the two currents have different parities. -/
def dcWeight (K : Sym2 V → ℝ) (H Q : Finset (Sym2 V)) : ℝ :=
  (∏ e ∈ Q, Real.sinh (K e) * Real.cosh (K e)) * ∏ e ∈ H \ Q, Real.sinh (K e) ^ 2

/-- The total weight of the pairs of currents with occupied set `H` and
sources `A` and `B`. -/
def dcInner (K : Sym2 V → ℝ) (H : Finset (Sym2 V)) (A B : Finset V) : ℝ :=
  ∑ F₁ ∈ H.powerset with bdry F₁ = A, ∑ F₂ ∈ H.powerset with bdry F₂ = B, dcWeight K H (F₁ ∆ F₂)

/-- The sum over pairs of currents on `Λ` with sources `A` and `B` of a
function `Φ` of the occupied set. -/
def dcSum (K : Sym2 V → ℝ) (Λ : Finset V) (Φ : Finset (Sym2 V) → ℝ) (A B : Finset V) : ℝ :=
  ∑ H ∈ (edges Λ).powerset, Φ H * dcInner K H A B

theorem dcWeight_nonneg {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (H Q : Finset (Sym2 V)) :
    0 ≤ dcWeight K H Q :=
  mul_nonneg
    (Finset.prod_nonneg fun e _ =>
      mul_nonneg (Real.sinh_nonneg_iff.mpr (hK e)) (Real.cosh_pos _).le)
    (Finset.prod_nonneg fun _ _ => sq_nonneg _)

theorem dcInner_nonneg {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (H : Finset (Sym2 V))
    (A B : Finset V) : 0 ≤ dcInner K H A B :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => dcWeight_nonneg hK _ _

/-- An occupied set with an edge of zero coupling has zero weight. -/
theorem dcWeight_eq_zero_of_coupling {K : Sym2 V → ℝ} {H : Finset (Sym2 V)} {e : Sym2 V}
    (he : e ∈ H) (hKe : K e = 0) (Q : Finset (Sym2 V)) : dcWeight K H Q = 0 := by
  unfold dcWeight
  by_cases heQ : e ∈ Q
  · rw [Finset.prod_eq_zero heQ (by simp [hKe]), zero_mul]
  · rw [Finset.prod_eq_zero (i := e) (mem_sdiff.mpr ⟨he, heQ⟩) (by simp [hKe]), mul_zero]

/-- The pairs of currents whose occupied set has an edge of zero coupling
have zero total weight. Sums over occupied sets are therefore sums over the
sets of edges of nonzero coupling. -/
theorem dcInner_eq_zero_of_coupling {K : Sym2 V → ℝ} {H : Finset (Sym2 V)} {e : Sym2 V}
    (he : e ∈ H) (hKe : K e = 0) (A B : Finset V) : dcInner K H A B = 0 :=
  Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
    dcWeight_eq_zero_of_coupling he hKe _

/-- The product of the weights of two parity sets is the sum of the
two-current weights over the occupied sets that contain both. -/
theorem htWeight_mul_htWeight (K : Sym2 V → ℝ) {E F₁ F₂ : Finset (Sym2 V)} (h₁ : F₁ ⊆ E)
    (h₂ : F₂ ⊆ E) :
    htWeight K E F₁ * htWeight K E F₂ = ∑ H ∈ Icc (F₁ ∪ F₂) E, dcWeight K H (F₁ ∆ F₂) := by
  have hU : F₁ ∪ F₂ ⊆ E := union_subset h₁ h₂
  have hinj : ∀ T ∈ (E \ (F₁ ∪ F₂)).powerset, ∀ T' ∈ (E \ (F₁ ∪ F₂)).powerset,
      F₁ ∪ F₂ ∪ T = F₁ ∪ F₂ ∪ T' → T = T' := by
    intro T hT T' hT' h
    have hd : Disjoint (F₁ ∪ F₂) T :=
      (disjoint_sdiff_self_right (x := F₁ ∪ F₂) (y := E)).mono_right (mem_powerset.mp hT)
    have hd' : Disjoint (F₁ ∪ F₂) T' :=
      (disjoint_sdiff_self_right (x := F₁ ∪ F₂) (y := E)).mono_right (mem_powerset.mp hT')
    rw [← union_sdiff_cancel_left hd, ← union_sdiff_cancel_left hd', h]
  have hterm : ∀ T ∈ (E \ (F₁ ∪ F₂)).powerset, dcWeight K (F₁ ∪ F₂ ∪ T) (F₁ ∆ F₂) =
      (∏ e ∈ F₁ ∆ F₂, Real.sinh (K e) * Real.cosh (K e)) *
        (∏ e ∈ F₁ ∩ F₂, Real.sinh (K e) ^ 2) * ∏ e ∈ T, Real.sinh (K e) ^ 2 := by
    intro T hT
    have hTE := mem_powerset.mp hT
    have hsd : (F₁ ∪ F₂ ∪ T) \ (F₁ ∆ F₂) = F₁ ∩ F₂ ∪ T := by
      ext e
      have := @hTE e
      simp only [mem_sdiff, mem_union, mem_symmDiff, mem_inter] at this ⊢
      tauto
    have hdisj : Disjoint (F₁ ∩ F₂) T := by
      rw [Finset.disjoint_left]
      intro e he heT
      have := hTE heT
      simp only [mem_sdiff, mem_union, mem_inter] at this he
      tauto
    rw [dcWeight, hsd, Finset.prod_union hdisj, mul_assoc]
  rw [Icc_eq_image_powerset hU, Finset.sum_image hinj, Finset.sum_congr rfl hterm,
    ← Finset.mul_sum, ← Finset.prod_one_add]
  -- Both sides are now products over subsets of `E`; compare them edge by edge.
  have key : ∀ (T : Finset (Sym2 V)) (f : Sym2 V → ℝ), T ⊆ E →
      ∏ e ∈ T, f e = ∏ e ∈ E, if e ∈ T then f e else 1 := by
    intro T f hT
    rw [Finset.prod_ite_mem, Finset.inter_eq_right.mpr hT]
  rw [htWeight, htWeight, key F₁ _ h₁, key F₂ _ h₂, key (E \ F₁) _ sdiff_subset,
    key (E \ F₂) _ sdiff_subset, key (F₁ ∆ F₂) _ (symmDiff_subset_union.trans hU),
    key (F₁ ∩ F₂) _ (inter_subset_left.trans h₁), key (E \ (F₁ ∪ F₂)) _ sdiff_subset,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e he => ?_
  have hc := Real.cosh_sq (K e)
  by_cases he₁ : e ∈ F₁ <;> by_cases he₂ : e ∈ F₂ <;>
    simp only [mem_sdiff, mem_symmDiff, mem_inter, mem_union, he, he₁, he₂, and_true,
      not_true_eq_false, not_false_eq_true, and_false, or_false, false_or, or_self,
      ite_true, ite_false, mul_one, one_mul] <;> nlinarith [hc]

/-- **Two-current expansion.** The product of two spin sums as a sum over the
occupied set `H` and the two parity sets inside it. -/
theorem htSum_mul_htSum (K : Sym2 V → ℝ) (Λ A B : Finset V) :
    htSum K Λ A * htSum K Λ B = dcSum K Λ (fun _ => 1) A B := by
  unfold dcSum dcInner htSum
  simp only [one_mul]
  rw [Finset.sum_mul_sum]
  -- Move the sum over the occupied set inside.
  have hcomm₁ : ∀ g : Finset (Sym2 V) → Finset (Sym2 V) → ℝ,
      ∑ H ∈ (edges Λ).powerset, ∑ F₁ ∈ H.powerset with bdry F₁ = A, g H F₁ =
      ∑ F₁ ∈ (edges Λ).powerset with bdry F₁ = A, ∑ H ∈ Icc F₁ (edges Λ), g H F₁ := by
    intro g
    refine Finset.sum_comm' fun H F₁ => ?_
    simp only [mem_powerset, mem_filter, mem_Icc]
    constructor
    · rintro ⟨hH, hF, hb⟩; exact ⟨⟨hF, hH⟩, hF.trans hH, hb⟩
    · rintro ⟨⟨hF, hH⟩, -, hb⟩; exact ⟨hH, hF, hb⟩
  have hcomm₂ : ∀ (F₁ : Finset (Sym2 V)) (g : Finset (Sym2 V) → Finset (Sym2 V) → ℝ),
      ∑ H ∈ Icc F₁ (edges Λ), ∑ F₂ ∈ H.powerset with bdry F₂ = B, g H F₂ =
      ∑ F₂ ∈ (edges Λ).powerset with bdry F₂ = B, ∑ H ∈ Icc (F₁ ∪ F₂) (edges Λ), g H F₂ := by
    intro F₁ g
    refine Finset.sum_comm' fun H F₂ => ?_
    simp only [mem_powerset, mem_filter, mem_Icc]
    constructor
    · rintro ⟨⟨hF₁, hH⟩, hF₂, hb⟩; exact ⟨⟨Finset.union_subset hF₁ hF₂, hH⟩, hF₂.trans hH, hb⟩
    · rintro ⟨⟨hF, hH⟩, -, hb⟩
      exact ⟨⟨(Finset.subset_union_left.trans hF), hH⟩, Finset.subset_union_right.trans hF, hb⟩
  rw [hcomm₁]
  refine Finset.sum_congr rfl fun F₁ hF₁ => ?_
  rw [hcomm₂]
  refine Finset.sum_congr rfl fun F₂ hF₂ => ?_
  exact htWeight_mul_htWeight K (mem_powerset.mp (mem_filter.mp hF₁).1)
    (mem_powerset.mp (mem_filter.mp hF₂).1)

/-! ### Switching -/

theorem sum_filter_bdry_symmDiff {H F₀ : Finset (Sym2 V)} (h₀ : F₀ ⊆ H) (A : Finset V)
    (f : Finset (Sym2 V) → ℝ) :
    ∑ F ∈ H.powerset with bdry F = A ∆ bdry F₀, f (F ∆ F₀) =
      ∑ F ∈ H.powerset with bdry F = A, f F := by
  refine Finset.sum_nbij' (· ∆ F₀) (· ∆ F₀) ?_ ?_ ?_ ?_ ?_
  · intro F hF
    rw [mem_filter, mem_powerset] at hF ⊢
    refine ⟨symmDiff_subset_union.trans (union_subset hF.1 h₀), ?_⟩
    rw [bdry_symmDiff, hF.2, symmDiff_symmDiff_cancel_right]
  · intro F hF
    rw [mem_filter, mem_powerset] at hF ⊢
    refine ⟨symmDiff_subset_union.trans (union_subset hF.1 h₀), ?_⟩
    rw [bdry_symmDiff, hF.2]
  · intro F _; exact symmDiff_symmDiff_cancel_right _ _
  · intro F _; exact symmDiff_symmDiff_cancel_right _ _
  · intro F _; rfl

/-- **The switching lemma** at a fixed occupied set: adding an edge set
`F₀ ⊆ H` to both parity sets moves the odd sites of `F₀` from one set of
sources to the other without changing the weight. -/
theorem dcInner_switch (K : Sym2 V → ℝ) {H F₀ : Finset (Sym2 V)} (h₀ : F₀ ⊆ H) (A B : Finset V) :
    dcInner K H (A ∆ bdry F₀) (B ∆ bdry F₀) = dcInner K H A B := by
  unfold dcInner
  have h1 : ∀ F₁ : Finset (Sym2 V),
      ∑ F₂ ∈ H.powerset with bdry F₂ = B ∆ bdry F₀, dcWeight K H (F₁ ∆ F₂) =
      ∑ F₂ ∈ H.powerset with bdry F₂ = B, dcWeight K H ((F₁ ∆ F₀) ∆ F₂) := by
    intro F₁
    rw [← sum_filter_bdry_symmDiff h₀ B]
    refine Finset.sum_congr rfl fun F₂ _ => ?_
    rw [symmDiff_symmDiff_symmDiff_right]
  simp_rw [h1]
  exact sum_filter_bdry_symmDiff h₀ A
    (fun F₁ => ∑ F₂ ∈ H.powerset with bdry F₂ = B, dcWeight K H (F₁ ∆ F₂))

theorem dcInner_comm (K : Sym2 V → ℝ) (H : Finset (Sym2 V)) (A B : Finset V) :
    dcInner K H A B = dcInner K H B A := by
  unfold dcInner
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun F₂ _ => Finset.sum_congr rfl fun F₁ _ => ?_
  rw [symmDiff_comm]

/-- The weight of the sources `A, B` at an occupied set `H` is at most that
of the sources `∅, A ∆ B`, with equality when some edge set in `H` has odd
sites `A`. -/
theorem dcInner_le {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (H : Finset (Sym2 V)) (A B : Finset V) :
    dcInner K H A B ≤ dcInner K H ∅ (A ∆ B) := by
  by_cases h : ∃ F₀ ∈ H.powerset, bdry F₀ = A
  · obtain ⟨F₀, hF₀, rfl⟩ := h
    have := dcInner_switch K (mem_powerset.mp hF₀) (bdry F₀) B
    rw [symmDiff_self, Finset.bot_eq_empty, symmDiff_comm B] at this
    exact this.ge
  · have hempty : {F₁ ∈ H.powerset | bdry F₁ = A} = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun F hF hb => h ⟨F, hF, hb⟩
    rw [dcInner, hempty, Finset.sum_empty]
    exact dcInner_nonneg hK _ _ _

theorem htSum_mul_le {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (Λ A B : Finset V) :
    htSum K Λ A * htSum K Λ B ≤ htSum K Λ ∅ * htSum K Λ (A ∆ B) := by
  rw [htSum_mul_htSum, htSum_mul_htSum]
  unfold dcSum
  exact Finset.sum_le_sum fun H _ => by simpa using dcInner_le hK H A B

/-- **Griffiths' second inequality** at zero field:
`⟨σ_A⟩ ⟨σ_B⟩ ≤ ⟨σ_A σ_B⟩`, where `σ_A σ_B = σ_{A ∆ B}`. -/
theorem corr_mul_le {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (Λ A B : Finset V) :
    corr K Λ A * corr K Λ B ≤ corr K Λ (A ∆ B) := by
  by_cases hA : A ⊆ Λ
  · by_cases hB : B ⊆ Λ
    · have hAB : A ∆ B ⊆ Λ := symmDiff_subset_union.trans (union_subset hA hB)
      have h0 := htSum_empty_pos K Λ
      rw [corr_eq_htSum K hA, corr_eq_htSum K hB, corr_eq_htSum K hAB, div_mul_div_comm,
        div_le_div_iff₀ (mul_pos h0 h0) h0]
      nlinarith [htSum_mul_le hK Λ A B, htSum_nonneg hK Λ (A ∆ B)]
    · rw [corr_of_not_subset K hB, mul_zero]
      exact corr_nonneg hK _ _
  · rw [corr_of_not_subset K hA, zero_mul]
    exact corr_nonneg hK _ _

end HigherVoa.Ising
end

/-! ## Connectivity -/
section
/-!
# Connected sites and feasible sources

This is the feasibility statement of Section 2.1 for the visit and
meeting formulas.

A set `A` of sources is feasible in an edge set `H` when some `F ⊆ H` has
odd sites `A`. The manuscript says: `A` is feasible exactly when every
connected component of `H` contains an even number of elements of `A`.

## Main statements

* `Ising.exists_bdry_of_conn`: a chain of edges of `H` from `x` to `y`
  contains an edge set with odd sites `x` and `y`.
* `Ising.even_card_bdry_inter`: the degree sum formula on a union of
  components.
* `Ising.exists_conn_of_mem_bdry`: an odd site of `F ⊆ H` is joined in `H`
  to another odd site of `F`.
* `Ising.exists_bdry_pair_iff`: a pair is feasible in `H` exactly when its
  two sites are joined in `H`.
-/


noncomputable section

open Finset
open scoped symmDiff

namespace HigherVoa.Ising

section Conn

variable {V : Type*}

/-- Two sites are joined in the edge set `H` when a chain of edges of `H`
leads from one to the other. Every site is joined to itself. -/
def Conn (H : Finset (Sym2 V)) (x y : V) : Prop :=
  Relation.ReflTransGen (fun a b => s(a, b) ∈ H) x y

theorem Conn.refl (H : Finset (Sym2 V)) (x : V) : Conn H x x :=
  Relation.ReflTransGen.refl

theorem Conn.trans {H : Finset (Sym2 V)} {x y z : V} (h₁ : Conn H x y) (h₂ : Conn H y z) :
    Conn H x z :=
  Relation.ReflTransGen.trans h₁ h₂

theorem Conn.of_mem {H : Finset (Sym2 V)} {x y : V} (h : s(x, y) ∈ H) : Conn H x y :=
  Relation.ReflTransGen.single h

theorem Conn.symm {H : Finset (Sym2 V)} {x y : V} (h : Conn H x y) : Conn H y x := by
  unfold Conn at h ⊢
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (by rwa [Sym2.eq_swap]) ih

theorem Conn.mono {H H' : Finset (Sym2 V)} (h : H ⊆ H') {x y : V} (hc : Conn H x y) :
    Conn H' x y :=
  Relation.ReflTransGen.mono (fun _ _ hab => h hab) hc

end Conn

variable {V : Type*} [DecidableEq V]

/-! ### From a chain to an edge set -/

theorem bdry_singleton (x y : V) : bdry {s(x, y)} = {x, y} := by
  ext z
  simp only [mem_bdry, deg, Finset.filter_singleton, mem_insert, mem_singleton, ← Sym2.mem_iff]
  split_ifs with hz <;> simp [hz, Nat.odd_iff]

theorem pair_eq_symmDiff {b c : V} (h : b ≠ c) : ({b, c} : Finset V) = {b} ∆ {c} := by
  ext z
  simp only [mem_insert, mem_singleton, mem_symmDiff]
  constructor
  · rintro (rfl | rfl)
    · exact Or.inl ⟨rfl, h⟩
    · exact Or.inr ⟨rfl, fun h' => h h'.symm⟩
  · rintro (⟨h1, -⟩ | ⟨h1, -⟩)
    · exact Or.inl h1
    · exact Or.inr h1

/-- A chain of edges of `H` from `x` to `y` contains a set of edges whose
odd sites are `x` and `y`. -/
theorem exists_bdry_of_conn {H : Finset (Sym2 V)} {x y : V} (h : Conn H x y) :
    ∃ F ∈ H.powerset, bdry F = {x} ∆ {y} := by
  unfold Conn at h
  induction h with
  | refl => exact ⟨∅, empty_mem_powerset H, by rw [bdry_empty, symmDiff_self, Finset.bot_eq_empty]⟩
  | @tail b c _ hbc ih =>
    obtain ⟨F, hF, hb⟩ := ih
    by_cases hbc' : b = c
    · subst hbc'
      exact ⟨F, hF, hb⟩
    · refine ⟨F ∆ {s(b, c)}, ?_, ?_⟩
      · rw [mem_powerset] at hF ⊢
        exact symmDiff_subset_union.trans (union_subset hF (singleton_subset_iff.mpr hbc))
      · rw [bdry_symmDiff, hb, bdry_singleton, pair_eq_symmDiff hbc', symmDiff_assoc,
          symmDiff_symmDiff_cancel_left]

/-! ### The degree sum formula -/

/-- If no edge of `F` leaves the set `C`, then `C` contains an even number
of odd sites of `F`. -/
theorem even_card_bdry_inter {F : Finset (Sym2 V)} (hF : ∀ e ∈ F, ¬ e.IsDiag) {C : Finset V}
    (hC : ∀ x y, s(x, y) ∈ F → (x ∈ C ↔ y ∈ C)) : Even #(bdry F ∩ C) := by
  have h1 : bdry F ∩ C = {x ∈ C | Odd (deg F x)} := by
    ext x
    simp only [mem_inter, mem_bdry, mem_filter]
    tauto
  have h2 : ∑ x ∈ C, deg F x = ∑ e ∈ F, #{x ∈ C | x ∈ e} := by
    simp only [deg, Finset.card_filter]
    exact Finset.sum_comm
  rw [h1, ← Finset.even_sum_iff_even_card_odd, h2, even_iff_two_dvd]
  refine Finset.dvd_sum fun e he => ?_
  rw [← even_iff_two_dvd]
  induction e using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := fun h => hF _ he (Sym2.mk_isDiag_iff.mpr h)
    by_cases ha : a ∈ C
    · have hb : b ∈ C := (hC a b he).mp ha
      have hset : {x ∈ C | x ∈ s(a, b)} = {a, b} := by
        ext x
        simp only [mem_filter, Sym2.mem_iff, mem_insert, mem_singleton]
        constructor
        · exact fun h => h.2
        · rintro (rfl | rfl)
          · exact ⟨ha, Or.inl rfl⟩
          · exact ⟨hb, Or.inr rfl⟩
      rw [hset, Finset.card_pair hab]
      exact even_two
    · have hb : b ∉ C := fun hb => ha ((hC a b he).mpr hb)
      have hset : {x ∈ C | x ∈ s(a, b)} = ∅ := by
        ext x
        simp only [mem_filter, Sym2.mem_iff, notMem_empty, iff_false, not_and]
        rintro hx (rfl | rfl) <;> contradiction
      rw [hset, Finset.card_empty]
      exact Even.zero

/-- An odd site of `F ⊆ H` is joined in `H` to another odd site of `F`. -/
theorem exists_conn_of_mem_bdry {H F : Finset (Sym2 V)} (hH : ∀ e ∈ H, ¬ e.IsDiag) (hF : F ⊆ H)
    {x : V} (hx : x ∈ bdry F) : ∃ y ∈ bdry F, y ≠ x ∧ Conn H x y := by
  classical
  by_contra hne
  simp only [not_exists, not_and] at hne
  obtain ⟨C, hmem⟩ : ∃ C : Finset V,
      ∀ z, z ∈ C ↔ z ∈ insert x (F.biUnion Sym2.toFinset) ∧ Conn H x z :=
    ⟨{z ∈ insert x (F.biUnion Sym2.toFinset) | Conn H x z}, fun z => mem_filter⟩
  have hC : ∀ a b, s(a, b) ∈ F → (a ∈ C ↔ b ∈ C) := by
    intro a b hab
    have ha' : a ∈ F.biUnion Sym2.toFinset :=
      mem_biUnion.mpr ⟨_, hab, Sym2.mem_toFinset.mpr (Sym2.mem_mk_left a b)⟩
    have hb' : b ∈ F.biUnion Sym2.toFinset :=
      mem_biUnion.mpr ⟨_, hab, Sym2.mem_toFinset.mpr (Sym2.mem_mk_right a b)⟩
    rw [hmem, hmem]
    constructor
    · rintro ⟨-, h⟩
      exact ⟨mem_insert_of_mem hb', h.trans (Conn.of_mem (hF hab))⟩
    · rintro ⟨-, h⟩
      exact ⟨mem_insert_of_mem ha', h.trans (Conn.of_mem (hF hab)).symm⟩
  have heven := even_card_bdry_inter (fun e he => hH e (hF he)) hC
  have hone : bdry F ∩ C = {x} := by
    ext z
    rw [mem_inter, hmem, mem_singleton]
    constructor
    · rintro ⟨hz, -, hzc⟩
      by_contra hzx
      exact hne z hz hzx hzc
    · rintro rfl
      exact ⟨hx, mem_insert_self _ _, Conn.refl _ _⟩
  rw [hone, Finset.card_singleton] at heven
  exact Nat.not_even_one heven

/-- If the odd sites of `F ⊆ H` are `x` and `y`, then `x` and `y` are joined
in `H`. -/
theorem conn_of_bdry_eq {H F : Finset (Sym2 V)} (hH : ∀ e ∈ H, ¬ e.IsDiag) (hF : F ⊆ H)
    {x y : V} (h : bdry F = {x} ∆ {y}) : Conn H x y := by
  by_cases hxy : x = y
  · subst hxy
    exact Conn.refl _ _
  · rw [← pair_eq_symmDiff hxy] at h
    have hx : x ∈ bdry F := by rw [h]; exact mem_insert_self _ _
    obtain ⟨z, hz, hzx, hc⟩ := exists_conn_of_mem_bdry hH hF hx
    rw [h, mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact absurd rfl hzx
    · exact hc

/-- A pair of sources is feasible in `H` exactly when its two sites are
joined in `H`. -/
theorem exists_bdry_pair_iff {H : Finset (Sym2 V)} (hH : ∀ e ∈ H, ¬ e.IsDiag) {x y : V} :
    (∃ F ∈ H.powerset, bdry F = {x} ∆ {y}) ↔ Conn H x y :=
  ⟨fun ⟨_, hF, h⟩ => conn_of_bdry_eq hH (mem_powerset.mp hF) h, exists_bdry_of_conn⟩

theorem not_isDiag_of_subset_edges {Λ : Finset V} {H : Finset (Sym2 V)} (hH : H ⊆ edges Λ) :
    ∀ e ∈ H, ¬ e.IsDiag :=
  fun _ he => (mem_filter.mp (hH he)).2

end HigherVoa.Ising
end

/-! ## Meeting -/
section
/-!
# One visit, four marks, and the inequalities of Lebowitz and Simon

Section 2.2, formulas (7) and (8).

In the manuscript a formula with a probability under two currents is read
after multiplication by the mass of the source sets. Here `dcMean K Λ Φ A B`
is that product: the expectation of `Φ` of the occupied set under two
currents with sources `A` and `B`, times `⟨σ_A⟩ ⟨σ_B⟩`.

## Main statements

* `Ising.dcMean_visit`: formula (7),
  `G(i,j) P^{ij,0}(l ∈ C_ij) = G(i,l) G(l,j)`.
* `Ising.J4_eq_dcMean`: formula (8),
  `J(i,j,k,l) = G(i,j) G(k,l) P^{ij,kl}(i, j, k, l in one component)`.
* `Ising.J4_nonneg`: Lebowitz' inequality `U₄ ≤ 0` for site arguments.
* `Ising.J4_repeat`: `J(a,z,z,b) = G(a,z) G(z,b)`.
* `Ising.pair_simon`: Simon's inequality for a set that separates two
  sites.
-/


noncomputable section

open Finset
open scoped symmDiff

namespace HigherVoa.Ising

variable {V : Type*} [DecidableEq V]

/-! ### Identities for symmetric differences -/

omit [DecidableEq V] in
theorem symmDiff_cancel_middle {α : Type*} [DecidableEq α] (X Y Z : Finset α) :
    (X ∆ Y) ∆ (Y ∆ Z) = X ∆ Z := by
  ext e
  simp only [mem_symmDiff]
  tauto

omit [DecidableEq V] in
theorem symmDiff_four_swap {α : Type*} [DecidableEq α] (X Y Z W : Finset α) :
    (X ∆ Z) ∆ (Y ∆ W) = X ∆ Y ∆ Z ∆ W := by
  ext e
  by_cases h1 : e ∈ X <;> by_cases h2 : e ∈ Y <;> by_cases h3 : e ∈ Z <;> by_cases h4 : e ∈ W <;>
    simp [mem_symmDiff, h1, h2, h3, h4]

omit [DecidableEq V] in
theorem symmDiff_four_swap' {α : Type*} [DecidableEq α] (X Y Z W : Finset α) :
    (X ∆ W) ∆ (Y ∆ Z) = X ∆ Y ∆ Z ∆ W := by
  ext e
  by_cases h1 : e ∈ X <;> by_cases h2 : e ∈ Y <;> by_cases h3 : e ∈ Z <;> by_cases h4 : e ∈ W <;>
    simp [mem_symmDiff, h1, h2, h3, h4]

omit [DecidableEq V] in
theorem symmDiff_four_cancel {α : Type*} [DecidableEq α] (X Y Z W : Finset α) :
    (X ∆ Y ∆ Z ∆ W) ∆ (X ∆ Y) = Z ∆ W := by
  ext e
  by_cases h1 : e ∈ X <;> by_cases h2 : e ∈ Y <;> by_cases h3 : e ∈ Z <;> by_cases h4 : e ∈ W <;>
    simp [mem_symmDiff, h1, h2, h3, h4]

theorem pair_subset {Λ : Finset V} {x y : V} (hx : x ∈ Λ) (hy : y ∈ Λ) :
    ({x} ∆ {y} : Finset V) ⊆ Λ :=
  symmDiff_subset_union.trans
    (union_subset (singleton_subset_iff.mpr hx) (singleton_subset_iff.mpr hy))

theorem mem_of_mem_symmDiff_four {i j k l y : V}
    (hy : y ∈ ({i} ∆ {j} ∆ {k} ∆ {l} : Finset V)) : y = i ∨ y = j ∨ y = k ∨ y = l := by
  simp only [mem_symmDiff, mem_singleton] at hy
  tauto

theorem mem_symmDiff_four_of_ne {i j k l : V} (hj : i ≠ j) (hk : i ≠ k) (hl : i ≠ l) :
    i ∈ ({i} ∆ {j} ∆ {k} ∆ {l} : Finset V) := by
  simp [mem_symmDiff, hj, hk, hl]

/-! ### The indicator of a connection -/

open Classical in
/-- The indicator of the event that `x` and `y` are joined in `H`. -/
def connInd (H : Finset (Sym2 V)) (x y : V) : ℝ := if Conn H x y then 1 else 0

omit [DecidableEq V] in
theorem connInd_of_conn {H : Finset (Sym2 V)} {x y : V} (h : Conn H x y) : connInd H x y = 1 := by
  simp [connInd, h]

omit [DecidableEq V] in
theorem connInd_of_not_conn {H : Finset (Sym2 V)} {x y : V} (h : ¬ Conn H x y) :
    connInd H x y = 0 := by
  simp [connInd, h]

omit [DecidableEq V] in
theorem connInd_nonneg (H : Finset (Sym2 V)) (x y : V) : 0 ≤ connInd H x y := by
  unfold connInd
  split_ifs <;> norm_num

omit [DecidableEq V] in
theorem connInd_le_one (H : Finset (Sym2 V)) (x y : V) : connInd H x y ≤ 1 := by
  unfold connInd
  split_ifs <;> norm_num

/-- The indicator of the event that four sites lie in one component of
`H`. -/
def meetInd (H : Finset (Sym2 V)) (i j k l : V) : ℝ :=
  connInd H i j * connInd H i k * connInd H i l

omit [DecidableEq V] in
theorem meetInd_nonneg (H : Finset (Sym2 V)) (i j k l : V) : 0 ≤ meetInd H i j k l :=
  mul_nonneg (mul_nonneg (connInd_nonneg _ _ _) (connInd_nonneg _ _ _)) (connInd_nonneg _ _ _)

omit [DecidableEq V] in
theorem meetInd_le_one (H : Finset (Sym2 V)) (i j k l : V) : meetInd H i j k l ≤ 1 := by
  unfold meetInd
  have h1 := connInd_nonneg H i j
  have h2 := connInd_nonneg H i k
  have h3 := connInd_nonneg H i l
  have h1' := connInd_le_one H i j
  have h2' := connInd_le_one H i k
  have h3' := connInd_le_one H i l
  calc connInd H i j * connInd H i k * connInd H i l ≤ 1 * 1 * 1 := by gcongr
    _ = 1 := by norm_num

/-! ### Feasible and infeasible sources at a fixed occupied set -/

theorem dcInner_eq_zero {K : Sym2 V → ℝ} {H : Finset (Sym2 V)} {A : Finset V}
    (h : ¬ ∃ F ∈ H.powerset, bdry F = A) (B : Finset V) : dcInner K H A B = 0 := by
  have hempty : {F₁ ∈ H.powerset | bdry F₁ = A} = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun F hF hb => h ⟨F, hF, hb⟩
  rw [dcInner, hempty, Finset.sum_empty]

/-- All feasible choices of the first source set have the same weight. -/
theorem dcInner_eq_of_exists (K : Sym2 V → ℝ) {H : Finset (Sym2 V)} {A : Finset V}
    (h : ∃ F ∈ H.powerset, bdry F = A) (B : Finset V) :
    dcInner K H A B = dcInner K H ∅ (A ∆ B) := by
  obtain ⟨F₀, hF₀, rfl⟩ := h
  have := dcInner_switch K (mem_powerset.mp hF₀) (bdry F₀) B
  rw [symmDiff_self, Finset.bot_eq_empty, symmDiff_comm B] at this
  exact this.symm

theorem dcInner_pair (K : Sym2 V → ℝ) {H : Finset (Sym2 V)} (hH : ∀ e ∈ H, ¬ e.IsDiag)
    (x y : V) (B : Finset V) :
    dcInner K H ({x} ∆ {y}) B = connInd H x y * dcInner K H ∅ (({x} ∆ {y}) ∆ B) := by
  by_cases h : Conn H x y
  · rw [connInd_of_conn h, one_mul]
    exact dcInner_eq_of_exists K (exists_bdry_of_conn h) B
  · rw [connInd_of_not_conn h, zero_mul]
    exact dcInner_eq_zero (fun hex => h ((exists_bdry_pair_iff hH).mp hex)) B

/-! ### One visit -/

/-- Formula (7) at a fixed occupied set. -/
theorem dcInner_visit (K : Sym2 V → ℝ) {H : Finset (Sym2 V)} (hH : ∀ e ∈ H, ¬ e.IsDiag)
    (i j l : V) :
    connInd H i l * dcInner K H ({i} ∆ {j}) ∅ = dcInner K H ({i} ∆ {l}) ({l} ∆ {j}) := by
  rw [dcInner_pair K hH i l, symmDiff_cancel_middle, dcInner_comm K H ({i} ∆ {j}) ∅]

/-- Formula (7) before normalization: the two-current weight of the event
that `l` lies in the component of `i`, for sources `ij` and none. -/
theorem dcSum_visit (K : Sym2 V → ℝ) (Λ : Finset V) (i j l : V) :
    dcSum K Λ (fun H => connInd H i l) ({i} ∆ {j}) ∅ =
      htSum K Λ ({i} ∆ {l}) * htSum K Λ ({l} ∆ {j}) := by
  rw [htSum_mul_htSum]
  unfold dcSum
  refine Finset.sum_congr rfl fun H hH => ?_
  rw [one_mul]
  exact dcInner_visit K (not_isDiag_of_subset_edges (mem_powerset.mp hH)) i j l

/-! ### Four marks -/

theorem dcInner_eq_zero_right {K : Sym2 V → ℝ} {H : Finset (Sym2 V)} {B : Finset V}
    (h : ¬ ∃ F ∈ H.powerset, bdry F = B) (A : Finset V) : dcInner K H A B = 0 := by
  rw [dcInner_comm]
  exact dcInner_eq_zero h A

/-- When some set of edges of `H` has the four marks as its odd sites, either
exactly one of the three pairings is joined in `H`, or all three are and the
four marks are together. -/
theorem connInd_sum_eq_two_meetInd {H : Finset (Sym2 V)} (hH : ∀ e ∈ H, ¬ e.IsDiag)
    {i j k l : V} (hex : ∃ F ∈ H.powerset, bdry F = ({i} ∆ {j} ∆ {k} ∆ {l} : Finset V)) :
    connInd H i j + connInd H i k + connInd H i l - 1 = 2 * meetInd H i j k l := by
  obtain ⟨F₂, hF₂, hb₂⟩ := hex
  have hF₂' := mem_powerset.mp hF₂
  -- A feasible pair leaves a feasible complementary pair.
  have key : ∀ {x y z w : V}, ({i} ∆ {j} ∆ {k} ∆ {l} : Finset V) = ({x} ∆ {y}) ∆ ({z} ∆ {w}) →
      Conn H x y → Conn H z w := by
    intro x y z w hS hxy
    obtain ⟨F₁, hF₁, hb₁⟩ := exists_bdry_of_conn hxy
    refine conn_of_bdry_eq hH (F := F₂ ∆ F₁)
      (symmDiff_subset_union.trans (union_subset hF₂' (mem_powerset.mp hF₁))) ?_
    rw [bdry_symmDiff, hb₂, hb₁, hS, symmDiff_comm, symmDiff_symmDiff_cancel_left]
  have h1 : ({i} ∆ {j} ∆ {k} ∆ {l} : Finset V) = ({i} ∆ {j}) ∆ ({k} ∆ {l}) :=
    symmDiff_assoc _ _ _
  have h2 : ({i} ∆ {j} ∆ {k} ∆ {l} : Finset V) = ({i} ∆ {k}) ∆ ({j} ∆ {l}) :=
    (symmDiff_four_swap _ _ _ _).symm
  have h3 : ({i} ∆ {j} ∆ {k} ∆ {l} : Finset V) = ({i} ∆ {l}) ∆ ({j} ∆ {k}) :=
    (symmDiff_four_swap' _ _ _ _).symm
  have hjk : Conn H i j → Conn H k l := key (x := i) (y := j) (z := k) (w := l) h1
  have hkj : Conn H i k → Conn H j l := key (x := i) (y := k) (z := j) (w := l) h2
  have hlj : Conn H i l → Conn H j k := key (x := i) (y := l) (z := j) (w := k) h3
  -- Some pairing is feasible.
  have hsome : Conn H i j ∨ Conn H i k ∨ Conn H i l := by
    by_cases hi : i ∈ ({i} ∆ {j} ∆ {k} ∆ {l} : Finset V)
    · obtain ⟨y, hy, hyi, hc⟩ := exists_conn_of_mem_bdry hH hF₂' (hb₂ ▸ hi)
      rw [hb₂] at hy
      rcases mem_of_mem_symmDiff_four hy with rfl | rfl | rfl | rfl
      · exact absurd rfl hyi
      · exact Or.inl hc
      · exact Or.inr (Or.inl hc)
      · exact Or.inr (Or.inr hc)
    · by_cases hj : i = j
      · exact Or.inl (hj ▸ Conn.refl H i)
      · by_cases hk : i = k
        · exact Or.inr (Or.inl (hk ▸ Conn.refl H i))
        · by_cases hl : i = l
          · exact Or.inr (Or.inr (hl ▸ Conn.refl H i))
          · exact absurd (mem_symmDiff_four_of_ne hj hk hl) hi
  unfold meetInd
  by_cases hp : Conn H i j <;> by_cases hq : Conn H i k <;> by_cases hr : Conn H i l
  · rw [connInd_of_conn hp, connInd_of_conn hq, connInd_of_conn hr]; ring
  · exact absurd (hq.trans (hjk hp)) hr
  · exact absurd (hr.trans (hjk hp).symm) hq
  · rw [connInd_of_conn hp, connInd_of_not_conn hq, connInd_of_not_conn hr]; ring
  · exact absurd (hr.trans (hkj hq).symm) hp
  · rw [connInd_of_not_conn hp, connInd_of_conn hq, connInd_of_not_conn hr]; ring
  · rw [connInd_of_not_conn hp, connInd_of_not_conn hq, connInd_of_conn hr]; ring
  · rcases hsome with h | h | h <;> contradiction

/-- Formula (8) at a fixed occupied set: the three pairings less the
four-source split count twice the allocations in which the four marks are
together. -/
theorem dcInner_meet (K : Sym2 V → ℝ) {H : Finset (Sym2 V)} (hH : ∀ e ∈ H, ¬ e.IsDiag)
    (i j k l : V) :
    dcInner K H ({i} ∆ {j}) ({k} ∆ {l}) + dcInner K H ({i} ∆ {k}) ({j} ∆ {l}) +
        dcInner K H ({i} ∆ {l}) ({j} ∆ {k}) - dcInner K H ∅ ({i} ∆ {j} ∆ {k} ∆ {l}) =
      2 * (meetInd H i j k l * dcInner K H ({i} ∆ {j}) ({k} ∆ {l})) := by
  have e1 := dcInner_pair K hH i j ({k} ∆ {l})
  have e2 := dcInner_pair K hH i k ({j} ∆ {l})
  have e3 := dcInner_pair K hH i l ({j} ∆ {k})
  rw [← symmDiff_assoc] at e1
  rw [symmDiff_four_swap] at e2
  rw [symmDiff_four_swap'] at e3
  rw [e1, e2, e3]
  by_cases hex : ∃ F ∈ H.powerset, bdry F = ({i} ∆ {j} ∆ {k} ∆ {l} : Finset V)
  · have h := connInd_sum_eq_two_meetInd hH hex
    have hm : meetInd H i j k l * connInd H i j = meetInd H i j k l := by
      unfold meetInd
      by_cases hp : Conn H i j
      · rw [connInd_of_conn hp]; ring
      · rw [connInd_of_not_conn hp]; ring
    linear_combination dcInner K H ∅ ({i} ∆ {j} ∆ {k} ∆ {l}) * h -
      2 * dcInner K H ∅ ({i} ∆ {j} ∆ {k} ∆ {l}) * hm
  · rw [dcInner_eq_zero_right hex]
    ring

/-- Formula (8) before normalization. -/
theorem dcSum_meet (K : Sym2 V → ℝ) (Λ : Finset V) (i j k l : V) :
    htSum K Λ ({i} ∆ {j}) * htSum K Λ ({k} ∆ {l}) +
        htSum K Λ ({i} ∆ {k}) * htSum K Λ ({j} ∆ {l}) +
        htSum K Λ ({i} ∆ {l}) * htSum K Λ ({j} ∆ {k}) -
        htSum K Λ ∅ * htSum K Λ ({i} ∆ {j} ∆ {k} ∆ {l}) =
      2 * dcSum K Λ (fun H => meetInd H i j k l) ({i} ∆ {j}) ({k} ∆ {l}) := by
  rw [htSum_mul_htSum, htSum_mul_htSum, htSum_mul_htSum, htSum_mul_htSum]
  unfold dcSum
  simp only [one_mul]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun H hH => ?_
  exact dcInner_meet K (not_isDiag_of_subset_edges (mem_powerset.mp hH)) i j k l

/-! ### Normalized forms -/

/-- The expectation of `Φ` of the occupied set under two currents with
sources `A` and `B`, multiplied by `⟨σ_A⟩ ⟨σ_B⟩`. -/
def dcMean (K : Sym2 V → ℝ) (Λ : Finset V) (Φ : Finset (Sym2 V) → ℝ) (A B : Finset V) : ℝ :=
  dcSum K Λ Φ A B / htSum K Λ ∅ ^ 2

theorem dcSum_nonneg {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (Λ : Finset V)
    {Φ : Finset (Sym2 V) → ℝ} (hΦ : ∀ H, 0 ≤ Φ H) (A B : Finset V) : 0 ≤ dcSum K Λ Φ A B :=
  Finset.sum_nonneg fun H _ => mul_nonneg (hΦ H) (dcInner_nonneg hK H A B)

theorem dcSum_mono {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (Λ : Finset V)
    {Φ Ψ : Finset (Sym2 V) → ℝ} (h : ∀ H, Φ H ≤ Ψ H) (A B : Finset V) :
    dcSum K Λ Φ A B ≤ dcSum K Λ Ψ A B :=
  Finset.sum_le_sum fun H _ => mul_le_mul_of_nonneg_right (h H) (dcInner_nonneg hK H A B)

theorem dcMean_nonneg {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (Λ : Finset V)
    {Φ : Finset (Sym2 V) → ℝ} (hΦ : ∀ H, 0 ≤ Φ H) (A B : Finset V) : 0 ≤ dcMean K Λ Φ A B :=
  div_nonneg (dcSum_nonneg hK Λ hΦ A B) (sq_nonneg _)

theorem dcMean_mono {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (Λ : Finset V)
    {Φ Ψ : Finset (Sym2 V) → ℝ} (h : ∀ H, Φ H ≤ Ψ H) (A B : Finset V) :
    dcMean K Λ Φ A B ≤ dcMean K Λ Ψ A B :=
  div_le_div_of_nonneg_right (dcSum_mono hK Λ h A B) (sq_nonneg _)

theorem dcMean_one (K : Sym2 V → ℝ) {Λ A B : Finset V} (hA : A ⊆ Λ) (hB : B ⊆ Λ) :
    dcMean K Λ (fun _ => 1) A B = corr K Λ A * corr K Λ B := by
  rw [dcMean, ← htSum_mul_htSum, corr_eq_htSum K hA, corr_eq_htSum K hB, div_mul_div_comm, sq]

/-- The pair function of the region `Λ`. It is zero when one of the two
sites is outside `Λ`, also for a repeated site. -/
def pair (K : Sym2 V → ℝ) (Λ : Finset V) (x y : V) : ℝ :=
  if x ∈ Λ ∧ y ∈ Λ then corr K Λ ({x} ∆ {y}) else 0

/-- The four-point function of the region `Λ`, zero when a site is outside
`Λ`. -/
def four (K : Sym2 V → ℝ) (Λ : Finset V) (x y z w : V) : ℝ :=
  if x ∈ Λ ∧ y ∈ Λ ∧ z ∈ Λ ∧ w ∈ Λ then corr K Λ ({x} ∆ {y} ∆ {z} ∆ {w}) else 0

/-- `J = -U₄/2` for four sites: half of the sum over the three pairings of
the products of pair functions, less the four-point function. This is
(1) of the manuscript. -/
def J4 (K : Sym2 V → ℝ) (Λ : Finset V) (x y z w : V) : ℝ :=
  (pair K Λ x y * pair K Λ z w + pair K Λ x z * pair K Λ y w + pair K Λ x w * pair K Λ y z -
    four K Λ x y z w) / 2

theorem pair_of_mem (K : Sym2 V → ℝ) {Λ : Finset V} {x y : V} (hx : x ∈ Λ) (hy : y ∈ Λ) :
    pair K Λ x y = corr K Λ ({x} ∆ {y}) := by
  simp [pair, hx, hy]

theorem pair_self (K : Sym2 V → ℝ) {Λ : Finset V} {x : V} (hx : x ∈ Λ) : pair K Λ x x = 1 := by
  rw [pair_of_mem K hx hx, symmDiff_self, Finset.bot_eq_empty, corr_empty]

theorem pair_comm (K : Sym2 V → ℝ) (Λ : Finset V) (x y : V) : pair K Λ x y = pair K Λ y x := by
  by_cases hx : x ∈ Λ
  · by_cases hy : y ∈ Λ
    · rw [pair_of_mem K hx hy, pair_of_mem K hy hx, symmDiff_comm]
    · simp [pair, hy]
  · simp [pair, hx]

theorem pair_nonneg {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (Λ : Finset V) (x y : V) :
    0 ≤ pair K Λ x y := by
  unfold pair
  split_ifs
  · exact corr_nonneg hK _ _
  · exact le_rfl

theorem pair_le_one (K : Sym2 V → ℝ) (Λ : Finset V) (x y : V) : pair K Λ x y ≤ 1 := by
  unfold pair
  split_ifs
  · exact corr_le_one K _ _
  · exact zero_le_one

/-- Formula (7): `G(i,j) P^{ij,0}(l ∈ C_ij) = G(i,l) G(l,j)`. -/
theorem dcMean_visit (K : Sym2 V → ℝ) {Λ : Finset V} {i j l : V} (hi : i ∈ Λ) (hj : j ∈ Λ)
    (hl : l ∈ Λ) :
    dcMean K Λ (fun H => connInd H i l) ({i} ∆ {j}) ∅ = pair K Λ i l * pair K Λ l j := by
  rw [dcMean, dcSum_visit, pair_of_mem K hi hl, pair_of_mem K hl hj,
    corr_eq_htSum K (pair_subset hi hl), corr_eq_htSum K (pair_subset hl hj), div_mul_div_comm, sq]

/-- Formula (8):
`J(i,j,k,l) = G(i,j) G(k,l) P^{ij,kl}(i, j, k, l in one component)`. -/
theorem J4_eq_dcMean (K : Sym2 V → ℝ) {Λ : Finset V} {i j k l : V} (hi : i ∈ Λ) (hj : j ∈ Λ)
    (hk : k ∈ Λ) (hl : l ∈ Λ) :
    J4 K Λ i j k l = dcMean K Λ (fun H => meetInd H i j k l) ({i} ∆ {j}) ({k} ∆ {l}) := by
  have h0 := htSum_empty_pos K Λ
  have hS : ({i} ∆ {j} ∆ {k} ∆ {l} : Finset V) ⊆ Λ :=
    symmDiff_subset_union.trans (union_subset (symmDiff_subset_union.trans
      (union_subset (pair_subset hi hj) (singleton_subset_iff.mpr hk)))
      (singleton_subset_iff.mpr hl))
  have hmeet := dcSum_meet K Λ i j k l
  have hfour : four K Λ i j k l = corr K Λ ({i} ∆ {j} ∆ {k} ∆ {l}) := by
    simp [four, hi, hj, hk, hl]
  rw [J4, dcMean, hfour, pair_of_mem K hi hj, pair_of_mem K hk hl, pair_of_mem K hi hk,
    pair_of_mem K hj hl, pair_of_mem K hi hl, pair_of_mem K hj hk,
    corr_eq_htSum K (pair_subset hi hj), corr_eq_htSum K (pair_subset hk hl),
    corr_eq_htSum K (pair_subset hi hk), corr_eq_htSum K (pair_subset hj hl),
    corr_eq_htSum K (pair_subset hi hl), corr_eq_htSum K (pair_subset hj hk),
    corr_eq_htSum K hS]
  field_simp
  linear_combination hmeet

/-- **Lebowitz' inequality** for site arguments: `U₄ ≤ 0`. -/
theorem J4_nonneg {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (Λ : Finset V) (i j k l : V) :
    0 ≤ J4 K Λ i j k l := by
  by_cases h : i ∈ Λ ∧ j ∈ Λ ∧ k ∈ Λ ∧ l ∈ Λ
  · obtain ⟨hi, hj, hk, hl⟩ := h
    rw [J4_eq_dcMean K hi hj hk hl]
    exact dcMean_nonneg hK Λ (fun H => meetInd_nonneg H i j k l) _ _
  · have h0 : J4 K Λ i j k l = 0 := by
      unfold J4 pair four
      by_cases hi : i ∈ Λ <;> by_cases hj : j ∈ Λ <;> by_cases hk : k ∈ Λ <;>
        by_cases hl : l ∈ Λ <;> simp_all
    exact h0.ge

/-- The fourth cumulant is at least minus twice a product of pair
functions: `J(i,j,k,l) ≤ G(i,j) G(k,l)`. -/
theorem J4_le {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (Λ : Finset V) (i j k l : V) :
    J4 K Λ i j k l ≤ pair K Λ i j * pair K Λ k l := by
  by_cases h : i ∈ Λ ∧ j ∈ Λ ∧ k ∈ Λ ∧ l ∈ Λ
  · obtain ⟨hi, hj, hk, hl⟩ := h
    rw [J4_eq_dcMean K hi hj hk hl, pair_of_mem K hi hj, pair_of_mem K hk hl,
      ← dcMean_one K (pair_subset hi hj) (pair_subset hk hl)]
    exact dcMean_mono hK Λ (fun H => meetInd_le_one H i j k l) _ _
  · have h0 : J4 K Λ i j k l = 0 := by
      unfold J4 pair four
      by_cases hi : i ∈ Λ <;> by_cases hj : j ∈ Λ <;> by_cases hk : k ∈ Λ <;>
        by_cases hl : l ∈ Λ <;> simp_all
    rw [h0]
    exact mul_nonneg (pair_nonneg hK _ _ _) (pair_nonneg hK _ _ _)

/-- `J(a,z,z,b) = G(a,z) G(z,b)`, with the convention that both sides vanish
when a site is outside the region. -/
theorem J4_repeat (K : Sym2 V → ℝ) (Λ : Finset V) (a z b : V) :
    J4 K Λ a z z b = pair K Λ a z * pair K Λ z b := by
  by_cases hz : z ∈ Λ
  · by_cases ha : a ∈ Λ
    · by_cases hb : b ∈ Λ
      · have hfour : four K Λ a z z b = corr K Λ ({a} ∆ {b}) := by
          simp [four, ha, hz, hb]
        rw [J4, hfour, pair_self K hz, ← pair_of_mem K ha hb]
        ring
      · simp [J4, pair, four, hb]
    · simp [J4, pair, four, ha]
  · simp [J4, pair, four, hz]

/-! ### Simon's inequality -/

/-- **Simon's inequality** before normalization. The set `B` separates `i`
from `j`: in every set of edges of nonzero coupling in the region, a chain
from `i` to `j` passes a site of `B`. -/
theorem htSum_simon {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) (Λ : Finset V) {i j : V}
    {B : Finset V}
    (hsep : ∀ H ∈ (edges Λ).powerset, (∀ e ∈ H, K e ≠ 0) → Conn H i j → ∃ b ∈ B, Conn H i b) :
    htSum K Λ ({i} ∆ {j}) * htSum K Λ ∅ ≤
      ∑ b ∈ B, htSum K Λ ({i} ∆ {b}) * htSum K Λ ({b} ∆ {j}) := by
  have hR : ∑ b ∈ B, htSum K Λ ({i} ∆ {b}) * htSum K Λ ({b} ∆ {j}) =
      ∑ H ∈ (edges Λ).powerset, (∑ b ∈ B, connInd H i b) * dcInner K H ({i} ∆ {j}) ∅ := by
    simp only [← dcSum_visit, dcSum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun H _ => ?_
    rw [Finset.sum_mul]
  rw [htSum_mul_htSum, hR]
  unfold dcSum
  refine Finset.sum_le_sum fun H hH => ?_
  rw [one_mul]
  have hdiag := not_isDiag_of_subset_edges (mem_powerset.mp hH)
  have hnn := dcInner_nonneg hK H ({i} ∆ {j}) ∅
  by_cases hsupp : ∀ e ∈ H, K e ≠ 0
  · by_cases hc : Conn H i j
    · obtain ⟨b, hb, hcb⟩ := hsep H hH hsupp hc
      have h1 : (1 : ℝ) ≤ ∑ b ∈ B, connInd H i b := by
        rw [← connInd_of_conn hcb]
        exact Finset.single_le_sum (fun b _ => connInd_nonneg H i b) hb
      nlinarith
    · have h0 : dcInner K H ({i} ∆ {j}) ∅ = 0 := by
        rw [dcInner_pair K hdiag, connInd_of_not_conn hc, zero_mul]
      rw [h0, mul_zero]
  · obtain ⟨e, he, hKe⟩ : ∃ e ∈ H, K e = 0 := by
      by_contra h
      exact hsupp fun e he hKe => h ⟨e, he, hKe⟩
    rw [dcInner_eq_zero_of_coupling he hKe, mul_zero]

/-- **Simon's inequality**: if `B` separates `i` from `j` inside the region,
along the edges of nonzero coupling, then `G(i,j) ≤ ∑_{b ∈ B} G(i,b) G(b,j)`. -/
theorem pair_simon {K : Sym2 V → ℝ} (hK : ∀ e, 0 ≤ K e) {Λ : Finset V} {i j : V} {B : Finset V}
    (hi : i ∈ Λ) (hj : j ∈ Λ) (hB : B ⊆ Λ)
    (hsep : ∀ H ∈ (edges Λ).powerset, (∀ e ∈ H, K e ≠ 0) → Conn H i j → ∃ b ∈ B, Conn H i b) :
    pair K Λ i j ≤ ∑ b ∈ B, pair K Λ i b * pair K Λ b j := by
  have h0 := htSum_empty_pos K Λ
  have h := htSum_simon hK Λ hsep
  have hR : ∑ b ∈ B, pair K Λ i b * pair K Λ b j =
      (∑ b ∈ B, htSum K Λ ({i} ∆ {b}) * htSum K Λ ({b} ∆ {j})) * (htSum K Λ ∅ ^ 2)⁻¹ := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [pair_of_mem K hi (hB hb), pair_of_mem K (hB hb) hj,
      corr_eq_htSum K (pair_subset hi (hB hb)), corr_eq_htSum K (pair_subset (hB hb) hj),
      div_mul_div_comm, sq, div_eq_mul_inv]
  rw [hR, pair_of_mem K hi hj, corr_eq_htSum K (pair_subset hi hj), ← div_eq_mul_inv,
    div_le_div_iff₀ h0 (by positivity)]
  nlinarith [h, htSum_nonneg hK Λ ({i} ∆ {j})]

end HigherVoa.Ising
end

/-! ## Colourings -/
section
/-!
# Colourings of the copies of a fixed total

Counting and switching on the labelled copies of a fixed total, as in
Sections 2.1 and 3.1.

A total is a family of labelled copies of edges, `ends : ι → Sym2 V`. A
colouring `c : ι → κ` allocates each copy to a colour. The copies of one
colour have a set of odd sites, and `colourings ends A` is the set of
colourings in which colour `q` has the odd sites `A q`. All statements are
sums over such colourings of a weight `Φ c`, so that a count is the case
`Φ = 1` and the count with a connection is the case of an indicator.

## Main statements

* `Ising.exists_src_eq_iff`: a set of sources is feasible among given copies
  exactly when it is feasible among the edges they occupy.
* `Ising.sum_colourings_switch`: switching two colours along copies that
  join `u` and `v` in their union moves `u, v` between the two sets of
  sources.
* `Ising.sum_colourings_pair`: a colour with sources `x, y` and a second
  colour, against the second colour alone with `x` joined to `y`.
* `Ising.sum_colourings_meetInd`: the weight of the colourings in which the
  four marks are together is the same for a pairing and for the colourings
  with all four marks in one colour.
* `Ising.sum_colourings_meet`: the three pairings less the four-source
  colourings are twice the colourings in which the four marks are together.
  Repeated marks are allowed.
* `Ising.sum_colourings_comp`: the colours may be relabelled.
-/


noncomputable section

open Finset
open scoped symmDiff

namespace HigherVoa.Ising

variable {V : Type*} [DecidableEq V] {ι : Type*} [DecidableEq ι]

/-! ### Copies of edges and their odd sites -/

/-- The number of the copies in `I` that contain the site `x`. -/
def cdeg (ends : ι → Sym2 V) (I : Finset ι) (x : V) : ℕ := #{i ∈ I | x ∈ ends i}

/-- The sites that lie on an odd number of the copies in `I`. -/
def src (ends : ι → Sym2 V) (I : Finset ι) : Finset V :=
  {x ∈ I.biUnion fun i => (ends i).toFinset | Odd (cdeg ends I x)}

omit [DecidableEq ι] in
theorem mem_src {ends : ι → Sym2 V} {I : Finset ι} {x : V} :
    x ∈ src ends I ↔ Odd (cdeg ends I x) := by
  rw [src, mem_filter, and_iff_right_iff_imp]
  intro h
  have hpos : 0 < cdeg ends I x := h.pos
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
  rw [mem_filter] at hi
  exact mem_biUnion.mpr ⟨i, hi.1, Sym2.mem_toFinset.mpr hi.2⟩

omit [DecidableEq ι] in
@[simp] theorem src_empty (ends : ι → Sym2 V) : src ends (∅ : Finset ι) = ∅ := by
  ext x; simp [mem_src, cdeg]

theorem cdeg_union {ends : ι → Sym2 V} {I I' : Finset ι} (h : Disjoint I I') (x : V) :
    cdeg ends (I ∪ I') x = cdeg ends I x + cdeg ends I' x := by
  unfold cdeg
  rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter h)]

theorem cdeg_symmDiff_add (ends : ι → Sym2 V) (I I' : Finset ι) (x : V) :
    cdeg ends (I ∆ I') x + 2 * cdeg ends (I ∩ I') x = cdeg ends I x + cdeg ends I' x := by
  have h1 : cdeg ends I x = cdeg ends (I \ I') x + cdeg ends (I ∩ I') x := by
    rw [← cdeg_union (Finset.disjoint_sdiff_inter I I'), Finset.sdiff_union_inter]
  have h2 : cdeg ends I' x = cdeg ends (I' \ I) x + cdeg ends (I ∩ I') x := by
    rw [Finset.inter_comm, ← cdeg_union (Finset.disjoint_sdiff_inter I' I),
      Finset.sdiff_union_inter]
  have h3 : cdeg ends (I ∆ I') x = cdeg ends (I \ I') x + cdeg ends (I' \ I) x := by
    rw [symmDiff_def, Finset.sup_eq_union, cdeg_union disjoint_sdiff_sdiff]
  omega

/-- The odd sites of a symmetric difference of sets of copies. -/
theorem src_symmDiff (ends : ι → Sym2 V) (I I' : Finset ι) :
    src ends (I ∆ I') = src ends I ∆ src ends I' := by
  ext x
  have h := cdeg_symmDiff_add ends I I' x
  simp only [mem_src, mem_symmDiff, Nat.odd_iff]
  omega

omit [DecidableEq ι] in
/-- Copies of distinct edges have the odd sites of the set of their edges. -/
theorem src_of_injOn {ends : ι → Sym2 V} {I : Finset ι} (h : Set.InjOn ends I) :
    src ends I = bdry (I.image ends) := by
  ext x
  have hcard : deg (I.image ends) x = cdeg ends I x := by
    unfold deg cdeg
    rw [Finset.filter_image]
    exact Finset.card_image_of_injOn (h.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))
  rw [mem_src, mem_bdry, hcard]

omit [DecidableEq ι] in
theorem src_singleton (ends : ι → Sym2 V) (i : ι) : src ends {i} = bdry {ends i} := by
  rw [src_of_injOn (by simp), Finset.image_singleton]

/-- The odd sites of a set of copies are the odd sites of a set of edges
among those that the copies occupy. -/
theorem exists_bdry_eq_src (ends : ι → Sym2 V) (I : Finset ι) :
    ∃ F ⊆ I.image ends, bdry F = src ends I := by
  induction I using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp⟩
  | insert i I hi ih =>
    obtain ⟨F, hF, hb⟩ := ih
    refine ⟨{ends i} ∆ F, ?_, ?_⟩
    · refine symmDiff_subset_union.trans (union_subset ?_ ?_)
      · exact singleton_subset_iff.mpr (mem_image_of_mem _ (mem_insert_self _ _))
      · exact hF.trans (image_subset_image (subset_insert _ _))
    · have hins : insert i I = {i} ∆ I := by
        rw [(disjoint_singleton_left.mpr hi).symmDiff_eq_sup]
        rfl
      rw [bdry_symmDiff, hb, hins, src_symmDiff, src_singleton]

/-- A set of sources is feasible among the copies in `J` exactly when it is
feasible among the edges that these copies occupy. -/
theorem exists_src_eq_iff (ends : ι → Sym2 V) (J : Finset ι) (A : Finset V) :
    (∃ I ⊆ J, src ends I = A) ↔ ∃ F ∈ (J.image ends).powerset, bdry F = A := by
  constructor
  · rintro ⟨I, hI, rfl⟩
    obtain ⟨F, hF, hb⟩ := exists_bdry_eq_src ends I
    exact ⟨F, mem_powerset.mpr (hF.trans (image_subset_image hI)), hb⟩
  · rintro ⟨F, hF, rfl⟩
    rw [mem_powerset] at hF
    have hsurj : Set.SurjOn ends (J : Set ι) (F : Set (Sym2 V)) := by
      intro e he
      obtain ⟨i, hi, rfl⟩ := mem_image.mp (hF he)
      exact ⟨i, hi, rfl⟩
    obtain ⟨I, hIJ, hinj, himg⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn _ F hsurj
    exact ⟨I, by exact_mod_cast hIJ, by rw [src_of_injOn hinj, himg]⟩

/-! ### Colourings -/

section Colour

variable [Fintype ι] {κ : Type*} [DecidableEq κ]

/-- The copies of colour `p`. -/
def cls (c : ι → κ) (p : κ) : Finset ι := {i | c i = p}

omit [DecidableEq ι] in
@[simp] theorem mem_cls {c : ι → κ} {p : κ} {i : ι} : i ∈ cls c p ↔ c i = p := by
  simp [cls]

/-- The edges that carry a copy with a colour in `P`. -/
def occ (ends : ι → Sym2 V) (c : ι → κ) (P : Finset κ) : Finset (Sym2 V) :=
  ({i | c i ∈ P} : Finset ι).image ends

omit [DecidableEq ι] in
theorem mem_occ {ends : ι → Sym2 V} {c : ι → κ} {P : Finset κ} {e : Sym2 V} :
    e ∈ occ ends c P ↔ ∃ i, c i ∈ P ∧ ends i = e := by
  simp [occ]

omit [DecidableEq ι] in
theorem image_cls_subset_occ (ends : ι → Sym2 V) (c : ι → κ) {p : κ} {P : Finset κ}
    (hp : p ∈ P) : (cls c p).image ends ⊆ occ ends c P := by
  intro e he
  obtain ⟨i, hi, rfl⟩ := mem_image.mp he
  exact mem_occ.mpr ⟨i, by rw [mem_cls.mp hi]; exact hp, rfl⟩

omit [DecidableEq ι] in
theorem not_isDiag_of_mem_occ {ends : ι → Sym2 V} (hnd : ∀ i, ¬ (ends i).IsDiag) (c : ι → κ)
    (P : Finset κ) : ∀ e ∈ occ ends c P, ¬ e.IsDiag := by
  intro e he
  obtain ⟨i, -, rfl⟩ := mem_occ.mp he
  exact hnd i

/-- The copies with one of the two colours `p`, `p'`. -/
def pairSet (c : ι → κ) (p p' : κ) : Finset ι := {i | c i = p ∨ c i = p'}

omit [DecidableEq ι] in
theorem occ_pair (ends : ι → Sym2 V) (c : ι → κ) (p p' : κ) :
    occ ends c {p, p'} = (pairSet c p p').image ends := by
  unfold occ pairSet
  congr 1
  ext i
  simp

/-! ### Exchanging two colours on a set of copies -/

/-- Exchange the colours `p` and `p'` on the copies in `I₀`. -/
def recolour (p p' : κ) (I₀ : Finset ι) (c : ι → κ) : ι → κ :=
  fun i => if i ∈ I₀ then Equiv.swap p p' (c i) else c i

omit [Fintype ι] in
theorem recolour_recolour (p p' : κ) (I₀ : Finset ι) (c : ι → κ) :
    recolour p p' I₀ (recolour p p' I₀ c) = c := by
  funext i
  unfold recolour
  split_ifs <;> simp

omit [Fintype ι] in
theorem recolour_comm (p p' : κ) (I₀ : Finset ι) (c : ι → κ) :
    recolour p p' I₀ c = recolour p' p I₀ c := by
  unfold recolour
  rw [Equiv.swap_comm]

omit [Fintype ι] in
theorem recolour_mem_iff {p p' : κ} {P : Finset κ} (hP : p ∈ P ↔ p' ∈ P) (I₀ : Finset ι)
    (c : ι → κ) (i : ι) : recolour p p' I₀ c i ∈ P ↔ c i ∈ P := by
  unfold recolour
  split_ifs
  · by_cases h1 : c i = p
    · rw [h1, Equiv.swap_apply_left]; exact hP.symm
    · by_cases h2 : c i = p'
      · rw [h2, Equiv.swap_apply_right]; exact hP
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  · rfl

/-- The edges occupied by a set of colours that contains both or neither of
the exchanged colours do not change. -/
theorem occ_recolour (ends : ι → Sym2 V) {p p' : κ} {P : Finset κ} (hP : p ∈ P ↔ p' ∈ P)
    (I₀ : Finset ι) (c : ι → κ) : occ ends (recolour p p' I₀ c) P = occ ends c P := by
  unfold occ
  congr 1
  ext i
  simp only [mem_filter, mem_univ, true_and]
  exact recolour_mem_iff hP I₀ c i

theorem pairSet_recolour (p p' : κ) (I₀ : Finset ι) (c : ι → κ) :
    pairSet (recolour p p' I₀ c) p p' = pairSet c p p' := by
  ext i
  have h := recolour_mem_iff (p := p) (p' := p') (P := {p, p'}) (by simp) I₀ c i
  simp only [mem_insert, mem_singleton] at h
  simp only [pairSet, mem_filter, mem_univ, true_and]
  exact h

theorem cls_recolour_of_ne {p p' q : κ} (hq : q ≠ p) (hq' : q ≠ p') (I₀ : Finset ι)
    (c : ι → κ) : cls (recolour p p' I₀ c) q = cls c q := by
  ext i
  simp only [mem_cls, recolour]
  split_ifs
  · rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_of_ne_of_ne hq hq']
  · rfl

theorem cls_recolour_left {p p' : κ} (hpp : p ≠ p') {I₀ : Finset ι} {c : ι → κ}
    (h : I₀ ⊆ pairSet c p p') : cls (recolour p p' I₀ c) p = cls c p ∆ I₀ := by
  ext i
  simp only [mem_cls, mem_symmDiff, recolour]
  by_cases hi : i ∈ I₀
  · have hi' := h hi
    simp only [pairSet, mem_filter, mem_univ, true_and] at hi'
    rcases hi' with h1 | h1
    · simp [hi, h1, hpp.symm]
    · simp [hi, h1, hpp.symm]
  · simp [hi]

theorem cls_recolour_right {p p' : κ} (hpp : p ≠ p') {I₀ : Finset ι} {c : ι → κ}
    (h : I₀ ⊆ pairSet c p p') : cls (recolour p p' I₀ c) p' = cls c p' ∆ I₀ := by
  rw [recolour_comm]
  refine cls_recolour_left hpp.symm ?_
  intro i hi
  have hi' := h hi
  simp only [pairSet, mem_filter, mem_univ, true_and] at hi' ⊢
  exact hi'.symm

/-! ### Switching along copies that join two sites -/

open Classical in
/-- A set of copies inside `J` with odd sites `{u} ∆ {v}`, when there is
one. -/
def sel (ends : ι → Sym2 V) (u v : V) (J : Finset ι) : Finset ι :=
  if h : ∃ I ⊆ J, src ends I = {u} ∆ {v} then h.choose else ∅

omit [DecidableEq ι] [Fintype ι] in
theorem sel_subset (ends : ι → Sym2 V) (u v : V) (J : Finset ι) : sel ends u v J ⊆ J := by
  unfold sel
  split_ifs with h
  · exact h.choose_spec.1
  · exact empty_subset _

omit [DecidableEq ι] [Fintype ι] in
theorem src_sel {ends : ι → Sym2 V} {u v : V} {J : Finset ι}
    (h : ∃ I ⊆ J, src ends I = {u} ∆ {v}) : src ends (sel ends u v J) = {u} ∆ {v} := by
  unfold sel
  split_ifs
  exact h.choose_spec.2

/-- Exchange the colours `p` and `p'` on copies of these two colours that
join `u` and `v`, chosen as a function of the set of copies of the two
colours. -/
def switch (ends : ι → Sym2 V) (p p' : κ) (u v : V) (c : ι → κ) : ι → κ :=
  recolour p p' (sel ends u v (pairSet c p p')) c

theorem switch_switch (ends : ι → Sym2 V) (p p' : κ) (u v : V) (c : ι → κ) :
    switch ends p p' u v (switch ends p p' u v c) = c := by
  unfold switch
  rw [pairSet_recolour, recolour_recolour]

/-- The two sites are joined in the edges occupied by two colours exactly
when some copies of these colours have them as odd sites. -/
theorem exists_src_pair_iff {ends : ι → Sym2 V} (hnd : ∀ i, ¬ (ends i).IsDiag) (c : ι → κ)
    (p p' : κ) (u v : V) :
    (∃ I ⊆ pairSet c p p', src ends I = {u} ∆ {v}) ↔ Conn (occ ends c {p, p'}) u v := by
  rw [exists_src_eq_iff, ← occ_pair]
  exact exists_bdry_pair_iff (not_isDiag_of_mem_occ hnd c _)

variable [Fintype κ]

/-- The colourings in which the copies of each colour `q` have the odd
sites `A q`. -/
def colourings (ends : ι → Sym2 V) (A : κ → Finset V) : Finset (ι → κ) :=
  {c | ∀ q, src ends (cls c q) = A q}

theorem mem_colourings {ends : ι → Sym2 V} {A : κ → Finset V} {c : ι → κ} :
    c ∈ colourings ends A ↔ ∀ q, src ends (cls c q) = A q := by
  simp [colourings]

/-- In a colouring with sources `x, y` in the colour `p`, the two sites are
joined in the edges of every set of colours that contains `p`. -/
theorem conn_of_mem_colourings {ends : ι → Sym2 V} (hnd : ∀ i, ¬ (ends i).IsDiag)
    {A : κ → Finset V} {c : ι → κ} (hc : c ∈ colourings ends A) {p : κ} {x y : V}
    (hA : A p = {x} ∆ {y}) {P : Finset κ} (hp : p ∈ P) : Conn (occ ends c P) x y := by
  obtain ⟨F, hF, hb⟩ := exists_bdry_eq_src ends (cls c p)
  refine conn_of_bdry_eq (not_isDiag_of_mem_occ hnd c P)
    (hF.trans (image_cls_subset_occ ends c hp)) ?_
  rw [hb, mem_colourings.mp hc p, hA]

/-- **Switching two colours.** Among the colourings in which `u` and `v` are
joined in the edges of the colours `p` and `p'`, those with sources `A` and
those with `u, v` added to the sources of both colours have the same total
weight, for every weight that does not see an exchange of the two colours. -/
theorem sum_colourings_switch {ends : ι → Sym2 V} (hnd : ∀ i, ¬ (ends i).IsDiag) {p p' : κ}
    (hpp : p ≠ p') (u v : V) {A A' : κ → Finset V} (hp : A' p = A p ∆ ({u} ∆ {v}))
    (hp' : A' p' = A p' ∆ ({u} ∆ {v})) (hq : ∀ q, q ≠ p → q ≠ p' → A' q = A q)
    (Φ : (ι → κ) → ℝ) (hΦ : ∀ c I₀, Φ (recolour p p' I₀ c) = Φ c) :
    ∑ c ∈ colourings ends A, connInd (occ ends c {p, p'}) u v * Φ c =
      ∑ c ∈ colourings ends A', connInd (occ ends c {p, p'}) u v * Φ c := by
  classical
  have key : ∀ B B' : κ → Finset V, B' p = B p ∆ ({u} ∆ {v}) → B' p' = B p' ∆ ({u} ∆ {v}) →
      (∀ q, q ≠ p → q ≠ p' → B' q = B q) → ∀ c ∈ colourings ends B,
      Conn (occ ends c {p, p'}) u v → switch ends p p' u v c ∈ colourings ends B' := by
    intro B B' h1 h2 h3 c hc hconn
    rw [mem_colourings] at hc ⊢
    have hfeas := (exists_src_pair_iff hnd c p p' u v).mpr hconn
    intro q
    by_cases hqp : q = p
    · subst hqp
      rw [switch, cls_recolour_left hpp (sel_subset _ _ _ _), src_symmDiff, src_sel hfeas, hc,
        h1]
    · by_cases hqp' : q = p'
      · subst hqp'
        rw [switch, cls_recolour_right hpp (sel_subset _ _ _ _), src_symmDiff, src_sel hfeas,
          hc, h2]
      · rw [switch, cls_recolour_of_ne hqp hqp', hc, h3 q hqp hqp']
  have hres : ∀ B : κ → Finset V,
      ∑ c ∈ colourings ends B, connInd (occ ends c {p, p'}) u v * Φ c =
        ∑ c ∈ colourings ends B with Conn (occ ends c {p, p'}) u v, Φ c := by
    intro B
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun c _ => ?_
    unfold connInd
    split_ifs <;> simp
  have hocc : ∀ c, occ ends (switch ends p p' u v c) {p, p'} = occ ends c {p, p'} :=
    fun c => occ_recolour ends (p := p) (p' := p') (P := {p, p'}) (by simp) _ c
  rw [hres A, hres A']
  refine Finset.sum_nbij' (switch ends p p' u v) (switch ends p p' u v) ?_ ?_ ?_ ?_ ?_
  · intro c hc
    rw [mem_filter] at hc ⊢
    exact ⟨key A A' hp hp' hq c hc.1 hc.2, by rw [hocc]; exact hc.2⟩
  · intro c hc
    rw [mem_filter] at hc ⊢
    refine ⟨key A' A ?_ ?_ (fun q h1 h2 => (hq q h1 h2).symm) c hc.1 hc.2,
      by rw [hocc]; exact hc.2⟩
    · rw [hp, symmDiff_symmDiff_cancel_right]
    · rw [hp', symmDiff_symmDiff_cancel_right]
  · intro c _; exact switch_switch ends p p' u v c
  · intro c _; exact switch_switch ends p p' u v c
  · intro c _; exact (hΦ c _).symm

/-- **A colour with two sources.** The colourings with sources `x, y` in the
colour `p` have the weight of the colourings with no source in `p`, the
sources `x, y` added to those of `p'`, and `x` joined to `y` in the edges of
the two colours. -/
theorem sum_colourings_pair {ends : ι → Sym2 V} (hnd : ∀ i, ¬ (ends i).IsDiag) {p p' : κ}
    (hpp : p ≠ p') (x y : V) {A A₀ : κ → Finset V} (hA : A p = {x} ∆ {y}) (h0 : A₀ p = ∅)
    (h0' : A₀ p' = A p' ∆ ({x} ∆ {y})) (hq : ∀ q, q ≠ p → q ≠ p' → A₀ q = A q)
    (Φ : (ι → κ) → ℝ) (hΦ : ∀ c I₀, Φ (recolour p p' I₀ c) = Φ c) :
    ∑ c ∈ colourings ends A, Φ c =
      ∑ c ∈ colourings ends A₀, connInd (occ ends c {p, p'}) x y * Φ c := by
  have h1 : ∑ c ∈ colourings ends A, Φ c =
      ∑ c ∈ colourings ends A, connInd (occ ends c {p, p'}) x y * Φ c := by
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [connInd_of_conn (conn_of_mem_colourings hnd hc hA (by simp)), one_mul]
  rw [h1]
  refine sum_colourings_switch hnd hpp x y ?_ h0' hq Φ hΦ
  rw [h0, hA, symmDiff_self, Finset.bot_eq_empty]

/-! ### Four marks -/

/-- The sources `X` in the colour `p`, `Y` in the colour `p'` and `B q` in
every other colour `q`. -/
def pairSrc (p p' : κ) (X Y : Finset V) (B : κ → Finset V) : κ → Finset V :=
  fun q => if q = p then X else if q = p' then Y else B q

omit [DecidableEq V] [Fintype κ] in
theorem pairSrc_left (p p' : κ) (X Y : Finset V) (B : κ → Finset V) :
    pairSrc p p' X Y B p = X := by
  simp [pairSrc]

omit [DecidableEq V] [Fintype κ] in
theorem pairSrc_right {p p' : κ} (hpp : p ≠ p') (X Y : Finset V) (B : κ → Finset V) :
    pairSrc p p' X Y B p' = Y := by
  simp [pairSrc, hpp.symm]

omit [DecidableEq V] [Fintype κ] in
theorem pairSrc_of_ne {p p' q : κ} (hq : q ≠ p) (hq' : q ≠ p') (X Y : Finset V)
    (B : κ → Finset V) : pairSrc p p' X Y B q = B q := by
  simp [pairSrc, hq, hq']

/-- **The meeting weight seen from the vacuum.** For two colours `p ≠ p'` and
four marks: among the colourings in which the four marks are together in the
edges of the two colours, those with the pair `i, j` in `p` and the pair
`k, l` in `p'` have the weight of those with all four marks in `p'`. So the
meeting weight does not depend on the pairing. -/
theorem sum_colourings_meetInd {ends : ι → Sym2 V} (hnd : ∀ i, ¬ (ends i).IsDiag) {p p' : κ}
    (hpp : p ≠ p') (i j k l : V) (B : κ → Finset V) (Φ : (ι → κ) → ℝ)
    (hΦ : ∀ c I₀, Φ (recolour p p' I₀ c) = Φ c) :
    ∑ c ∈ colourings ends (pairSrc p p' ({i} ∆ {j}) ({k} ∆ {l}) B),
        meetInd (occ ends c {p, p'}) i j k l * Φ c =
      ∑ c ∈ colourings ends (pairSrc p p' ∅ ({i} ∆ {j} ∆ {k} ∆ {l}) B),
        meetInd (occ ends c {p, p'}) i j k l * Φ c := by
  have s1 : ({i} ∆ {j} ∆ {k} ∆ {l} : Finset V) = ({k} ∆ {l}) ∆ ({i} ∆ {j}) := by
    rw [symmDiff_comm ({k} ∆ {l} : Finset V), ← symmDiff_assoc]
  have e4 := sum_colourings_switch hnd hpp i j
    (A := pairSrc p p' ({i} ∆ {j}) ({k} ∆ {l}) B)
    (A' := pairSrc p p' ∅ ({i} ∆ {j} ∆ {k} ∆ {l}) B)
    (by rw [pairSrc_left, pairSrc_left, symmDiff_self, Finset.bot_eq_empty])
    (by rw [pairSrc_right hpp, pairSrc_right hpp, s1])
    (fun q h1 h2 => by rw [pairSrc_of_ne h1 h2, pairSrc_of_ne h1 h2])
    (fun c => connInd (occ ends c {p, p'}) i k * connInd (occ ends c {p, p'}) i l * Φ c)
    (by
      intro c I₀
      dsimp only
      rw [occ_recolour ends (p := p) (p' := p') (P := {p, p'}) (by simp) I₀ c, hΦ])
  simpa only [meetInd, mul_assoc] using e4

/-- **Four marks at a fixed total.** For two colours `p ≠ p'` and four marks
`i, j, k, l`, repeated or not: the colourings with one pair of marks in `p`
and the other in `p'`, summed over the three pairings, less the colourings
with all four marks in `p'`, are twice the colourings of the first pairing in
which the four marks are together in the edges of the two colours. -/
theorem sum_colourings_meet {ends : ι → Sym2 V} (hnd : ∀ i, ¬ (ends i).IsDiag) {p p' : κ}
    (hpp : p ≠ p') (i j k l : V) (B : κ → Finset V) (Φ : (ι → κ) → ℝ)
    (hΦ : ∀ c I₀, Φ (recolour p p' I₀ c) = Φ c) :
    ∑ c ∈ colourings ends (pairSrc p p' ({i} ∆ {j}) ({k} ∆ {l}) B), Φ c +
        ∑ c ∈ colourings ends (pairSrc p p' ({i} ∆ {k}) ({j} ∆ {l}) B), Φ c +
        ∑ c ∈ colourings ends (pairSrc p p' ({i} ∆ {l}) ({j} ∆ {k}) B), Φ c -
        ∑ c ∈ colourings ends (pairSrc p p' ∅ ({i} ∆ {j} ∆ {k} ∆ {l}) B), Φ c =
      2 * ∑ c ∈ colourings ends (pairSrc p p' ({i} ∆ {j}) ({k} ∆ {l}) B),
        meetInd (occ ends c {p, p'}) i j k l * Φ c := by
  have hother : ∀ (X Y X' Y' : Finset V) (q : κ), q ≠ p → q ≠ p' →
      pairSrc p p' X Y B q = pairSrc p p' X' Y' B q := by
    intro X Y X' Y' q h1 h2
    rw [pairSrc_of_ne h1 h2, pairSrc_of_ne h1 h2]
  have s1 : ({i} ∆ {j} ∆ {k} ∆ {l} : Finset V) = ({k} ∆ {l}) ∆ ({i} ∆ {j}) := by
    rw [symmDiff_comm ({k} ∆ {l} : Finset V), ← symmDiff_assoc]
  have s2 : ({i} ∆ {j} ∆ {k} ∆ {l} : Finset V) = ({j} ∆ {l}) ∆ ({i} ∆ {k}) := by
    rw [symmDiff_comm ({j} ∆ {l} : Finset V), symmDiff_four_swap]
  have s3 : ({i} ∆ {j} ∆ {k} ∆ {l} : Finset V) = ({j} ∆ {k}) ∆ ({i} ∆ {l}) := by
    rw [symmDiff_comm ({j} ∆ {k} : Finset V), symmDiff_four_swap']
  have e1 := sum_colourings_pair hnd hpp i j
    (A := pairSrc p p' ({i} ∆ {j}) ({k} ∆ {l}) B)
    (A₀ := pairSrc p p' ∅ ({i} ∆ {j} ∆ {k} ∆ {l}) B) (pairSrc_left _ _ _ _ _)
    (pairSrc_left _ _ _ _ _) (by rw [pairSrc_right hpp, pairSrc_right hpp, s1])
    (hother _ _ _ _) Φ hΦ
  have e2 := sum_colourings_pair hnd hpp i k
    (A := pairSrc p p' ({i} ∆ {k}) ({j} ∆ {l}) B)
    (A₀ := pairSrc p p' ∅ ({i} ∆ {j} ∆ {k} ∆ {l}) B) (pairSrc_left _ _ _ _ _)
    (pairSrc_left _ _ _ _ _) (by rw [pairSrc_right hpp, pairSrc_right hpp, s2])
    (hother _ _ _ _) Φ hΦ
  have e3 := sum_colourings_pair hnd hpp i l
    (A := pairSrc p p' ({i} ∆ {l}) ({j} ∆ {k}) B)
    (A₀ := pairSrc p p' ∅ ({i} ∆ {j} ∆ {k} ∆ {l}) B) (pairSrc_left _ _ _ _ _)
    (pairSrc_left _ _ _ _ _) (by rw [pairSrc_right hpp, pairSrc_right hpp, s3])
    (hother _ _ _ _) Φ hΦ
  have hR := sum_colourings_meetInd hnd hpp i j k l B Φ hΦ
  rw [e1, e2, e3, hR, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c hc => ?_
  have hex : ∃ F ∈ (occ ends c {p, p'}).powerset,
      bdry F = ({i} ∆ {j} ∆ {k} ∆ {l} : Finset V) := by
    obtain ⟨F, hF, hb⟩ := exists_bdry_eq_src ends (cls c p')
    refine ⟨F, mem_powerset.mpr (hF.trans (image_cls_subset_occ ends c (by simp))), ?_⟩
    rw [hb, mem_colourings.mp hc p', pairSrc_right hpp]
  have h := connInd_sum_eq_two_meetInd (not_isDiag_of_mem_occ hnd c _) hex
  linear_combination Φ c * h

/-! ### Relabelling the colours -/

/-- The colours may be relabelled by a bijection. -/
theorem sum_colourings_comp {κ' : Type*} [DecidableEq κ'] [Fintype κ'] (ends : ι → Sym2 V)
    (e : κ ≃ κ') (A : κ' → Finset V) (Φ : (ι → κ') → ℝ) :
    ∑ c ∈ colourings ends (fun q => A (e q)), Φ (fun i => e (c i)) =
      ∑ c ∈ colourings ends A, Φ c := by
  refine Finset.sum_nbij' (fun c i => e (c i)) (fun c i => e.symm (c i)) ?_ ?_ ?_ ?_ ?_
  · intro c hc
    rw [mem_colourings] at hc ⊢
    intro q
    have hcls : cls (fun i => e (c i)) q = cls c (e.symm q) := by
      ext i
      simp [Equiv.eq_symm_apply]
    rw [hcls, hc, Equiv.apply_symm_apply]
  · intro c hc
    rw [mem_colourings] at hc ⊢
    intro q
    have hcls : cls (fun i => e.symm (c i)) q = cls c (e q) := by
      ext i
      simp [Equiv.symm_apply_eq]
    rw [hcls, hc]
  · intro c _; funext i; simp
  · intro c _; funext i; simp
  · intro c _; rfl

/-- The number of colourings as a sum. -/
theorem card_colourings_eq_sum (ends : ι → Sym2 V) (A : κ → Finset V) :
    (#(colourings ends A) : ℝ) = ∑ _c ∈ colourings ends A, (1 : ℝ) := by
  simp

end Colour

end HigherVoa.Ising
end

/-! ## Walsh -/
section
/-!
# Sixteen local variables with nonnegative mixed moments

The single-vertex argument of Proposition 3.1.

The four colours are the points of the plane `F2` over the field with two
elements. A local configuration is a pair of sign vectors `s, t` on `F2`,
each written as `(-1)^(a q(p) + u·p + c)` with `q(p) = p₁ p₂`. The sixteen
variables are

`ψ_{h,i} = (-1)^{q(i)} ∑_p (-1)^{i·p} s_p t_{p+h}`,

twice the variables `φ_{h,i}` of the manuscript, so that all values are
integers.

## Main statements

* `Ising.sum_psi_mul_psi`: `∑_{h,i} ψ_{h,i}(ℓ) ψ_{h,i}(ℓ') = 4 (s·s') (t·t')`.
* `Ising.sum_prod_sv_pow`: a monomial in the signs of one vector has sum
  `16` over the vector when all exponents are even, and `0` otherwise.
* `Ising.sum_prod_psi_nonneg`: every monomial in the sixteen variables has
  a nonnegative sum over the local configurations.
-/


open Finset

namespace HigherVoa.Ising

/-! ### Signs on the plane over two elements -/

/-- The plane over the field with two elements. Its points label the four
colours. -/
abbrev F2 : Type := ZMod 2 × ZMod 2

/-- The sign `(-1)^x`. -/
def sg (x : ZMod 2) : ℤ := if x = 0 then 1 else -1

theorem sg_add : ∀ x y : ZMod 2, sg (x + y) = sg x * sg y := by decide

theorem sg_mul_self : ∀ x : ZMod 2, sg x * sg x = 1 := by decide

@[simp] theorem sg_zero : sg 0 = 1 := by decide

@[simp] theorem sg_one : sg 1 = -1 := by decide

/-- The bilinear form `i·p`. -/
def dot (i p : F2) : ZMod 2 := i.1 * p.1 + i.2 * p.2

/-- The quadratic form `q(p) = p₁ p₂`. -/
def qf (p : F2) : ZMod 2 := p.1 * p.2

/-- The exchange of the two coordinates. -/
def J0 (p : F2) : F2 := (p.2, p.1)

/-- The multiple `b p` of a point. -/
def bm (b : ZMod 2) (p : F2) : F2 := (b * p.1, b * p.2)

theorem sum_zmod_two {M : Type*} [AddCommMonoid M] (g : ZMod 2 → M) : ∑ x, g x = g 0 + g 1 :=
  Fin.sum_univ_two g

theorem sum_F2 {M : Type*} [AddCommMonoid M] (f : F2 → M) :
    ∑ p, f p = f (0, 0) + f (0, 1) + f (1, 0) + f (1, 1) := by
  rw [Fintype.sum_prod_type, sum_zmod_two, sum_zmod_two, sum_zmod_two, ← add_assoc]

/-! ### Sums of multiplicative functions -/

theorem mul_sum_eq_of_mul {G : Type*} [Fintype G] [AddGroup G] (θ : G → ℤ)
    (hθ : ∀ x y, θ (x + y) = θ x * θ y) (g₀ : G) : θ g₀ * ∑ g, θ g = ∑ g, θ g := by
  rw [Finset.mul_sum]
  simp_rw [← hθ]
  exact Equiv.sum_comp (Equiv.addLeft g₀) θ

/-- A multiplicative function on a finite group that is not identically one
has sum zero. -/
theorem sum_eq_zero_of_mul {G : Type*} [Fintype G] [AddGroup G] (θ : G → ℤ)
    (hθ : ∀ x y, θ (x + y) = θ x * θ y) (g₀ : G) (h : θ g₀ ≠ 1) : ∑ g, θ g = 0 := by
  have h1 := mul_sum_eq_of_mul θ hθ g₀
  have h2 : (θ g₀ - 1) * ∑ g, θ g = 0 := by linear_combination h1
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact absurd (sub_eq_zero.mp h3) h
  · exact h3

/-- A multiplicative function on a finite group has a nonnegative sum. -/
theorem sum_nonneg_of_mul {G : Type*} [Fintype G] [AddGroup G] (θ : G → ℤ)
    (hθ : ∀ x y, θ (x + y) = θ x * θ y) : 0 ≤ ∑ g, θ g := by
  by_cases h : ∀ g, θ g = 1
  · simp [h]
  · push Not at h
    obtain ⟨g₀, hg₀⟩ := h
    rw [sum_eq_zero_of_mul θ hθ g₀ hg₀]

/-! ### Sign vectors -/

/-- The parameters `(a, u, c)` of a sign vector. -/
abbrev Par : Type := ZMod 2 × F2 × ZMod 2

/-- The sign vector `p ↦ (-1)^(a q(p) + u·p + c)`. -/
def sv (π : Par) (p : F2) : ℤ := sg (π.1 * qf p + dot π.2.1 p + π.2.2)

theorem sv_add (π π' : Par) (p : F2) : sv (π + π') p = sv π p * sv π' p := by
  rw [sv, sv, sv, ← sg_add]
  congr 1
  simp only [dot, Prod.fst_add, Prod.snd_add]
  ring

theorem sv_mul_self (π : Par) (p : F2) : sv π p * sv π p = 1 := sg_mul_self _

/-- The parameters of the sign vector that is `-1` at `p₀` and `1` elsewhere. -/
def deltaPar (p₀ : F2) : Par := (1, (p₀.2 + 1, p₀.1 + 1), (p₀.1 + 1) * (p₀.2 + 1))

theorem sv_deltaPar : ∀ p₀ p : F2, sv (deltaPar p₀) p = if p = p₀ then -1 else 1 := by decide

theorem card_par : Fintype.card Par = 16 := by decide

/-- A monomial in the four signs of a vector sums to `16` over the vectors
when every exponent is even, and to `0` otherwise. So the four signs are
independent and fair. -/
theorem sum_prod_sv_pow (n : F2 → ℕ) :
    ∑ π : Par, ∏ p, sv π p ^ n p = if ∀ p, Even (n p) then 16 else 0 := by
  have hmul : ∀ π π' : Par,
      ∏ p, sv (π + π') p ^ n p = (∏ p, sv π p ^ n p) * ∏ p, sv π' p ^ n p := by
    intro π π'
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun p _ => by rw [sv_add, mul_pow]
  split_ifs with h
  · have h1 : ∀ π : Par, ∏ p, sv π p ^ n p = 1 := fun π =>
      Finset.prod_eq_one fun p _ => by
        obtain ⟨k, hk⟩ := h p
        rw [hk, ← two_mul, pow_mul, pow_two, sv_mul_self, one_pow]
    simp only [h1, Finset.sum_const, Finset.card_univ, card_par]
    rfl
  · push Not at h
    obtain ⟨p₀, hp₀⟩ := h
    refine sum_eq_zero_of_mul _ hmul (deltaPar p₀) ?_
    have hval : ∏ p, sv (deltaPar p₀) p ^ n p = (-1) ^ n p₀ := by
      rw [Finset.prod_eq_single p₀]
      · simp [sv_deltaPar]
      · intro p _ hp
        simp [sv_deltaPar, hp]
      · intro h
        exact absurd (mem_univ _) h
    rw [hval, (Nat.not_even_iff_odd.mp hp₀).neg_one_pow]
    decide

/-! ### The sixteen variables -/

/-- A local configuration: the parameters of the two sign vectors `s`, `t`. -/
abbrev Loc : Type := Par × Par

/-- One term of `ψ_{h,i}`. -/
def wt (ℓ : Loc) (h i p : F2) : ℤ := sg (dot i p) * sv ℓ.1 p * sv ℓ.2 (p + h)

/-- The variable `ψ_{h,i} = (-1)^{q(i)} ∑_p (-1)^{i·p} s_p t_{p+h}` at the
index `k = (h, i)`. -/
def psi (ℓ : Loc) (k : F2 × F2) : ℤ :=
  sg (qf k.2) *
    (wt ℓ k.1 k.2 (0, 0) + wt ℓ k.1 k.2 (0, 1) + wt ℓ k.1 k.2 (1, 0) + wt ℓ k.1 k.2 (1, 1))

theorem one_add_one_zmod : (1 : ZMod 2) + 1 = 0 := by decide

/-- The scalar product of the sixteen variables at two configurations:
orthogonality of the signed Walsh matrix. -/
theorem sum_psi_mul_psi (ℓ ℓ' : Loc) :
    ∑ k : F2 × F2, psi ℓ k * psi ℓ' k =
      4 * ((∑ p, sv ℓ.1 p * sv ℓ'.1 p) * ∑ p, sv ℓ.2 p * sv ℓ'.2 p) := by
  simp only [Fintype.sum_prod_type, sum_zmod_two, psi, wt, dot, qf, Prod.mk_add_mk, mul_zero,
    mul_one, add_zero, zero_add, sg_zero, sg_one, one_add_one_zmod, one_mul]
  ring

/-- The variables with `h = 0` in terms of the two sign vectors. -/
theorem psi_zero (ℓ : Loc) (a : F2) :
    psi ℓ (0, a) = ∑ p, sg (qf a + dot a p) * (sv ℓ.1 p * sv ℓ.2 p) := by
  simp only [sum_F2, psi, wt, sg_add, add_zero]
  ring

/-! ### Coordinates adapted to the sixteen variables -/

/-- The coordinates `(δ, d, (b, λ), (w, r))` of a local configuration. -/
abbrev Coord : Type := ZMod 2 × ZMod 2 × (ZMod 2 × F2) × (F2 × ZMod 2)

/-- The configuration with `a = b + δ`, `v = w + b λ`, `u = λ + v` and
`c = r + d + q(λ)`. -/
def toLoc (x : Coord) : Loc :=
  ((x.2.2.1.1 + x.1, x.2.2.1.2 + (x.2.2.2.1 + bm x.2.2.1.1 x.2.2.1.2),
      x.2.2.2.2 + x.2.1 + qf x.2.2.1.2),
    (x.2.2.1.1, x.2.2.2.1 + bm x.2.2.1.1 x.2.2.1.2, x.2.1))

/-- The inverse of `toLoc`: `δ = a + b`, `λ = u + v`, `w = v + b λ` and
`r = c + d + q(λ)`. -/
def ofLoc (ℓ : Loc) : Coord :=
  (ℓ.1.1 + ℓ.2.1, ℓ.2.2.2, (ℓ.2.1, ℓ.1.2.1 + ℓ.2.2.1),
    (ℓ.2.2.1 + bm ℓ.2.1 (ℓ.1.2.1 + ℓ.2.2.1), ℓ.1.2.2 + ℓ.2.2.2 + qf (ℓ.1.2.1 + ℓ.2.2.1)))

set_option synthInstance.maxSize 1024 in
theorem ofLoc_toLoc_aux : ∀ (δ d b : ZMod 2) (lam w : F2) (r : ZMod 2),
    ofLoc (toLoc (δ, d, (b, lam), (w, r))) = (δ, d, (b, lam), (w, r)) := by
  decide +kernel

theorem toLoc_ofLoc_aux : ∀ (a : ZMod 2) (u : F2) (c b : ZMod 2) (v : F2) (d : ZMod 2),
    toLoc (ofLoc ((a, u, c), (b, v, d))) = ((a, u, c), (b, v, d)) := by
  decide +kernel

theorem ofLoc_toLoc (x : Coord) : ofLoc (toLoc x) = x := by
  obtain ⟨δ, d, ⟨b, lam⟩, ⟨w, r⟩⟩ := x
  exact ofLoc_toLoc_aux δ d b lam w r

theorem toLoc_ofLoc (ℓ : Loc) : toLoc (ofLoc ℓ) = ℓ := by
  obtain ⟨⟨a, u, c⟩, ⟨b, v, d⟩⟩ := ℓ
  exact toLoc_ofLoc_aux a u c b v d

/-- The change of coordinates on the local configurations. -/
def coordEquiv : Coord ≃ Loc := ⟨toLoc, ofLoc, ofLoc_toLoc, toLoc_ofLoc⟩

/-- When the two sign vectors have the same quadratic part, each row
`h` has one nonzero variable, and its sign is an affine character of `h`. -/
theorem psi_toLoc_zero : ∀ (d b : ZMod 2) (lam w : F2) (r : ZMod 2) (h i : F2),
    psi (toLoc (0, d, (b, lam), (w, r))) (h, i) =
      if i = lam + bm b (J0 h) then 4 * sg (dot w h + r) else 0 := by
  decide +kernel

/-- When the two sign vectors have different quadratic parts, all sixteen
variables are `±2`, with an exponent that is linear in `(b, λ, w, r)`. -/
theorem psi_toLoc_one : ∀ (d b : ZMod 2) (lam w : F2) (r : ZMod 2) (h i : F2),
    psi (toLoc (1, d, (b, lam), (w, r))) (h, i) =
      2 * sg (dot (J0 lam) i + dot w h + r + b * dot i h) := by
  decide +kernel

/-- **Nonnegative mixed moments.** Every monomial in the sixteen variables
has a nonnegative sum over the local configurations. -/
theorem sum_prod_psi_nonneg (m : Multiset (F2 × F2)) :
    0 ≤ ∑ ℓ : Loc, (m.map (psi ℓ)).prod := by
  rw [← Equiv.sum_comp coordEquiv, Fintype.sum_prod_type, sum_zmod_two]
  refine add_nonneg ?_ ?_
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_nonneg fun d _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_nonneg fun bl _ => ?_
    obtain ⟨b, lam⟩ := bl
    have hform : ∀ wr : F2 × ZMod 2,
        (m.map (psi (coordEquiv (0, d, (b, lam), wr)))).prod =
          (m.map fun k : F2 × F2 => if k.2 = lam + bm b (J0 k.1) then (4 : ℤ) else 0).prod *
            (m.map fun k : F2 × F2 => sg (dot wr.1 k.1 + wr.2)).prod := by
      intro wr
      obtain ⟨w, r⟩ := wr
      rw [← Multiset.prod_map_mul]
      congr 1
      refine Multiset.map_congr rfl fun k _ => ?_
      obtain ⟨h, i⟩ := k
      change psi (toLoc (0, d, (b, lam), (w, r))) (h, i) = _
      rw [psi_toLoc_zero]
      split_ifs <;> simp
    simp_rw [hform]
    rw [← Finset.mul_sum]
    refine mul_nonneg (Multiset.prod_nonneg ?_) (sum_nonneg_of_mul _ ?_)
    · intro z hz
      obtain ⟨k, -, rfl⟩ := Multiset.mem_map.mp hz
      split_ifs <;> norm_num
    · intro y y'
      rw [← Multiset.prod_map_mul]
      congr 1
      refine Multiset.map_congr rfl fun k _ => ?_
      rw [← sg_add]
      congr 1
      simp only [dot, Prod.fst_add, Prod.snd_add]
      ring
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_nonneg fun d _ => ?_
    have hform : ∀ y : (ZMod 2 × F2) × (F2 × ZMod 2),
        (m.map (psi (coordEquiv (1, d, y)))).prod =
          (m.map fun _ : F2 × F2 => (2 : ℤ)).prod *
            (m.map fun k : F2 × F2 =>
              sg (dot (J0 y.1.2) k.2 + dot y.2.1 k.1 + y.2.2 + y.1.1 * dot k.2 k.1)).prod := by
      intro y
      obtain ⟨⟨b, lam⟩, ⟨w, r⟩⟩ := y
      rw [← Multiset.prod_map_mul]
      congr 1
      refine Multiset.map_congr rfl fun k _ => ?_
      obtain ⟨h, i⟩ := k
      change psi (toLoc (1, d, (b, lam), (w, r))) (h, i) = _
      rw [psi_toLoc_one]
    simp_rw [hform]
    rw [← Finset.mul_sum]
    refine mul_nonneg (Multiset.prod_nonneg ?_) (sum_nonneg_of_mul _ ?_)
    · intro z hz
      obtain ⟨k, -, rfl⟩ := Multiset.mem_map.mp hz
      norm_num
    · intro y y'
      rw [← Multiset.prod_map_mul]
      congr 1
      refine Multiset.map_congr rfl fun k _ => ?_
      rw [← sg_add]
      congr 1
      simp only [dot, J0, Prod.fst_add, Prod.snd_add]
      ring

end HigherVoa.Ising
end

/-! ## FourColours -/
section
/-!
# The inequality at a fixed total

Proposition 3.1 of the manuscript, equations (11) and (12).

A total is a family of edge copies `ends : ι → Sym2 V` without loops. The
four colours are the points of the plane `F2`, and the four marks are `x a`
for `a : F2`, repeated or not. A pattern `P : F2 → F2` gives the mark `a`
the colour `P a`. The colourings counted for `P` are those in which the
copies of each colour have as odd sites the sites that carry an odd number
of marks of that colour.

The proof follows the manuscript. Every vertex carries two sign vectors on
`F2`. The sum `Xi`, over these, of the product over the edge copies of the
scalar products of the sixteen variables of `Walsh.lean` at the two ends,
with the insertions `ψ_{0,a}` at the marks, is computed twice. In the
sixteen variables it is a sum of products over the vertices of the
nonnegative sums of `Ising.sum_prod_psi_nonneg`. In the sign vectors it is a
positive multiple of the sum over the patterns of the weight of the pattern
times the square of its number of colourings. A pattern with an odd number
of marks in some colour has no colouring, the four constant patterns have
total weight `-4`, and the patterns of each pairing have total weight `4`.

The marks may coincide. The manuscript takes four distinct marks and treats
coincidences afterwards by leaves; with the statements below that step is
not needed.

## Main statements

* `Ising.sum_ow_ncol_nonneg`: the weighted sum of the squares of the numbers
  of colourings over the patterns is nonnegative.
* `Ising.sum_ow_ncol`: this sum is four times the squares for the three
  pairings less the square for all four marks in one colour.
* `Ising.sq_lineCount_le`: `L² ≤ ∑_π R_π²`, the first part of (11).
* `Ising.meetCount_swap`, `Ising.meetCount_rotate`: the meeting count `T` is
  the same for the three pairings.
* `Ising.pairCount_sum_sub`: `∑_π R_π - L = 2 T`.
* `Ising.sum_pairCount_sub_mul_le`: the second part of (11).
* `Ising.pairCount_mul_le`: `R_π R_π' ≤ T (R_π + R_π')`, equation (12).
-/


noncomputable section

open Finset
open scoped symmDiff

namespace HigherVoa.Ising

/-! ### The four points of the plane -/

theorem F2_cases : ∀ a : F2, a = (0, 0) ∨ a = (0, 1) ∨ a = (1, 0) ∨ a = (1, 1) := by decide

theorem funext_F2 {α : Type*} {f g : F2 → α} (h₀₀ : f (0, 0) = g (0, 0))
    (h₀₁ : f (0, 1) = g (0, 1)) (h₁₀ : f (1, 0) = g (1, 0)) (h₁₁ : f (1, 1) = g (1, 1)) :
    f = g := by
  funext a
  rcases F2_cases a with rfl | rfl | rfl | rfl <;> assumption

theorem prod_zmod_two {M : Type*} [CommMonoid M] (g : ZMod 2 → M) : ∏ x, g x = g 0 * g 1 :=
  Fin.prod_univ_two g

theorem prod_F2 {M : Type*} [CommMonoid M] (f : F2 → M) :
    ∏ p, f p = f (0, 0) * f (0, 1) * f (1, 0) * f (1, 1) := by
  rw [Fintype.prod_prod_type, prod_zmod_two, prod_zmod_two, prod_zmod_two, ← mul_assoc]

/-- Two distinct points can be moved to two given distinct points. -/
theorem exists_perm_two {α : Type*} [DecidableEq α] {p p' a b : α} (hp : p ≠ p')
    (hab : a ≠ b) : ∃ e : α ≃ α, e p = a ∧ e p' = b := by
  refine ⟨(Equiv.swap p a).trans (Equiv.swap (Equiv.swap p a p') b), ?_, ?_⟩
  · rw [Equiv.trans_apply, Equiv.swap_apply_left]
    refine Equiv.swap_apply_of_ne_of_ne ?_ hab
    intro h
    exact hp ((Equiv.swap p a).injective ((Equiv.swap_apply_left p a).trans h))
  · rw [Equiv.trans_apply, Equiv.swap_apply_left]

private abbrev parityXor (A B : Prop) : Prop := A ∧ ¬ B ∨ B ∧ ¬ A

/-- The parity of a sum of four bits. -/
theorem odd_bits_iff (A₁ A₂ A₃ A₄ : Prop) [Decidable A₁] [Decidable A₂] [Decidable A₃]
    [Decidable A₄] :
    Odd ((if A₁ then (1 : ℕ) else 0) + (if A₂ then 1 else 0) + (if A₃ then 1 else 0) +
        (if A₄ then 1 else 0)) ↔ parityXor (parityXor (parityXor A₁ A₂) A₃) A₄ := by
  by_cases h₁ : A₁ <;> by_cases h₂ : A₂ <;> by_cases h₃ : A₃ <;> by_cases h₄ : A₄ <;>
    simp +decide [h₁, h₂, h₃, h₄, parityXor]

variable {V : Type*} [DecidableEq V]

omit [DecidableEq V] in
theorem mem_ite_singleton {c : Prop} [Decidable c] {y z : V} :
    z ∈ (if c then ({y} : Finset V) else ∅) ↔ (c ∧ y = z) := by
  split_ifs with h <;> simp [h, eq_comm]

theorem symmDiff_empty_right (X : Finset V) : X ∆ ∅ = X := by
  ext z; simp [mem_symmDiff]

theorem symmDiff_empty_left (X : Finset V) : (∅ : Finset V) ∆ X = X := by
  ext z; simp [mem_symmDiff]

/-! ### Patterns of the four marks -/

/-- The number of the marks of the colour `q` at the site `z`, when the mark
`a` is at `x a` and has the colour `P a`. -/
def mcount (x : F2 → V) (P : F2 → F2) (q : F2) (z : V) : ℕ := #{a | P a = q ∧ x a = z}

/-- The sites that carry an odd number of marks of the colour `q`. -/
def srcPat (x : F2 → V) (P : F2 → F2) (q : F2) : Finset V :=
  {z ∈ univ.image x | Odd (mcount x P q z)}

theorem mem_srcPat {x : F2 → V} {P : F2 → F2} {q : F2} {z : V} :
    z ∈ srcPat x P q ↔ Odd (mcount x P q z) := by
  rw [srcPat, mem_filter, and_iff_right_iff_imp]
  intro h
  have hpos : 0 < mcount x P q z := h.pos
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
  rw [mem_filter] at ha
  exact mem_image.mpr ⟨a, mem_univ _, ha.2.2⟩

/-- The number of odd sites of a colour has the parity of the number of its
marks. -/
theorem odd_card_srcPat (x : F2 → V) (P : F2 → F2) (q : F2) :
    Odd #(srcPat x P q) ↔ Odd #{a | P a = q} := by
  have h1 : #{a | P a = q} = ∑ z ∈ univ.image x, mcount x P q z := by
    rw [Finset.card_eq_sum_card_fiberwise (f := x) (t := univ.image x)
      (fun a _ => mem_coe.mpr (mem_image_of_mem x (mem_univ a)))]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [mcount, Finset.filter_filter]
  rw [h1, Finset.odd_sum_iff_odd_card_odd]
  rfl

/-- The odd sites of a colour as a symmetric difference over the four
marks. -/
theorem srcPat_eq (x : F2 → V) (P : F2 → F2) (q : F2) :
    srcPat x P q =
      (if P (0, 0) = q then {x (0, 0)} else ∅) ∆ (if P (0, 1) = q then {x (0, 1)} else ∅) ∆
        (if P (1, 0) = q then {x (1, 0)} else ∅) ∆ (if P (1, 1) = q then {x (1, 1)} else ∅) := by
  ext z
  rw [mem_srcPat, mcount, Finset.card_filter, sum_F2]
  simp only [mem_symmDiff, mem_ite_singleton]
  exact odd_bits_iff _ _ _ _

/-- All four marks in the colour `(0, 1)`. -/
def patL : F2 → F2 := fun _ => (0, 1)

/-- The marks `(0, 0), (0, 1)` in the colour `(0, 0)` and the marks
`(1, 0), (1, 1)` in the colour `(0, 1)`. -/
def pat₁ : F2 → F2 := fun a => (0, a.1)

/-- The marks `(0, 0), (1, 0)` in the colour `(0, 0)` and the marks
`(0, 1), (1, 1)` in the colour `(0, 1)`. -/
def pat₂ : F2 → F2 := fun a => (0, a.2)

/-- The marks `(0, 0), (1, 1)` in the colour `(0, 0)` and the marks
`(0, 1), (1, 0)` in the colour `(0, 1)`. -/
def pat₃ : F2 → F2 := fun a => (0, a.1 + a.2)

theorem srcPat_patL (x : F2 → V) :
    srcPat x patL = pairSrc (0, 0) (0, 1) ∅
      ({x (0, 0)} ∆ {x (0, 1)} ∆ {x (1, 0)} ∆ {x (1, 1)}) fun _ => ∅ := by
  funext q
  rw [srcPat_eq]
  rcases F2_cases q with rfl | rfl | rfl | rfl <;>
    simp +decide [pairSrc]

theorem srcPat_pat₁ (x : F2 → V) :
    srcPat x pat₁ = pairSrc (0, 0) (0, 1) ({x (0, 0)} ∆ {x (0, 1)})
      ({x (1, 0)} ∆ {x (1, 1)}) fun _ => ∅ := by
  funext q
  rw [srcPat_eq]
  rcases F2_cases q with rfl | rfl | rfl | rfl <;>
    simp +decide [pairSrc, symmDiff_empty_left, symmDiff_empty_right]

theorem srcPat_pat₂ (x : F2 → V) :
    srcPat x pat₂ = pairSrc (0, 0) (0, 1) ({x (0, 0)} ∆ {x (1, 0)})
      ({x (0, 1)} ∆ {x (1, 1)}) fun _ => ∅ := by
  funext q
  rw [srcPat_eq]
  rcases F2_cases q with rfl | rfl | rfl | rfl <;>
    simp +decide [pairSrc, symmDiff_empty_left, symmDiff_empty_right]

theorem srcPat_pat₃ (x : F2 → V) :
    srcPat x pat₃ = pairSrc (0, 0) (0, 1) ({x (0, 0)} ∆ {x (1, 1)})
      ({x (0, 1)} ∆ {x (1, 0)}) fun _ => ∅ := by
  funext q
  rw [srcPat_eq]
  rcases F2_cases q with rfl | rfl | rfl | rfl <;>
    simp +decide [pairSrc, symmDiff_empty_left, symmDiff_empty_right]

/-- Four marks as a function on the plane. -/
def marks (i j k l : V) : F2 → V := fun a =>
  if a = (0, 0) then i else if a = (0, 1) then j else if a = (1, 0) then k else l

omit [DecidableEq V] in
theorem marks_zero_zero (i j k l : V) : marks i j k l (0, 0) = i := rfl

omit [DecidableEq V] in
theorem marks_zero_one (i j k l : V) : marks i j k l (0, 1) = j := rfl

omit [DecidableEq V] in
theorem marks_one_zero (i j k l : V) : marks i j k l (1, 0) = k := rfl

omit [DecidableEq V] in
theorem marks_one_one (i j k l : V) : marks i j k l (1, 1) = l := rfl

/-! ### Numbers of colourings -/

section Counts

variable {ι : Type*} [DecidableEq ι]

/-- The number of odd sites of a set of copies is even. -/
theorem even_card_src {ends : ι → Sym2 V} (hnd : ∀ i, ¬ (ends i).IsDiag) (I : Finset ι) :
    Even #(src ends I) := by
  obtain ⟨F, hF, hb⟩ := exists_bdry_eq_src ends I
  rw [← hb]
  have hF' : ∀ e ∈ F, ¬ e.IsDiag := by
    intro e he
    obtain ⟨i, -, rfl⟩ := mem_image.mp (hF he)
    exact hnd i
  have h := even_card_bdry_inter hF' (C := F.biUnion Sym2.toFinset) (by
    intro a b hab
    have ha : a ∈ F.biUnion Sym2.toFinset :=
      mem_biUnion.mpr ⟨s(a, b), hab, Sym2.mem_toFinset.mpr (Sym2.mem_mk_left a b)⟩
    have hb' : b ∈ F.biUnion Sym2.toFinset :=
      mem_biUnion.mpr ⟨s(a, b), hab, Sym2.mem_toFinset.mpr (Sym2.mem_mk_right a b)⟩
    exact ⟨fun _ => hb', fun _ => ha⟩)
  have hsub : bdry F ⊆ F.biUnion Sym2.toFinset := Finset.filter_subset _ _
  rwa [Finset.inter_eq_left.mpr hsub] at h

variable [Fintype ι]

/-- The number of colourings for the pattern `P` of the marks. -/
def ncol (ends : ι → Sym2 V) (x : F2 → V) (P : F2 → F2) : ℕ := #(colourings ends (srcPat x P))

/-- The number of colourings does not see a relabelling of the colours. -/
theorem ncol_comp (ends : ι → Sym2 V) (x : F2 → V) (e : F2 ≃ F2) (P : F2 → F2) :
    ncol ends x (fun a => e (P a)) = ncol ends x P := by
  have h := sum_colourings_comp ends e (srcPat x fun a => e (P a)) (fun _ => (1 : ℝ))
  have hs : (fun q => srcPat x (fun a => e (P a)) (e q)) = srcPat x P := by
    funext q
    ext z
    simp [mem_srcPat, mcount]
  rw [hs] at h
  have h' : (#(colourings ends (srcPat x P)) : ℝ) =
      #(colourings ends (srcPat x fun a => e (P a))) := by
    simpa using h
  unfold ncol
  exact_mod_cast h'.symm

/-- A pattern with an odd number of marks in some colour has no colouring. -/
theorem ncol_eq_zero {ends : ι → Sym2 V} (hnd : ∀ i, ¬ (ends i).IsDiag) (x : F2 → V)
    {P : F2 → F2} {q : F2} (h : Odd #{a | P a = q}) : ncol ends x P = 0 := by
  unfold ncol
  rw [Finset.card_eq_zero]
  refine Finset.eq_empty_of_forall_notMem fun c hc => ?_
  have h1 := mem_colourings.mp hc q
  have h2 := even_card_src hnd (cls c q)
  rw [h1] at h2
  exact Nat.not_even_iff_odd.mpr ((odd_card_srcPat x P q).mpr h) h2

theorem ncol_const (ends : ι → Sym2 V) (x : F2 → V) {P : F2 → F2} (h₁ : P (0, 0) = P (0, 1))
    (h₂ : P (0, 0) = P (1, 0)) (h₃ : P (0, 0) = P (1, 1)) : ncol ends x P = ncol ends x patL := by
  rw [← ncol_comp ends x (Equiv.swap (P (0, 0)) (0, 1)) P]
  congr 1
  refine funext_F2 ?_ ?_ ?_ ?_
  · exact Equiv.swap_apply_left _ _
  · rw [← h₁]; exact Equiv.swap_apply_left _ _
  · rw [← h₂]; exact Equiv.swap_apply_left _ _
  · rw [← h₃]; exact Equiv.swap_apply_left _ _

theorem ncol_pair₁ (ends : ι → Sym2 V) (x : F2 → V) {P : F2 → F2} (h₁ : P (0, 0) = P (0, 1))
    (h₂ : P (1, 0) = P (1, 1)) (h₃ : P (0, 0) ≠ P (1, 0)) : ncol ends x P = ncol ends x pat₁ := by
  obtain ⟨e, he, he'⟩ := exists_perm_two h₃ (show ((0, 0) : F2) ≠ (0, 1) by decide)
  rw [← ncol_comp ends x e P]
  congr 1
  refine funext_F2 ?_ ?_ ?_ ?_
  · exact he
  · rw [← h₁]; exact he
  · exact he'
  · rw [← h₂]; exact he'

theorem ncol_pair₂ (ends : ι → Sym2 V) (x : F2 → V) {P : F2 → F2} (h₁ : P (0, 0) = P (1, 0))
    (h₂ : P (0, 1) = P (1, 1)) (h₃ : P (0, 0) ≠ P (0, 1)) : ncol ends x P = ncol ends x pat₂ := by
  obtain ⟨e, he, he'⟩ := exists_perm_two h₃ (show ((0, 0) : F2) ≠ (0, 1) by decide)
  rw [← ncol_comp ends x e P]
  congr 1
  refine funext_F2 ?_ ?_ ?_ ?_
  · exact he
  · exact he'
  · rw [← h₁]; exact he
  · rw [← h₂]; exact he'

theorem ncol_pair₃ (ends : ι → Sym2 V) (x : F2 → V) {P : F2 → F2} (h₁ : P (0, 0) = P (1, 1))
    (h₂ : P (0, 1) = P (1, 0)) (h₃ : P (0, 0) ≠ P (0, 1)) : ncol ends x P = ncol ends x pat₃ := by
  obtain ⟨e, he, he'⟩ := exists_perm_two h₃ (show ((0, 0) : F2) ≠ (0, 1) by decide)
  rw [← ncol_comp ends x e P]
  congr 1
  refine funext_F2 ?_ ?_ ?_ ?_
  · exact he
  · exact he'
  · rw [← h₂]; exact he'
  · rw [← h₁]; exact he

end Counts

/-! ### The sum over the sign vectors, in the sixteen variables -/

section Vertex

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- The scalar product of the sixteen variables at the two ends of an edge. -/
theorem sum_prod_psi_edge (ω : V → Loc) {e : Sym2 V} (he : ¬ e.IsDiag) :
    ∑ k, ∏ y ∈ e.toFinset, psi (ω y) k =
      4 * ((∑ p, ∏ y ∈ e.toFinset, sv (ω y).1 p) * ∑ p, ∏ y ∈ e.toFinset, sv (ω y).2 p) := by
  induction e using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := fun h => he (Sym2.mk_isDiag_iff.mpr h)
    simp only [Sym2.toFinset_mk_eq, Finset.prod_pair hab]
    exact sum_psi_mul_psi (ω a) (ω b)

/-- The product over the edge copies, expanded in the two sign vectors: each
copy chooses a colour for the first vector and a colour for the second. -/
theorem prod_edges_psi (ends : ι → Sym2 V) (hnd : ∀ i, ¬ (ends i).IsDiag) (ω : V → Loc) :
    ∏ i, ∑ k, ∏ y ∈ (ends i).toFinset, psi (ω y) k =
      4 ^ Fintype.card ι *
        ((∑ c : ι → F2, ∏ i, ∏ y ∈ (ends i).toFinset, sv (ω y).1 (c i)) *
          ∑ c : ι → F2, ∏ i, ∏ y ∈ (ends i).toFinset, sv (ω y).2 (c i)) := by
  have h : ∀ i, ∑ k, ∏ y ∈ (ends i).toFinset, psi (ω y) k =
      4 * ((∑ p, ∏ y ∈ (ends i).toFinset, sv (ω y).1 p) *
        ∑ p, ∏ y ∈ (ends i).toFinset, sv (ω y).2 p) := fun i => sum_prod_psi_edge ω (hnd i)
  simp_rw [h]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Finset.prod_mul_distrib,
    Finset.prod_univ_sum, Finset.prod_univ_sum, Fintype.piFinset_univ]

omit [DecidableEq V] in
/-- The insertions at the marks, expanded in the two sign vectors: each mark
chooses one colour, the same for both vectors. -/
theorem prod_marks_psi (x : F2 → V) (ω : V → Loc) :
    ∏ a, psi (ω (x a)) (0, a) =
      ∑ P : F2 → F2, (∏ a, sg (qf a + dot a (P a))) *
        ((∏ a, sv (ω (x a)).1 (P a)) * ∏ a, sv (ω (x a)).2 (P a)) := by
  simp_rw [psi_zero]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]

/-- Evenness of all the degrees is the condition on the odd sites of the
colours. -/
theorem even_iff_mem_colourings (ends : ι → Sym2 V) (x : F2 → V) (c : ι → F2) (P : F2 → F2) :
    (∀ y p, Even (cdeg ends (cls c p) y + mcount x P p y)) ↔
      c ∈ colourings ends (srcPat x P) := by
  rw [mem_colourings]
  constructor
  · intro h q
    ext y
    rw [mem_src, mem_srcPat, ← Nat.even_add']
    exact h y q
  · intro h y q
    rw [Nat.even_add', ← mem_src, ← mem_srcPat, h q]

variable [Fintype V]

omit [DecidableEq ι] [Fintype ι] in
/-- A sum over the configurations of a product of local terms is the product
of the local sums. -/
theorem sum_pi_prod {R : Type*} [CommSemiring R] {S : Type*} [Fintype S] (g : V → S → R) :
    ∑ ω : V → S, ∏ y, g y (ω y) = ∏ y, ∑ ℓ, g y ℓ := by
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

omit [DecidableEq ι] [Fintype ι] in
/-- A sum over pairs of configurations of a product of a term in each is the
product of the two sums. -/
theorem sum_arrow_prod {R : Type*} [CommSemiring R] {S T : Type*} [Fintype S] [Fintype T]
    (F : (V → S) → R) (G : (V → T) → R) :
    ∑ ω : V → S × T, F (fun y => (ω y).1) * G (fun y => (ω y).2) = (∑ σ, F σ) * ∑ τ, G τ := by
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow V (fun _ => S) fun _ => T) _ _
    fun ω => rfl

omit [DecidableEq ι] in
/-- A product over the edge copies of terms at their ends, sorted by
vertex. -/
theorem prod_edges_eq_prod_vertices {R : Type*} [CommMonoid R] (ends : ι → Sym2 V)
    (f : ι → V → R) :
    ∏ i, ∏ y ∈ (ends i).toFinset, f i y = ∏ y, ∏ i with y ∈ ends i, f i y := by
  refine Finset.prod_comm' fun i y => ?_
  simp

/-- A product over the marks, sorted by vertex. -/
theorem prod_marks_eq_prod_vertices {R : Type*} [CommMonoid R] (x : F2 → V) (f : F2 → V → R) :
    ∏ a, f a (x a) = ∏ y, ∏ a with x a = y, f a y := by
  rw [← Finset.prod_fiberwise univ x fun a => f a (x a)]
  refine Finset.prod_congr rfl fun y _ => Finset.prod_congr rfl fun a ha => ?_
  rw [(mem_filter.mp ha).2]

/-- The sum, over two sign vectors at every vertex, of the product over the
edge copies of the scalar products of the sixteen variables at the two ends,
with the insertions `ψ_{0,a}` at the four marks. -/
def Xi (ends : ι → Sym2 V) (x : F2 → V) : ℤ :=
  ∑ ω : V → Loc, (∏ i, ∑ k, ∏ y ∈ (ends i).toFinset, psi (ω y) k) * ∏ a, psi (ω (x a)) (0, a)

/-- Expanded in the sixteen variables, the sum is a sum of products over the
vertices of nonnegative local sums. -/
theorem Xi_nonneg (ends : ι → Sym2 V) (x : F2 → V) : 0 ≤ Xi ends x := by
  have h1 : ∀ ω : V → Loc,
      (∏ i, ∑ k, ∏ y ∈ (ends i).toFinset, psi (ω y) k) * ∏ a, psi (ω (x a)) (0, a) =
        ∑ kk : ι → F2 × F2, ∏ y, ((∏ i with y ∈ ends i, psi (ω y) (kk i)) *
          ∏ a with x a = y, psi (ω y) (0, a)) := by
    intro ω
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kk _ => ?_
    rw [prod_edges_eq_prod_vertices ends fun i y => psi (ω y) (kk i),
      prod_marks_eq_prod_vertices x fun a y => psi (ω y) (0, a), ← Finset.prod_mul_distrib]
  unfold Xi
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_nonneg fun kk _ => ?_
  rw [sum_pi_prod fun y ℓ => (∏ i with y ∈ ends i, psi ℓ (kk i)) *
    ∏ a with x a = y, psi ℓ (0, a)]
  refine Finset.prod_nonneg fun y _ => ?_
  have h2 := sum_prod_psi_nonneg ((univ.filter fun i => y ∈ ends i).val.map kk +
    (univ.filter fun a => x a = y).val.map fun a => ((0 : F2), a))
  refine le_of_le_of_eq h2 (Finset.sum_congr rfl fun ℓ _ => ?_)
  rw [Multiset.map_add, Multiset.prod_add, Multiset.map_map, Multiset.map_map]
  rfl

/-! ### The same sum in the sign vectors -/

/-- The sum over one sign vector at every vertex of the product of its signs
along the copies, in the colours `c`, and at the marks, in the colours `P`. -/
def signSum (ends : ι → Sym2 V) (x : F2 → V) (c : ι → F2) (P : F2 → F2) : ℤ :=
  ∑ σ : V → Par, (∏ i, ∏ y ∈ (ends i).toFinset, sv (σ y) (c i)) * ∏ a, sv (σ (x a)) (P a)

omit [DecidableEq ι] in
/-- The sum over the sign vectors keeps the colourings in which every site
has an even degree in every colour, the marks included. -/
theorem signSum_eq (ends : ι → Sym2 V) (x : F2 → V) (c : ι → F2) (P : F2 → F2) :
    signSum ends x c P =
      if ∀ y p, Even (cdeg ends (cls c p) y + mcount x P p y) then 16 ^ Fintype.card V
      else 0 := by
  have h : ∀ σ : V → Par,
      (∏ i, ∏ y ∈ (ends i).toFinset, sv (σ y) (c i)) * ∏ a, sv (σ (x a)) (P a) =
        ∏ y, ∏ p, sv (σ y) p ^ (cdeg ends (cls c p) y + mcount x P p y) := by
    intro σ
    rw [prod_edges_eq_prod_vertices ends fun i y => sv (σ y) (c i),
      prod_marks_eq_prod_vertices x fun a y => sv (σ y) (P a), ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun y _ => ?_
    rw [← Finset.prod_fiberwise' _ c fun p => sv (σ y) p,
      ← Finset.prod_fiberwise' _ P fun p => sv (σ y) p, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    have e1 : #{i ∈ ({i | y ∈ ends i} : Finset ι) | c i = p} = cdeg ends (cls c p) y := by
      rw [cdeg, cls, Finset.filter_comm]
    have e2 : #{a ∈ ({a | x a = y} : Finset F2) | P a = p} = mcount x P p y := by
      rw [mcount, Finset.filter_comm, Finset.filter_filter]
    rw [Finset.prod_const, Finset.prod_const, ← pow_add, e1, e2]
  unfold signSum
  simp_rw [h]
  rw [sum_pi_prod fun y π => ∏ p, sv π p ^ (cdeg ends (cls c p) y + mcount x P p y)]
  simp_rw [sum_prod_sv_pow]
  rw [Fintype.prod_ite_zero, Finset.prod_const, Finset.card_univ]

/-- Summed over the colours of the copies, the sign sums count the
colourings of the pattern. -/
theorem sum_signSum (ends : ι → Sym2 V) (x : F2 → V) (P : F2 → F2) :
    ∑ c : ι → F2, signSum ends x c P = 16 ^ Fintype.card V * (ncol ends x P : ℤ) := by
  simp_rw [signSum_eq, even_iff_mem_colourings]
  rw [Fintype.sum_ite_mem, Finset.sum_const, nsmul_eq_mul]
  exact mul_comm _ _

/-- Expanded in the sign vectors, the sum is a multiple of the sum over the
patterns of the weight of the pattern times the square of a sum of sign
sums. -/
theorem Xi_eq (ends : ι → Sym2 V) (hnd : ∀ i, ¬ (ends i).IsDiag) (x : F2 → V) :
    Xi ends x = 4 ^ Fintype.card ι * ∑ P : F2 → F2,
      (∏ a, sg (qf a + dot a (P a))) * (∑ c : ι → F2, signSum ends x c P) ^ 2 := by
  have h : ∀ ω : V → Loc,
      (∏ i, ∑ k, ∏ y ∈ (ends i).toFinset, psi (ω y) k) * ∏ a, psi (ω (x a)) (0, a) =
        4 ^ Fintype.card ι * ∑ P : F2 → F2, (∏ a, sg (qf a + dot a (P a))) *
          (((∑ c : ι → F2, ∏ i, ∏ y ∈ (ends i).toFinset, sv (ω y).1 (c i)) *
              ∏ a, sv (ω (x a)).1 (P a)) *
            ((∑ c : ι → F2, ∏ i, ∏ y ∈ (ends i).toFinset, sv (ω y).2 (c i)) *
              ∏ a, sv (ω (x a)).2 (P a))) := by
    intro ω
    rw [prod_edges_psi ends hnd ω, prod_marks_psi x ω, mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun P _ => ?_
    ring
  have hs : ∀ P : F2 → F2,
      ∑ σ : V → Par, (∑ c : ι → F2, ∏ i, ∏ y ∈ (ends i).toFinset, sv (σ y) (c i)) *
        ∏ a, sv (σ (x a)) (P a) = ∑ c : ι → F2, signSum ends x c P := by
    intro P
    unfold signSum
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun σ _ => Finset.sum_mul _ _ _
  unfold Xi
  simp_rw [h]
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  rw [sq, ← hs P]
  exact sum_arrow_prod
    (fun σ : V → Par => (∑ c : ι → F2, ∏ i, ∏ y ∈ (ends i).toFinset, sv (σ y) (c i)) *
      ∏ a, sv (σ (x a)) (P a))
    (fun σ : V → Par => (∑ c : ι → F2, ∏ i, ∏ y ∈ (ends i).toFinset, sv (σ y) (c i)) *
      ∏ a, sv (σ (x a)) (P a))

/-- The weighted sum of the squares of the numbers of colourings over the
patterns is nonnegative, on a finite vertex set. -/
theorem sum_ow_ncol_nonneg_of_fintype (ends : ι → Sym2 V) (hnd : ∀ i, ¬ (ends i).IsDiag)
    (x : F2 → V) :
    0 ≤ ∑ P : F2 → F2, (∏ a, sg (qf a + dot a (P a))) * (ncol ends x P : ℤ) ^ 2 := by
  have h := Xi_nonneg ends x
  rw [Xi_eq ends hnd x] at h
  have h' : ∑ P : F2 → F2,
      (∏ a, sg (qf a + dot a (P a))) * (∑ c : ι → F2, signSum ends x c P) ^ 2 =
        (16 ^ Fintype.card V) ^ 2 *
          ∑ P : F2 → F2, (∏ a, sg (qf a + dot a (P a))) * (ncol ends x P : ℤ) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [sum_signSum]
    ring
  rw [h'] at h
  exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right h (by positivity))
    (by positivity)

end Vertex

/-! ### From a finite vertex type to any vertex type -/

section Transfer

variable {ι : Type*} [DecidableEq ι] {V' : Type*} [DecidableEq V']

omit [DecidableEq ι] in
theorem cdeg_map {g : V' → V} (hg : Function.Injective g) (ends' : ι → Sym2 V')
    (I : Finset ι) (y : V') : cdeg (fun i => (ends' i).map g) I (g y) = cdeg ends' I y := by
  unfold cdeg
  congr 1
  refine Finset.filter_congr fun i _ => ?_
  rw [Sym2.mem_map]
  constructor
  · rintro ⟨a, ha, hga⟩
    rwa [← hg hga]
  · exact fun h => ⟨y, h, rfl⟩

omit [DecidableEq ι] [DecidableEq V'] in
theorem cdeg_map_of_forall_ne {g : V' → V} (ends' : ι → Sym2 V') (I : Finset ι) {z : V}
    (hz : ∀ y, g y ≠ z) : cdeg (fun i => (ends' i).map g) I z = 0 := by
  unfold cdeg
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _ h
  obtain ⟨a, -, ha⟩ := Sym2.mem_map.mp h
  exact hz a ha

omit [DecidableEq ι] in
/-- The odd sites of copies carried along an injection. -/
theorem src_map {g : V' → V} (hg : Function.Injective g) (ends' : ι → Sym2 V')
    (I : Finset ι) : src (fun i => (ends' i).map g) I = (src ends' I).image g := by
  ext z
  rw [mem_src, mem_image]
  constructor
  · intro h
    by_cases hz : ∃ y, g y = z
    · obtain ⟨y, rfl⟩ := hz
      rw [cdeg_map hg] at h
      exact ⟨y, mem_src.mpr h, rfl⟩
    · push Not at hz
      rw [cdeg_map_of_forall_ne ends' I hz] at h
      exact absurd h (by decide)
  · rintro ⟨y, hy, rfl⟩
    rw [cdeg_map hg]
    exact mem_src.mp hy

theorem mcount_map {g : V' → V} (hg : Function.Injective g) (x' : F2 → V') (P : F2 → F2)
    (q : F2) (y : V') : mcount (fun a => g (x' a)) P q (g y) = mcount x' P q y := by
  unfold mcount
  congr 1
  exact Finset.filter_congr fun a _ => and_congr_right fun _ => hg.eq_iff

/-- The odd sites of a pattern carried along an injection. -/
theorem srcPat_map {g : V' → V} (hg : Function.Injective g) (x' : F2 → V') (P : F2 → F2)
    (q : F2) : srcPat (fun a => g (x' a)) P q = (srcPat x' P q).image g := by
  ext z
  rw [mem_srcPat, mem_image]
  constructor
  · intro h
    have hpos : 0 < mcount (fun a => g (x' a)) P q z := h.pos
    obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
    rw [mem_filter] at ha
    obtain ⟨-, -, rfl⟩ := ha
    rw [mcount_map hg] at h
    exact ⟨x' a, mem_srcPat.mpr h, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    rw [mcount_map hg]
    exact mem_srcPat.mp hy

variable [Fintype ι]

/-- The number of colourings is the same after an injection of the vertices. -/
theorem ncol_map {g : V' → V} (hg : Function.Injective g) (ends' : ι → Sym2 V')
    (x' : F2 → V') (P : F2 → F2) :
    ncol (fun i => (ends' i).map g) (fun a => g (x' a)) P = ncol ends' x' P := by
  unfold ncol
  congr 1
  ext c
  rw [mem_colourings, mem_colourings]
  refine forall_congr' fun q => ?_
  rw [src_map hg, srcPat_map hg]
  exact (Finset.image_injective hg).eq_iff

end Transfer

section Square

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

theorem sum_ow_ncol_nonneg_of_subset (Λ : Finset V) (ends : ι → Sym2 V)
    (hnd : ∀ i, ¬ (ends i).IsDiag) (x : F2 → V) (hΛ : ∀ i, ∀ a ∈ ends i, a ∈ Λ)
    (hx : ∀ a, x a ∈ Λ) :
    0 ≤ ∑ P : F2 → F2, (∏ a, sg (qf a + dot a (P a))) * (ncol ends x P : ℤ) ^ 2 := by
  obtain ⟨ends', rfl⟩ : ∃ ends' : ι → Sym2 {a // a ∈ Λ},
      (fun i => (ends' i).map Subtype.val) = ends :=
    ⟨fun i => (ends i).attachWith (hΛ i), funext fun i => Sym2.attachWith_map_subtypeVal (hΛ i)⟩
  obtain ⟨x', rfl⟩ : ∃ x' : F2 → {a // a ∈ Λ}, (fun a => (x' a : V)) = x :=
    ⟨fun a => ⟨x a, hx a⟩, rfl⟩
  simp_rw [ncol_map Subtype.val_injective]
  exact sum_ow_ncol_nonneg_of_fintype ends' (fun i h => hnd i h.map) x'

/-- **The sign of the sum over the patterns.** The sum over the patterns of
the weight of the pattern times the square of its number of colourings is
nonnegative. -/
theorem sum_ow_ncol_nonneg (ends : ι → Sym2 V) (hnd : ∀ i, ¬ (ends i).IsDiag) (x : F2 → V) :
    0 ≤ ∑ P : F2 → F2, (∏ a, sg (qf a + dot a (P a))) * (ncol ends x P : ℤ) ^ 2 :=
  sum_ow_ncol_nonneg_of_subset ((univ.biUnion fun i => (ends i).toFinset) ∪ univ.image x)
    ends hnd x
    (fun i _ ha =>
      mem_union_left _ (mem_biUnion.mpr ⟨i, mem_univ _, Sym2.mem_toFinset.mpr ha⟩))
    (fun a => mem_union_right _ (mem_image_of_mem x (mem_univ a)))

end Square

/-! ### The patterns sorted by type -/

/-- The colours of the four marks, in the order `(0, 0), (0, 1), (1, 0),
(1, 1)` of the marks. -/
abbrev Tup : Type := F2 × F2 × F2 × F2

/-- The colours of the marks as a function. -/
def tupInv (t : Tup) : F2 → F2 := fun a =>
  if a = (0, 0) then t.1 else if a = (0, 1) then t.2.1 else if a = (1, 0) then t.2.2.1
  else t.2.2.2

/-- A pattern is its four values. -/
def tupEquiv : (F2 → F2) ≃ Tup where
  toFun P := (P (0, 0), P (0, 1), P (1, 0), P (1, 1))
  invFun := tupInv
  left_inv _ := funext_F2 rfl rfl rfl rfl
  right_inv _ := rfl

theorem sum_patterns {M : Type*} [AddCommMonoid M] (g : Tup → M) :
    ∑ P : F2 → F2, g (P (0, 0), P (0, 1), P (1, 0), P (1, 1)) = ∑ t, g t :=
  Fintype.sum_equiv tupEquiv _ _ fun _ => rfl

/-- All four marks have the same colour. -/
abbrev Dg (t : Tup) : Prop := t.1 = t.2.1 ∧ t.1 = t.2.2.1 ∧ t.1 = t.2.2.2

/-- The first two marks share a colour and the last two share another. -/
abbrev Pr₁ (t : Tup) : Prop := t.1 = t.2.1 ∧ t.2.2.1 = t.2.2.2 ∧ t.1 ≠ t.2.2.1

/-- The first and third marks share a colour and the other two share
another. -/
abbrev Pr₂ (t : Tup) : Prop := t.1 = t.2.2.1 ∧ t.2.1 = t.2.2.2 ∧ t.1 ≠ t.2.1

/-- The first and fourth marks share a colour and the other two share
another. -/
abbrev Pr₃ (t : Tup) : Prop := t.1 = t.2.2.2 ∧ t.2.1 = t.2.2.1 ∧ t.1 ≠ t.2.1

/-- Some colour has an odd number of marks. -/
abbrev OddF (t : Tup) : Prop :=
  ∃ q : F2, ((if t.1 = q then (1 : ℕ) else 0) + (if t.2.1 = q then 1 else 0) +
    (if t.2.2.1 = q then 1 else 0) + (if t.2.2.2 = q then 1 else 0)) % 2 = 1

/-- The weight of a pattern: the product of the Walsh signs of the marks. -/
def ow (t : Tup) : ℤ :=
  sg (qf (0, 0) + dot (0, 0) t.1) * sg (qf (0, 1) + dot (0, 1) t.2.1) *
    sg (qf (1, 0) + dot (1, 0) t.2.2.1) * sg (qf (1, 1) + dot (1, 1) t.2.2.2)

set_option synthInstance.maxSize 4096 in
/-- Every pattern is of exactly one of five types. -/
theorem classify : ∀ p₁ p₂ p₃ p₄ : F2,
    (Dg (p₁, p₂, p₃, p₄) ∧ ¬ Pr₁ (p₁, p₂, p₃, p₄) ∧ ¬ Pr₂ (p₁, p₂, p₃, p₄) ∧
        ¬ Pr₃ (p₁, p₂, p₃, p₄)) ∨
      (¬ Dg (p₁, p₂, p₃, p₄) ∧ Pr₁ (p₁, p₂, p₃, p₄) ∧ ¬ Pr₂ (p₁, p₂, p₃, p₄) ∧
        ¬ Pr₃ (p₁, p₂, p₃, p₄)) ∨
      (¬ Dg (p₁, p₂, p₃, p₄) ∧ ¬ Pr₁ (p₁, p₂, p₃, p₄) ∧ Pr₂ (p₁, p₂, p₃, p₄) ∧
        ¬ Pr₃ (p₁, p₂, p₃, p₄)) ∨
      (¬ Dg (p₁, p₂, p₃, p₄) ∧ ¬ Pr₁ (p₁, p₂, p₃, p₄) ∧ ¬ Pr₂ (p₁, p₂, p₃, p₄) ∧
        Pr₃ (p₁, p₂, p₃, p₄)) ∨
      (¬ Dg (p₁, p₂, p₃, p₄) ∧ ¬ Pr₁ (p₁, p₂, p₃, p₄) ∧ ¬ Pr₂ (p₁, p₂, p₃, p₄) ∧
        ¬ Pr₃ (p₁, p₂, p₃, p₄) ∧ OddF (p₁, p₂, p₃, p₄)) := by
  decide +kernel

/-- The four constant patterns have total weight `-4`. -/
theorem sum_ow_Dg : ∑ t : Tup, (if Dg t then ow t else 0) = -4 := by decide +kernel

/-- The patterns of each pairing have total weight `4`. -/
theorem sum_ow_Pr₁ : ∑ t : Tup, (if Pr₁ t then ow t else 0) = 4 := by decide +kernel

theorem sum_ow_Pr₂ : ∑ t : Tup, (if Pr₂ t then ow t else 0) = 4 := by decide +kernel

theorem sum_ow_Pr₃ : ∑ t : Tup, (if Pr₃ t then ow t else 0) = 4 := by decide +kernel

section Sorted

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- **The sum over the patterns.** The weighted sum of the squares of the
numbers of colourings is four times the squares for the three pairings less
the square for all four marks in one colour. -/
theorem sum_ow_ncol (ends : ι → Sym2 V) (hnd : ∀ i, ¬ (ends i).IsDiag) (x : F2 → V) :
    ∑ P : F2 → F2, (∏ a, sg (qf a + dot a (P a))) * (ncol ends x P : ℤ) ^ 2 =
      4 * ((ncol ends x pat₁ : ℤ) ^ 2 + (ncol ends x pat₂ : ℤ) ^ 2 +
        (ncol ends x pat₃ : ℤ) ^ 2 - (ncol ends x patL : ℤ) ^ 2) := by
  have hpt : ∀ P : F2 → F2, (∏ a, sg (qf a + dot a (P a))) * (ncol ends x P : ℤ) ^ 2 =
      (if Dg (P (0, 0), P (0, 1), P (1, 0), P (1, 1)) then
          ow (P (0, 0), P (0, 1), P (1, 0), P (1, 1)) else 0) * (ncol ends x patL : ℤ) ^ 2 +
        (if Pr₁ (P (0, 0), P (0, 1), P (1, 0), P (1, 1)) then
          ow (P (0, 0), P (0, 1), P (1, 0), P (1, 1)) else 0) * (ncol ends x pat₁ : ℤ) ^ 2 +
        (if Pr₂ (P (0, 0), P (0, 1), P (1, 0), P (1, 1)) then
          ow (P (0, 0), P (0, 1), P (1, 0), P (1, 1)) else 0) * (ncol ends x pat₂ : ℤ) ^ 2 +
        (if Pr₃ (P (0, 0), P (0, 1), P (1, 0), P (1, 1)) then
          ow (P (0, 0), P (0, 1), P (1, 0), P (1, 1)) else 0) * (ncol ends x pat₃ : ℤ) ^ 2 := by
    intro P
    have how : ∏ a, sg (qf a + dot a (P a)) = ow (P (0, 0), P (0, 1), P (1, 0), P (1, 1)) :=
      prod_F2 _
    rw [how]
    rcases classify (P (0, 0)) (P (0, 1)) (P (1, 0)) (P (1, 1)) with
      ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ |
        ⟨h0, h1, h2, h3, q, hq⟩
    · rw [if_pos h0, if_neg h1, if_neg h2, if_neg h3,
        ncol_const ends x h0.1 h0.2.1 h0.2.2]
      ring
    · rw [if_neg h0, if_pos h1, if_neg h2, if_neg h3,
        ncol_pair₁ ends x h1.1 h1.2.1 h1.2.2]
      ring
    · rw [if_neg h0, if_neg h1, if_pos h2, if_neg h3,
        ncol_pair₂ ends x h2.1 h2.2.1 h2.2.2]
      ring
    · rw [if_neg h0, if_neg h1, if_neg h2, if_pos h3,
        ncol_pair₃ ends x h3.1 h3.2.1 h3.2.2]
      ring
    · have hodd : Odd #{a | P a = q} := by
        rw [Finset.card_filter, sum_F2, Nat.odd_iff]
        exact hq
      rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3,
        ncol_eq_zero hnd x hodd]
      simp
  have hD := sum_patterns fun t => if Dg t then ow t else 0
  have h1 := sum_patterns fun t => if Pr₁ t then ow t else 0
  have h2 := sum_patterns fun t => if Pr₂ t then ow t else 0
  have h3 := sum_patterns fun t => if Pr₃ t then ow t else 0
  rw [Finset.sum_congr rfl fun P _ => hpt P, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul,
    ← Finset.sum_mul, hD, h1, h2, h3, sum_ow_Dg, sum_ow_Pr₁, sum_ow_Pr₂, sum_ow_Pr₃]
  ring

/-- The square inequality for the four canonical patterns. -/
theorem sq_ncol_patL_le (ends : ι → Sym2 V) (hnd : ∀ i, ¬ (ends i).IsDiag) (x : F2 → V) :
    ncol ends x patL ^ 2 ≤ ncol ends x pat₁ ^ 2 + ncol ends x pat₂ ^ 2 + ncol ends x pat₃ ^ 2 := by
  have h := sum_ow_ncol_nonneg ends hnd x
  rw [sum_ow_ncol ends hnd x] at h
  have h' : (ncol ends x patL : ℤ) ^ 2 ≤
      (ncol ends x pat₁ : ℤ) ^ 2 + (ncol ends x pat₂ : ℤ) ^ 2 + (ncol ends x pat₃ : ℤ) ^ 2 := by
    linarith
  exact_mod_cast h'

end Sorted

/-! ### Proposition 3.1 -/

section Total

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- `R`: the number of colourings with the marks `i, j` as the odd sites of
the first colour, the marks `k, l` as those of the second, and no odd site in
the other two. -/
def pairCount (ends : ι → Sym2 V) (i j k l : V) : ℝ :=
  #(colourings ends (pairSrc ((0, 0) : F2) (0, 1) ({i} ∆ {j}) ({k} ∆ {l}) fun _ => ∅))

/-- `L`: the number of colourings with the four marks as the odd sites of
one colour and no odd site in the other three. -/
def lineCount (ends : ι → Sym2 V) (i j k l : V) : ℝ :=
  #(colourings ends (pairSrc ((0, 0) : F2) (0, 1) ∅ ({i} ∆ {j} ∆ {k} ∆ {l}) fun _ => ∅))

/-- `T`: the number of the colourings counted by `pairCount` in which the
four marks are together in the edges of the two colours with sources. -/
def meetCount (ends : ι → Sym2 V) (i j k l : V) : ℝ :=
  ∑ c ∈ colourings ends (pairSrc ((0, 0) : F2) (0, 1) ({i} ∆ {j}) ({k} ∆ {l}) fun _ => ∅),
    meetInd (occ ends c {(0, 0), (0, 1)}) i j k l

theorem meetCount_nonneg (ends : ι → Sym2 V) (i j k l : V) : 0 ≤ meetCount ends i j k l :=
  Finset.sum_nonneg fun _ _ => meetInd_nonneg _ _ _ _ _

/-- `R_π ≥ T`, the third part of (11). -/
theorem meetCount_le_pairCount (ends : ι → Sym2 V) (i j k l : V) :
    meetCount ends i j k l ≤ pairCount ends i j k l := by
  unfold meetCount pairCount
  rw [card_colourings_eq_sum]
  exact Finset.sum_le_sum fun _ _ => meetInd_le_one _ _ _ _ _

/-- The meeting count, counted among the colourings with all four marks in
one colour. -/
theorem meetCount_eq (ends : ι → Sym2 V) (hnd : ∀ i, ¬ (ends i).IsDiag) (i j k l : V) :
    meetCount ends i j k l =
      ∑ c ∈ colourings ends
          (pairSrc ((0, 0) : F2) (0, 1) ∅ ({i} ∆ {j} ∆ {k} ∆ {l}) fun _ => ∅),
        meetInd (occ ends c {(0, 0), (0, 1)}) i j k l := by
  have h := sum_colourings_meetInd hnd (show ((0, 0) : F2) ≠ (0, 1) by decide) i j k l
    (fun _ => ∅) (fun _ => (1 : ℝ)) (fun _ _ => rfl)
  unfold meetCount
  simpa only [mul_one] using h

/-- **The meeting count is common to the pairings**: the pairing `ik|jl`. -/
theorem meetCount_swap (ends : ι → Sym2 V) (hnd : ∀ i, ¬ (ends i).IsDiag) (i j k l : V) :
    meetCount ends i k j l = meetCount ends i j k l := by
  rw [meetCount_eq ends hnd i k j l, meetCount_eq ends hnd i j k l,
    symmDiff_right_comm ({i} : Finset V) {k} {j}]
  refine Finset.sum_congr rfl fun c _ => ?_
  unfold meetInd
  ring

/-- **The meeting count is common to the pairings**: the pairing `il|jk`. -/
theorem meetCount_rotate (ends : ι → Sym2 V) (hnd : ∀ i, ¬ (ends i).IsDiag) (i j k l : V) :
    meetCount ends i l j k = meetCount ends i j k l := by
  rw [meetCount_eq ends hnd i l j k, meetCount_eq ends hnd i j k l,
    symmDiff_right_comm ({i} : Finset V) {l} {j},
    symmDiff_right_comm ({i} ∆ {j} : Finset V) {l} {k}]
  refine Finset.sum_congr rfl fun c _ => ?_
  unfold meetInd
  ring

/-- `L = ∑_π R_π - 2 T`. -/
theorem pairCount_sum_sub (ends : ι → Sym2 V) (hnd : ∀ i, ¬ (ends i).IsDiag) (i j k l : V) :
    pairCount ends i j k l + pairCount ends i k j l + pairCount ends i l j k -
      lineCount ends i j k l = 2 * meetCount ends i j k l := by
  have h := sum_colourings_meet hnd (show ((0, 0) : F2) ≠ (0, 1) by decide) i j k l
    (fun _ => ∅) (fun _ => (1 : ℝ)) (fun _ _ => rfl)
  simp only [← card_colourings_eq_sum, mul_one] at h
  exact h

/-- **The square inequality at a fixed total**, the first part of (11):
`L² ≤ ∑_π R_π²`. The marks may coincide. -/
theorem sq_lineCount_le (ends : ι → Sym2 V) (hnd : ∀ i, ¬ (ends i).IsDiag) (i j k l : V) :
    lineCount ends i j k l ^ 2 ≤
      pairCount ends i j k l ^ 2 + pairCount ends i k j l ^ 2 + pairCount ends i l j k ^ 2 := by
  have h := sq_ncol_patL_le ends hnd (marks i j k l)
  simp only [ncol, srcPat_patL, srcPat_pat₁, srcPat_pat₂, srcPat_pat₃, marks_zero_zero,
    marks_zero_one, marks_one_zero, marks_one_one] at h
  unfold lineCount pairCount
  exact_mod_cast h

/-- The second part of (11): `∑_{π<ρ} (R_π - T) (R_ρ - T) ≤ T²`. -/
theorem sum_pairCount_sub_mul_le (ends : ι → Sym2 V) (hnd : ∀ i, ¬ (ends i).IsDiag)
    (i j k l : V) :
    (pairCount ends i j k l - meetCount ends i j k l) *
          (pairCount ends i k j l - meetCount ends i j k l) +
        (pairCount ends i j k l - meetCount ends i j k l) *
          (pairCount ends i l j k - meetCount ends i j k l) +
        (pairCount ends i k j l - meetCount ends i j k l) *
          (pairCount ends i l j k - meetCount ends i j k l) ≤
      meetCount ends i j k l ^ 2 := by
  have hL := pairCount_sum_sub ends hnd i j k l
  have hsq := sq_lineCount_le ends hnd i j k l
  have hL' : lineCount ends i j k l = pairCount ends i j k l + pairCount ends i k j l +
      pairCount ends i l j k - 2 * meetCount ends i j k l := by linarith
  rw [hL'] at hsq
  nlinarith [hsq]

/-- **Equation (12)**: `R_π R_π' ≤ T (R_π + R_π')` for the pairings `ij|kl`
and `ik|jl` of four marks, repeated or not. -/
theorem pairCount_mul_le (ends : ι → Sym2 V) (hnd : ∀ i, ¬ (ends i).IsDiag) (i j k l : V) :
    pairCount ends i j k l * pairCount ends i k j l ≤
      meetCount ends i j k l * (pairCount ends i j k l + pairCount ends i k j l) := by
  have h1 := meetCount_le_pairCount ends i j k l
  have h2 := meetCount_le_pairCount ends i k j l
  have h3 := meetCount_le_pairCount ends i l j k
  rw [meetCount_swap ends hnd] at h2
  rw [meetCount_rotate ends hnd] at h3
  have hsum := sum_pairCount_sub_mul_le ends hnd i j k l
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h3),
    mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr h3), hsum]

end Total

end HigherVoa.Ising
end

/-! ## Transport -/
section
/-!
# Two observation sites at a fixed total

The fixed-total step in Proposition 3.2, before summing over totals.

The four colours are `(0, 0), (0, 1), (1, 0), (1, 1)`, the colours one to
four of the manuscript. For marks `x₁, …, x₄` and observation sites `u, v`,
`connCount` is the manuscript's `C_{uv}`: the colourings with sources
`x₁u, x₂u, x₃v, x₄v` in which `u` and `v` are joined in the colours two and
three. Switching these two colours gives the sources `x₁u, x₂v, x₃u, x₄v`.
In either form the connection is dropped, and the two colours that share a
root are grouped: the root is removed against a visit of the group to it.
Cauchy–Schwarz over the colourings and equation (12) then give the
inequality `S_M² ≤ T (Q₀ + Q₁)`.

## Main statements

* `Ising.connCount_switch`: the switch of the colours two and three.
* `Ising.sum_one_colourings_root₀`, `Ising.sum_one_colourings_root₁`: the
  two groupings at the common roots.
* `Ising.transport_fixed_total`: `S_M² ≤ T (Q₀ + Q₁)`.
-/


noncomputable section

open Finset
open scoped symmDiff

namespace HigherVoa.Ising

theorem symmDiff_cancel_right {α : Type*} [DecidableEq α] (X Y U : Finset α) :
    (X ∆ U) ∆ (Y ∆ U) = X ∆ Y := by
  ext e
  by_cases h1 : e ∈ X <;> by_cases h2 : e ∈ Y <;> by_cases h3 : e ∈ U <;>
    simp [Finset.mem_symmDiff, h1, h2, h3]

theorem symmDiff_cancel_right' {α : Type*} [DecidableEq α] (X Y U : Finset α) :
    (Y ∆ U) ∆ (X ∆ U) = X ∆ Y := by
  rw [symmDiff_cancel_right, symmDiff_comm]

theorem symmDiff_cancel_mid {α : Type*} [DecidableEq α] (X U W : Finset α) :
    (X ∆ U) ∆ (U ∆ W) = X ∆ W := by
  rw [symmDiff_assoc, symmDiff_symmDiff_cancel_left]

/-- If `S² ≤ R₀ Q₀`, `S² ≤ R₁ Q₁` and `R₀ R₁ ≤ T (R₀ + R₁)`, then
`S² ≤ T (Q₀ + Q₁)`. -/
theorem sq_le_of_two_bounds {S R₀ R₁ T Q₀ Q₁ : ℝ} (hR₀ : 0 ≤ R₀) (hR₁ : 0 ≤ R₁) (hT : 0 ≤ T)
    (hQ₀ : 0 ≤ Q₀) (hQ₁ : 0 ≤ Q₁) (h₀ : S ^ 2 ≤ R₀ * Q₀) (h₁ : S ^ 2 ≤ R₁ * Q₁)
    (hRT : R₀ * R₁ ≤ T * (R₀ + R₁)) : S ^ 2 ≤ T * (Q₀ + Q₁) := by
  rcases eq_or_lt_of_le (add_nonneg hR₀ hR₁) with h | h
  · have h0 : R₀ = 0 := by linarith
    rw [h0, zero_mul] at h₀
    have h2 : 0 ≤ T * (Q₀ + Q₁) := mul_nonneg hT (add_nonneg hQ₀ hQ₁)
    linarith
  · have e0 : S ^ 2 * R₁ ≤ R₀ * Q₀ * R₁ := mul_le_mul_of_nonneg_right h₀ hR₁
    have e1 : S ^ 2 * R₀ ≤ R₁ * Q₁ * R₀ := mul_le_mul_of_nonneg_right h₁ hR₀
    have e2 : R₀ * R₁ * (Q₀ + Q₁) ≤ T * (R₀ + R₁) * (Q₀ + Q₁) :=
      mul_le_mul_of_nonneg_right hRT (add_nonneg hQ₀ hQ₁)
    have key : S ^ 2 * (R₀ + R₁) ≤ T * (Q₀ + Q₁) * (R₀ + R₁) :=
      calc S ^ 2 * (R₀ + R₁) = S ^ 2 * R₁ + S ^ 2 * R₀ := by ring
        _ ≤ R₀ * Q₀ * R₁ + R₁ * Q₁ * R₀ := add_le_add e0 e1
        _ = R₀ * R₁ * (Q₀ + Q₁) := by ring
        _ ≤ T * (R₀ + R₁) * (Q₀ + Q₁) := e2
        _ = T * (Q₀ + Q₁) * (R₀ + R₁) := by ring
    exact le_of_mul_le_mul_right key h

variable {V : Type*} [DecidableEq V]

/-- The sources of the four colours, in the order `(0, 0), (0, 1), (1, 0),
(1, 1)`. -/
def src4 (X₁ X₂ X₃ X₄ : Finset V) : F2 → Finset V := fun q =>
  if q = (0, 0) then X₁ else if q = (0, 1) then X₂ else if q = (1, 0) then X₃ else X₄

section Fixed

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- The number of colourings does not see a relabelling of the colours. -/
theorem card_colourings_comp {κ κ' : Type*} [DecidableEq κ] [Fintype κ] [DecidableEq κ']
    [Fintype κ'] (ends : ι → Sym2 V) (e : κ ≃ κ') (A : κ' → Finset V) :
    #(colourings ends fun q => A (e q)) = #(colourings ends A) := by
  have h := sum_colourings_comp ends e A (fun _ => (1 : ℝ))
  have h' : (#(colourings ends fun q => A (e q)) : ℝ) = #(colourings ends A) := by
    simpa using h
  exact_mod_cast h'

/-- `C_{uv}`: the colourings with sources `x₁u, x₂u, x₃v, x₄v` in which `u`
and `v` are joined in the edges of the colours two and three. -/
def connCount (ends : ι → Sym2 V) (x₁ x₂ x₃ x₄ u v : V) : ℝ :=
  ∑ c ∈ colourings ends (src4 ({x₁} ∆ {u}) ({x₂} ∆ {u}) ({x₃} ∆ {v}) ({x₄} ∆ {v})),
    connInd (occ ends c {(0, 1), (1, 0)}) u v

theorem connCount_nonneg (ends : ι → Sym2 V) (x₁ x₂ x₃ x₄ u v : V) :
    0 ≤ connCount ends x₁ x₂ x₃ x₄ u v :=
  Finset.sum_nonneg fun _ _ => connInd_nonneg _ _ _

/-- **Switching the colours two and three** along a chain from `u` to `v`
moves the roots: the sources `x₁u, x₂u, x₃v, x₄v` become
`x₁u, x₂v, x₃u, x₄v`. -/
theorem connCount_switch (ends : ι → Sym2 V) (hnd : ∀ i, ¬ (ends i).IsDiag)
    (x₁ x₂ x₃ x₄ u v : V) :
    connCount ends x₁ x₂ x₃ x₄ u v =
      ∑ c ∈ colourings ends (src4 ({x₁} ∆ {u}) ({x₂} ∆ {v}) ({x₃} ∆ {u}) ({x₄} ∆ {v})),
        connInd (occ ends c {(0, 1), (1, 0)}) u v := by
  have h := sum_colourings_switch hnd (p := ((0, 1) : F2)) (p' := (1, 0)) (by decide) u v
    (A := src4 ({x₁} ∆ {u}) ({x₂} ∆ {u}) ({x₃} ∆ {v}) ({x₄} ∆ {v}))
    (A' := src4 ({x₁} ∆ {u}) ({x₂} ∆ {v}) ({x₃} ∆ {u}) ({x₄} ∆ {v}))
    (symmDiff_cancel_mid _ _ _).symm (symmDiff_cancel_right _ _ _).symm
    (by
      intro q h1 h2
      rcases F2_cases q with rfl | rfl | rfl | rfl <;>
        first | rfl | exact absurd rfl h1 | exact absurd rfl h2)
    (fun _ => (1 : ℝ)) (fun _ _ => rfl)
  unfold connCount
  simpa only [mul_one] using h

/-- **Grouping at the roots, pairing `12|34`.** The colourings with sources
`x₁u, x₂u, x₃v, x₄v` are the colourings with sources `x₁x₂` in the colour
two, `x₃x₄` in the colour four and none in the other two, in which `u` is
joined to `x₁` in the colours one and two and `v` is joined to `x₃` in the
colours three and four. -/
theorem sum_one_colourings_root₀ (ends : ι → Sym2 V) (hnd : ∀ i, ¬ (ends i).IsDiag)
    (x₁ x₂ x₃ x₄ u v : V) :
    ∑ _c ∈ colourings ends (src4 ({x₁} ∆ {u}) ({x₂} ∆ {u}) ({x₃} ∆ {v}) ({x₄} ∆ {v})),
        (1 : ℝ) =
      ∑ c ∈ colourings ends (src4 ∅ ({x₁} ∆ {x₂}) ∅ ({x₃} ∆ {x₄})),
        connInd (occ ends c {(0, 0), (0, 1)}) x₁ u *
          connInd (occ ends c {(1, 0), (1, 1)}) x₃ v := by
  have e1 := sum_colourings_pair hnd (p := ((0, 0) : F2)) (p' := (0, 1)) (by decide) x₁ u
    (A := src4 ({x₁} ∆ {u}) ({x₂} ∆ {u}) ({x₃} ∆ {v}) ({x₄} ∆ {v}))
    (A₀ := src4 ∅ ({x₁} ∆ {x₂}) ({x₃} ∆ {v}) ({x₄} ∆ {v}))
    rfl rfl (symmDiff_cancel_right' _ _ _).symm
    (by
      intro q h1 h2
      rcases F2_cases q with rfl | rfl | rfl | rfl <;>
        first | rfl | exact absurd rfl h1 | exact absurd rfl h2)
    (fun _ => (1 : ℝ)) (fun _ _ => rfl)
  have e2 := sum_colourings_pair hnd (p := ((1, 0) : F2)) (p' := (1, 1)) (by decide) x₃ v
    (A := src4 ∅ ({x₁} ∆ {x₂}) ({x₃} ∆ {v}) ({x₄} ∆ {v}))
    (A₀ := src4 ∅ ({x₁} ∆ {x₂}) ∅ ({x₃} ∆ {x₄}))
    rfl rfl (symmDiff_cancel_right' _ _ _).symm
    (by
      intro q h1 h2
      rcases F2_cases q with rfl | rfl | rfl | rfl <;>
        first | rfl | exact absurd rfl h1 | exact absurd rfl h2)
    (fun c => connInd (occ ends c {(0, 0), (0, 1)}) x₁ u)
    (by
      intro c I₀
      dsimp only
      rw [occ_recolour ends (p := ((1, 0) : F2)) (p' := (1, 1)) (P := {(0, 0), (0, 1)})
        (by decide) I₀ c])
  rw [e1]
  simp only [mul_one]
  rw [e2]
  exact Finset.sum_congr rfl fun c _ => mul_comm _ _

/-- **Grouping at the roots, pairing `13|24`.** The colourings with sources
`x₁u, x₂v, x₃u, x₄v` are the colourings with sources `x₁x₃` in the colour
three, `x₂x₄` in the colour four and none in the other two, in which `u` is
joined to `x₁` in the colours one and three and `v` is joined to `x₂` in the
colours two and four. -/
theorem sum_one_colourings_root₁ (ends : ι → Sym2 V) (hnd : ∀ i, ¬ (ends i).IsDiag)
    (x₁ x₂ x₃ x₄ u v : V) :
    ∑ _c ∈ colourings ends (src4 ({x₁} ∆ {u}) ({x₂} ∆ {v}) ({x₃} ∆ {u}) ({x₄} ∆ {v})),
        (1 : ℝ) =
      ∑ c ∈ colourings ends (src4 ∅ ∅ ({x₁} ∆ {x₃}) ({x₂} ∆ {x₄})),
        connInd (occ ends c {(0, 0), (1, 0)}) x₁ u *
          connInd (occ ends c {(0, 1), (1, 1)}) x₂ v := by
  have e1 := sum_colourings_pair hnd (p := ((0, 0) : F2)) (p' := (1, 0)) (by decide) x₁ u
    (A := src4 ({x₁} ∆ {u}) ({x₂} ∆ {v}) ({x₃} ∆ {u}) ({x₄} ∆ {v}))
    (A₀ := src4 ∅ ({x₂} ∆ {v}) ({x₁} ∆ {x₃}) ({x₄} ∆ {v}))
    rfl rfl (symmDiff_cancel_right' _ _ _).symm
    (by
      intro q h1 h2
      rcases F2_cases q with rfl | rfl | rfl | rfl <;>
        first | rfl | exact absurd rfl h1 | exact absurd rfl h2)
    (fun _ => (1 : ℝ)) (fun _ _ => rfl)
  have e2 := sum_colourings_pair hnd (p := ((0, 1) : F2)) (p' := (1, 1)) (by decide) x₂ v
    (A := src4 ∅ ({x₂} ∆ {v}) ({x₁} ∆ {x₃}) ({x₄} ∆ {v}))
    (A₀ := src4 ∅ ∅ ({x₁} ∆ {x₃}) ({x₂} ∆ {x₄}))
    rfl rfl (symmDiff_cancel_right' _ _ _).symm
    (by
      intro q h1 h2
      rcases F2_cases q with rfl | rfl | rfl | rfl <;>
        first | rfl | exact absurd rfl h1 | exact absurd rfl h2)
    (fun c => connInd (occ ends c {(0, 0), (1, 0)}) x₁ u)
    (by
      intro c I₀
      dsimp only
      rw [occ_recolour ends (p := ((0, 1) : F2)) (p' := (1, 1)) (P := {(0, 0), (1, 0)})
        (by decide) I₀ c])
  rw [e1]
  simp only [mul_one]
  rw [e2]
  exact Finset.sum_congr rfl fun c _ => mul_comm _ _

theorem connCount_le₀ (ends : ι → Sym2 V) (hnd : ∀ i, ¬ (ends i).IsDiag)
    (x₁ x₂ x₃ x₄ u v : V) :
    connCount ends x₁ x₂ x₃ x₄ u v ≤
      ∑ c ∈ colourings ends (src4 ∅ ({x₁} ∆ {x₂}) ∅ ({x₃} ∆ {x₄})),
        connInd (occ ends c {(0, 0), (0, 1)}) x₁ u *
          connInd (occ ends c {(1, 0), (1, 1)}) x₃ v := by
  rw [← sum_one_colourings_root₀ ends hnd x₁ x₂ x₃ x₄ u v]
  exact Finset.sum_le_sum fun _ _ => connInd_le_one _ _ _

theorem connCount_le₁ (ends : ι → Sym2 V) (hnd : ∀ i, ¬ (ends i).IsDiag)
    (x₁ x₂ x₃ x₄ u v : V) :
    connCount ends x₁ x₂ x₃ x₄ u v ≤
      ∑ c ∈ colourings ends (src4 ∅ ∅ ({x₁} ∆ {x₃}) ({x₂} ∆ {x₄})),
        connInd (occ ends c {(0, 0), (1, 0)}) x₁ u *
          connInd (occ ends c {(0, 1), (1, 1)}) x₂ v := by
  rw [connCount_switch ends hnd, ← sum_one_colourings_root₁ ends hnd x₁ x₂ x₃ x₄ u v]
  exact Finset.sum_le_sum fun _ _ => connInd_le_one _ _ _

/-- The colourings of the first grouping are counted by `pairCount` for the
pairing `12|34`. -/
theorem card_colourings_group₀ (ends : ι → Sym2 V) (x₁ x₂ x₃ x₄ : V) :
    (#(colourings ends (src4 ∅ ({x₁} ∆ {x₂}) ∅ ({x₃} ∆ {x₄}))) : ℝ) =
      pairCount ends x₁ x₂ x₃ x₄ := by
  have hA : src4 ∅ ({x₁} ∆ {x₂}) ∅ ({x₃} ∆ {x₄}) = fun q =>
      pairSrc ((0, 0) : F2) (0, 1) ({x₁} ∆ {x₂}) ({x₃} ∆ {x₄}) (fun _ => ∅)
        (((Equiv.prodComm (ZMod 2) (ZMod 2)).trans (Equiv.addRight ((1, 0) : F2))) q) := by
    funext q
    rcases F2_cases q with rfl | rfl | rfl | rfl <;> rfl
  unfold pairCount
  rw [hA, card_colourings_comp]

/-- The colourings of the second grouping are counted by `pairCount` for the
pairing `13|24`. -/
theorem card_colourings_group₁ (ends : ι → Sym2 V) (x₁ x₂ x₃ x₄ : V) :
    (#(colourings ends (src4 ∅ ∅ ({x₁} ∆ {x₃}) ({x₂} ∆ {x₄}))) : ℝ) =
      pairCount ends x₁ x₃ x₂ x₄ := by
  have hA : src4 ∅ ∅ ({x₁} ∆ {x₃}) ({x₂} ∆ {x₄}) = fun q =>
      pairSrc ((0, 0) : F2) (0, 1) ({x₁} ∆ {x₃}) ({x₂} ∆ {x₄}) (fun _ => ∅)
        ((Equiv.addRight ((1, 0) : F2)) q) := by
    funext q
    rcases F2_cases q with rfl | rfl | rfl | rfl <;> rfl
  unfold pairCount
  rw [hA, card_colourings_comp]

/-- The observable of the first grouping: the weight of the pairs of
observation sites visited by the two groups. -/
def obs₀ (ends : ι → Sym2 V) (x₁ x₃ : V) (U : Finset V) (b : V → V → ℝ) (c : ι → F2) : ℝ :=
  ∑ u ∈ U, ∑ v ∈ U, b u v *
    (connInd (occ ends c {(0, 0), (0, 1)}) x₁ u * connInd (occ ends c {(1, 0), (1, 1)}) x₃ v)

/-- The observable of the second grouping. -/
def obs₁ (ends : ι → Sym2 V) (x₁ x₂ : V) (U : Finset V) (b : V → V → ℝ) (c : ι → F2) : ℝ :=
  ∑ u ∈ U, ∑ v ∈ U, b u v *
    (connInd (occ ends c {(0, 0), (1, 0)}) x₁ u * connInd (occ ends c {(0, 1), (1, 1)}) x₂ v)

omit [DecidableEq V] [DecidableEq ι] [Fintype ι] in
/-- A weighted sum over pairs of observation sites of sums over a set of
colourings, with the sums exchanged. -/
theorem sum_obs_comm (s : Finset (ι → F2)) (U : Finset V) (b : V → V → ℝ)
    (f : (ι → F2) → V → V → ℝ) :
    ∑ c ∈ s, ∑ u ∈ U, ∑ v ∈ U, b u v * f c u v =
      ∑ u ∈ U, ∑ v ∈ U, b u v * ∑ c ∈ s, f c u v := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.mul_sum]

/-- **Two observation sites at a fixed total.** With `S_M` the weighted sum
of the counts `C_{uv}`, `T` the meeting count and `Q₀, Q₁` the second moments
of the observables of the two groupings: `S_M² ≤ T (Q₀ + Q₁)`. -/
theorem transport_fixed_total (ends : ι → Sym2 V) (hnd : ∀ i, ¬ (ends i).IsDiag)
    (x₁ x₂ x₃ x₄ : V) (U : Finset V) (b : V → V → ℝ) (hb : ∀ u v, 0 ≤ b u v) :
    (∑ u ∈ U, ∑ v ∈ U, b u v * connCount ends x₁ x₂ x₃ x₄ u v) ^ 2 ≤
      meetCount ends x₁ x₂ x₃ x₄ *
        (∑ c ∈ colourings ends (src4 ∅ ({x₁} ∆ {x₂}) ∅ ({x₃} ∆ {x₄})),
            obs₀ ends x₁ x₃ U b c ^ 2 +
          ∑ c ∈ colourings ends (src4 ∅ ∅ ({x₁} ∆ {x₃}) ({x₂} ∆ {x₄})),
            obs₁ ends x₁ x₂ U b c ^ 2) := by
  have hS : 0 ≤ ∑ u ∈ U, ∑ v ∈ U, b u v * connCount ends x₁ x₂ x₃ x₄ u v :=
    Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ =>
      mul_nonneg (hb u v) (connCount_nonneg ends x₁ x₂ x₃ x₄ u v)
  have hS₀ : ∑ u ∈ U, ∑ v ∈ U, b u v * connCount ends x₁ x₂ x₃ x₄ u v ≤
      ∑ c ∈ colourings ends (src4 ∅ ({x₁} ∆ {x₂}) ∅ ({x₃} ∆ {x₄})), obs₀ ends x₁ x₃ U b c := by
    unfold obs₀
    rw [sum_obs_comm _ U b fun c u v =>
      connInd (occ ends c {(0, 0), (0, 1)}) x₁ u * connInd (occ ends c {(1, 0), (1, 1)}) x₃ v]
    exact Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ =>
      mul_le_mul_of_nonneg_left (connCount_le₀ ends hnd x₁ x₂ x₃ x₄ u v) (hb u v)
  have hS₁ : ∑ u ∈ U, ∑ v ∈ U, b u v * connCount ends x₁ x₂ x₃ x₄ u v ≤
      ∑ c ∈ colourings ends (src4 ∅ ∅ ({x₁} ∆ {x₃}) ({x₂} ∆ {x₄})), obs₁ ends x₁ x₂ U b c := by
    unfold obs₁
    rw [sum_obs_comm _ U b fun c u v =>
      connInd (occ ends c {(0, 0), (1, 0)}) x₁ u * connInd (occ ends c {(0, 1), (1, 1)}) x₂ v]
    exact Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ =>
      mul_le_mul_of_nonneg_left (connCount_le₁ ends hnd x₁ x₂ x₃ x₄ u v) (hb u v)
  have h₀ : (∑ u ∈ U, ∑ v ∈ U, b u v * connCount ends x₁ x₂ x₃ x₄ u v) ^ 2 ≤
      pairCount ends x₁ x₂ x₃ x₄ *
        ∑ c ∈ colourings ends (src4 ∅ ({x₁} ∆ {x₂}) ∅ ({x₃} ∆ {x₄})),
          obs₀ ends x₁ x₃ U b c ^ 2 := by
    rw [← card_colourings_group₀]
    exact (pow_le_pow_left₀ hS hS₀ 2).trans sq_sum_le_card_mul_sum_sq
  have h₁ : (∑ u ∈ U, ∑ v ∈ U, b u v * connCount ends x₁ x₂ x₃ x₄ u v) ^ 2 ≤
      pairCount ends x₁ x₃ x₂ x₄ *
        ∑ c ∈ colourings ends (src4 ∅ ∅ ({x₁} ∆ {x₃}) ({x₂} ∆ {x₄})),
          obs₁ ends x₁ x₂ U b c ^ 2 := by
    rw [← card_colourings_group₁]
    exact (pow_le_pow_left₀ hS hS₁ 2).trans sq_sum_le_card_mul_sum_sq
  have hR₀ : 0 ≤ pairCount ends x₁ x₂ x₃ x₄ :=
    (meetCount_nonneg ends x₁ x₂ x₃ x₄).trans (meetCount_le_pairCount ends x₁ x₂ x₃ x₄)
  have hR₁ : 0 ≤ pairCount ends x₁ x₃ x₂ x₄ :=
    (meetCount_nonneg ends x₁ x₃ x₂ x₄).trans (meetCount_le_pairCount ends x₁ x₃ x₂ x₄)
  exact sq_le_of_two_bounds hR₀ hR₁ (meetCount_nonneg ends x₁ x₂ x₃ x₄)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    h₀ h₁ (pairCount_mul_le ends hnd x₁ x₂ x₃ x₄)

end Fixed

end HigherVoa.Ising
end
