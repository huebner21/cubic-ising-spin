import StrictIsing.MirrorDef
import IsingModel.PartitionFunctionIso
import IsingModel.Inequalities.NonnegCorrelations
import IsingModel.AmbientLattice.CorrelationInfinite.ExhaustionIndependence

/-!
## Near-side two-point inequality for separating reflections

Use an independent auxiliary spin at each representative of a disagreement
orbit. Exchanging it with the original spin is a permutation of the enlarged
configuration space. At fixed agreement pattern the Boltzmann weight of
the new spins has nonnegative correlations, by a product expansion. Edges
between open halves can only join partners and give a constant factor.
-/
noncomputable section
namespace StrictIsing.Cubic
open IsingModel IsingModel.Ambient Filter
open scoped symmDiff Classical Topology

private structure Separator {ι : Type} (G : SimpleGraph ι) (θ : ι → ι) (H : ι → Prop) : Prop where
  inv : Function.Involutive θ
  adj : ∀ x y, G.Adj (θ x) (θ y) ↔ G.Adj x y
  cover : ∀ x, H x ∨ H (θ x)
  unique : ∀ x, H x → H (θ x) → θ x = x
  cross : ∀ x y, G.Adj x y → H x → θ x ≠ x → ¬ H y → θ x = y

namespace Separator
variable {ι : Type} {G : SimpleGraph ι} {θ : ι → ι} {H : ι → Prop}

private def orient (θ : ι → ι) (H : ι → Prop) (σ τ : Config ι) : Config ι := fun i =>
  if σ i = σ (θ i) then σ i else if H i then τ i else (τ (θ i)).flip

private def reserve (θ : ι → ι) (H : ι → Prop) (σ τ : Config ι) : Config ι := fun i =>
  if σ i = σ (θ i) then τ i else if H i then σ i else τ i

private theorem flip_other {s t : Spin} (h : s ≠ t) : t.flip = s := by
  cases s <;> cases t <;> simp_all [Spin.flip]

variable (m : Separator G θ H)

include m in
private theorem chooses {σ : Config ι} {i : ι} (hi : σ i ≠ σ (θ i)) (hx : H i) :
    ¬ H (θ i) := fun h => hi (congrArg σ (m.unique i hx h).symm)

include m in
private theorem apart {σ : Config ι} (τ : Config ι) {i : ι} (hi : σ i ≠ σ (θ i)) :
    orient θ H σ τ i ≠ orient θ H σ τ (θ i) := by
  by_cases hx : H i
  · simp [orient, hi, Ne.symm hi, hx, m.inv i, m.chooses hi hx, Ne.symm (Spin.flip_ne _)]
  · simp [orient, hi, Ne.symm hi, hx, m.inv i, (m.cover i).resolve_left hx, Spin.flip_ne]

include m in
private theorem undo (σ τ : Config ι) :
    orient θ H (orient θ H σ τ) (reserve θ H σ τ) = σ ∧
    reserve θ H (orient θ H σ τ) (reserve θ H σ τ) = τ := by
  have undo_at (i : ι) :
      orient θ H (orient θ H σ τ) (reserve θ H σ τ) i = σ i ∧
      reserve θ H (orient θ H σ τ) (reserve θ H σ τ) i = τ i := by
    by_cases hi : σ i = σ (θ i)
    · simp [orient, reserve, m.inv i, hi]
    · by_cases hx : H i
      · simp [orient, reserve, hi, Ne.symm hi, hx, m.inv i, m.chooses hi hx,
          Ne.symm (Spin.flip_ne _)]
      · simp [orient, reserve, hi, Ne.symm hi, hx, m.inv i, (m.cover i).resolve_left hx,
          flip_other hi, Spin.flip_ne]
  exact ⟨funext (fun i => (undo_at i).1), funext (fun i => (undo_at i).2)⟩

private def exchange (m : Separator G θ H) : Equiv.Perm (Config ι × Config ι) :=
  let f := fun t : Config ι × Config ι => (orient θ H t.1 t.2, reserve θ H t.1 t.2)
  have he : Function.Involutive f := fun t =>
    Prod.ext (m.undo t.1 t.2).1 (m.undo t.1 t.2).2
  ⟨f, f, he, he⟩

private abbrev sign (σ : Config ι) (i : ι) : ℝ := Spin.sign ℝ (σ i)
private abbrev par (k : ℝ) : IsingParams ℝ := ⟨1,0,k⟩

include m in
private theorem agree {σ : Config ι} (τ : Config ι) {i : ι} (hi : σ i = σ (θ i)) :
    sign (orient θ H σ τ) i = sign σ i ∧ sign (orient θ H σ τ) (θ i) = sign σ i := by
  simp [sign, orient, m.inv i, hi]

include m in
private theorem disagree {σ : Config ι} (τ : Config ι) {i : ι} (hi : σ i ≠ σ (θ i)) :
    sign (orient θ H σ τ) (θ i) = -sign (orient θ H σ τ) i := by
  have h := flip_other (m.apart τ hi).symm
  exact (congrArg (Spin.sign ℝ) h.symm).trans (Spin.sign_flip _)


variable [Fintype ι] [DecidableEq ι] [Fintype G.edgeSet]

omit [DecidableEq ι] in
include m in
private theorem invariant (k : ℝ) (σ : Config ι) :
    hamiltonian G (par k) σ = hamiltonian G (par k) (σ ∘ θ) := by
  let e : ι ≃ ι := ⟨θ, θ, m.inv, m.inv⟩
  have same : G.map e.toEmbedding = G := by
    ext x y
    rw [SimpleGraph.map_adj]
    constructor
    · rintro ⟨i,j,hij,rfl,rfl⟩
      exact (m.adj i j).mpr hij
    · intro hxy
      exact ⟨θ x, θ y, (m.adj x y).mpr hxy, m.inv x, m.inv y⟩
  have hi := hamiltonian_map_equiv e G (par k) σ
  refine Eq.trans ?_ hi
  have replace (G G' : SimpleGraph ι) [i : Fintype G.edgeSet] [j : Fintype G'.edgeSet]
      (e' : G = G') : hamiltonian G (par k) σ = hamiltonian G' (par k) σ := by
    subst G'
    have eq := Subsingleton.elim i j
    cases eq
    rfl
  exact replace _ _ same.symm

private def layer (k : ℝ) (θ : ι → ι) (σ : Config ι) (e : Sym2 ι) : ℝ :=
  Real.exp (k / 2 * (edgeSpin σ e + edgeSpin (σ ∘ θ) e))

omit [DecidableEq ι] in
include m in
private theorem prod_layers (k : ℝ) (σ : Config ι) :
    boltzmannWeight G (par k) σ = ∏ e ∈ G.edgeFinset, layer k θ σ e := by
  have h := m.invariant k σ
  unfold layer boltzmannWeight
  rw [← Real.exp_sum, ← Finset.mul_sum, Finset.sum_add_distrib]
  apply congrArg
  simp only [hamiltonian, interactionEnergy, externalFieldEnergy, neg_zero, zero_mul,
    add_zero, neg_mul, one_mul, neg_inj] at h ⊢
  rw [h]
  ring

private def AffineSign (f : Config ι → ℝ) : Prop :=
  ∃ c d : ℝ, ∃ C : Finset ι, 0 ≤ c ∧ 0 ≤ d ∧ ∀ τ, f τ = c + d * spinProduct C τ

omit [Fintype ι] [DecidableEq ι] in
private theorem fixed_factor {f : Config ι → ℝ} (t : ℝ) (h : ∀ τ, f τ = Real.exp t) :
    AffineSign f := by
  exact ⟨Real.exp t, 0, ∅, (Real.exp_pos _).le, le_rfl, fun τ => by simp [h τ]⟩

private theorem variable_factor {f : Config ι → ℝ} {k : ℝ} (hk : 0 < k) (x y : ι)
    (h : ∀ τ, f τ = Real.exp (k * (sign τ x * sign τ y))) : AffineSign f := by
  refine ⟨Real.cosh k, Real.sinh k, {x} ∆ {y}, (Real.cosh_pos k).le,
    Real.sinh_nonneg_iff.mpr hk.le, fun τ => ?_⟩
  rw [h, ← spinProduct_mul, spinProduct_singleton, spinProduct_singleton]
  exact exp_edgeSpin_decomp k τ s(x,y)

omit [Fintype ι] [DecidableEq ι] in
private theorem on_side {σ : Config ι} (τ : Config ι) {x : ι} (hx : σ x ≠ σ (θ x))
    (h : H x) : sign (orient θ H σ τ) x = sign τ x := by
  simp [sign, orient, hx, h]

omit [Fintype ι] [DecidableEq ι] in
private theorem off_side {σ : Config ι} (τ : Config ι) {x : ι} (hx : σ x ≠ σ (θ x))
    (h : ¬ H x) : sign (orient θ H σ τ) x = -sign τ (θ x) := by
  simp [sign, orient, hx, h]

omit [Fintype G.edgeSet] in
include m in
private theorem edge_factor {k : ℝ} (hk : 0 < k) (σ : Config ι)
    (x y : ι) (hxy : G.Adj x y) :
    AffineSign (fun τ => layer k θ (orient θ H σ τ) s(x,y)) := by
  let f (τ : Config ι) (x : ι) := sign (orient θ H σ τ) x
  change AffineSign (fun τ => Real.exp (k / 2 *
    (f τ x * f τ y + f τ (θ x) * f τ (θ y))))
  by_cases hx : σ x = σ (θ x)
  · by_cases hy : σ y = σ (θ y)
    · apply fixed_factor (k * (sign σ x * sign σ y))
      intro τ
      unfold f
      rw [(m.agree τ hx).1, (m.agree τ hx).2, (m.agree τ hy).1, (m.agree τ hy).2]
      congr 1
      ring
    · apply fixed_factor 0
      intro τ
      unfold f
      rw [(m.agree τ hx).1, (m.agree τ hx).2, m.disagree τ hy]
      congr 1
      ring
  by_cases hy : σ y = σ (θ y)
  · apply fixed_factor 0
    intro τ
    unfold f
    rw [m.disagree τ hx, (m.agree τ hy).1, (m.agree τ hy).2]
    congr 1
    ring
  have reduc (τ : Config ι) : k / 2 * (f τ x * f τ y + f τ (θ x) * f τ (θ y)) =
      k * (f τ x * f τ y) := by
    unfold f
    rw [m.disagree τ hx, m.disagree τ hy]
    ring
  simp_rw [reduc]
  by_cases h : H x
  · by_cases h' : H y
    · apply variable_factor hk x y
      intro τ
      unfold f
      rw [on_side τ hx h, on_side τ hy h']
    · have e := m.cross x y hxy h (fun e => hx (congrArg σ e.symm)) h'
      apply fixed_factor (-k)
      intro τ
      unfold f
      rw [on_side τ hx h, off_side τ hy h', ← e, m.inv x]
      simp only [sign, mul_neg, ← sq, Spin.sign_sq, mul_one]
  · by_cases h' : H y
    · have e := m.cross y x hxy.symm h' (fun e => hy (congrArg σ e.symm)) h
      apply fixed_factor (-k)
      intro τ
      unfold f
      rw [off_side τ hx h, on_side τ hy h', ← e, m.inv y]
      simp only [sign, neg_mul, mul_neg, ← sq, Spin.sign_sq, mul_one]
    · apply variable_factor hk (θ x) (θ y)
      intro τ
      unfold f
      rw [off_side τ hx h, off_side τ hy h', neg_mul_neg]

include m in
private theorem hnc {k : ℝ} (hk : 0 < k) (σ : Config ι) :
    HasNonnegCorrelations (fun τ => boltzmannWeight G (par k) (orient θ H σ τ)) := by
  simp_rw [m.prod_layers]
  apply hasNonnegCorrelations_finset_prod G.edgeFinset
    (fun e τ => layer k θ (orient θ H σ τ) e)
  intro e
  induction e using Sym2.ind with
  | _ x y =>
    intro he
    exact m.edge_factor hk σ x y ((SimpleGraph.mem_edgeSet G).mp (SimpleGraph.mem_edgeFinset.mp he))

private def diff (θ : ι → ι) (σ : Config ι) (x : ι) := sign σ x - sign σ (θ x)

private def term (G : SimpleGraph ι) [Fintype G.edgeSet] (θ : ι → ι) (k : ℝ)
    (x y : ι) (σ : Config ι) :=
  diff θ σ x * diff θ σ y * boltzmannWeight G (par k) σ

include m in
private theorem average {k : ℝ} (hk : 0 < k) {x y : ι} (hx : H x) (hy : H y)
    (σ : Config ι) : 0 ≤ ∑ τ, term G θ k x y (orient θ H σ τ) := by
  by_cases dx : σ x = σ (θ x)
  · apply Finset.sum_nonneg
    intro τ _
    simp only [term, diff, (m.agree τ dx).1, (m.agree τ dx).2, sub_self, zero_mul,
      le_refl]
  by_cases dy : σ y = σ (θ y)
  · apply Finset.sum_nonneg
    intro τ _
    simp only [term, diff, (m.agree τ dy).1, (m.agree τ dy).2, sub_self, mul_zero,
      zero_mul, le_refl]
  have z := mul_nonneg (show (0:ℝ) ≤ 4 by norm_num) (m.hnc hk σ ({x} ∆ {y}))
  rw [Finset.mul_sum] at z
  refine z.trans_eq (Finset.sum_congr rfl fun τ _ => ?_)
  rw [← spinProduct_mul, spinProduct_singleton, spinProduct_singleton]
  unfold term diff
  rw [m.disagree τ dx, m.disagree τ dy, on_side τ dx hx, on_side τ dy hy]
  unfold sign Spin.sign
  ring

include m in
private theorem diff_nonneg {k : ℝ} (hk : 0 < k) {x y : ι} (hx : H x) (hy : H y) :
    0 ≤ ∑ σ, term G θ k x y σ := by
  let F (t : Config ι × Config ι) := term G θ k x y t.1
  have hn : 0 ≤ ∑ t, F (m.exchange t) := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_nonneg fun σ _ => m.average hk hx hy σ
  rw [Equiv.sum_comp, Fintype.sum_prod_type] at hn
  simp only [F, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum] at hn
  exact nonneg_of_mul_nonneg_right hn (by positivity)

include m in
private theorem finite_le {k : ℝ} (hk : 0 < k) {x y : ι} (hx : H x) (hy : H y) :
    correlation G (par k) ({x} ∆ {θ y}) ≤ correlation G (par k) ({x} ∆ {y}) := by
  let F (σ : Config ι) := sign σ x * diff θ σ y * boltzmannWeight G (par k) σ
  let refl : Config ι → Config ι := fun σ => σ ∘ θ
  have ri : Function.Involutive refl := by
    intro σ; funext i; exact congrArg σ (m.inv _)
  have he : (∑ σ, F (refl σ)) = ∑ σ, F σ := Equiv.sum_comp (ri.toPerm refl) F
  have split (σ : Config ι) : term G θ k x y σ = F σ + F (refl σ) := by
    have same : boltzmannWeight G (par k) (refl σ) = boltzmannWeight G (par k) σ := by
      unfold boltzmannWeight
      rw [m.invariant k σ]
    unfold term F
    rw [same]
    simp only [diff, sign, refl, Function.comp_apply, m.inv y]
    ring
  have hn := m.diff_nonneg hk hx hy
  simp_rw [split, Finset.sum_add_distrib, he] at hn
  have hz : 0 ≤ ∑ σ, F σ := by linarith
  unfold correlation gibbsExpectation
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (partitionFunction_pos _ _).le)
  apply sub_nonneg.mp
  rw [← Finset.sum_sub_distrib]
  refine hz.trans_eq (Finset.sum_congr rfl fun σ _ => ?_)
  rw [← spinProduct_mul, ← spinProduct_mul, spinProduct_singleton, spinProduct_singleton,
    spinProduct_singleton]
  unfold F diff sign Spin.sign
  ring

end Separator

namespace MirrorOrder
variable {θ : Site → Site} {H : Site → Prop}

/-- Take the union with the reflected box. No mirror need pass through the origin. -/
private def boxes (θ : Site → Site) : Exhaustion Site where
  volume n := (cubicExhaustion 3).volume n ∪ ((cubicExhaustion 3).volume n).image θ
  mono := by
    intro m n hmn
    exact Finset.union_subset_union ((cubicExhaustion 3).mono hmn)
      (Finset.image_mono θ ((cubicExhaustion 3).mono hmn))
  exhaust := by
    intro A
    obtain ⟨N,hN⟩ := (cubicExhaustion 3).exhaust A
    exact ⟨N,fun n hn => (hN n hn).trans Finset.subset_union_left⟩

private theorem stable (m : MirrorOrder θ H) (n : ℕ) :
    ∀ x ∈ (boxes θ).volume n, θ x ∈ (boxes θ).volume n := by
  intro x hx
  rcases Finset.mem_union.mp hx with hx | hx
  · exact Finset.mem_union.mpr (Or.inr (Finset.mem_image_of_mem _ hx))
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
  rw [m.inv y]
  exact Finset.mem_union.mpr (Or.inl hy)

private def stagePair (θ : Site → Site) (k : ℝ) (x y : Site) :=
  correlationAlongExhaustion (latticeGraph 3) (boxes θ) ⟨1,0,k⟩ ({x} ∆ {y})

private theorem stagePair_eq (k : ℝ) {x y : Site} {n : ℕ}
    (hx : x ∈ (boxes θ).volume n) (hy : y ∈ (boxes θ).volume n) :
    stagePair θ k x y n =
    correlation (inducedGraph (latticeGraph 3) ((boxes θ).volume n)) ⟨1,0,k⟩
      ({⟨x,hx⟩} ∆ {⟨y,hy⟩}) := by
  have ha := Finset.singleton_subset_iff.mpr hx
  have hb := Finset.singleton_subset_iff.mpr hy
  have h : ({x} : Finset Site) ∆ {y} ⊆ (boxes θ).volume n :=
    fun _ hu => (Finset.mem_symmDiff.mp hu).elim (fun t => ha t.1) (fun t => hb t.1)
  unfold stagePair
  rw [correlationAlongExhaustion_of_subset _ _ _ h, ← liftFinset_symmDiff ha hb,
    liftFinset_singleton hx, liftFinset_singleton hy]
  rfl

private theorem stagePair_limit (θ : Site → Site) {k : ℝ} (hk : 0 < k) (x y : Site) :
    Tendsto (stagePair θ k x y) atTop (𝓝 (pair k x y)) := by
  have hf : Ferromagnetic (⟨1,0,k⟩ : IsingParams ℝ) := ⟨zero_le_one, le_rfl, hk⟩
  unfold pair moment
  rw [correlationInfinite_indep_exhaustion (latticeGraph 3) _ (boxes θ) _ hf]
  exact tendsto_correlationAlongExhaustion_correlationInfinite _ _ _ hf _

/-- A spin on the same closed side has the larger correlation.
This includes the diagonal, fixed sites and mirror-partner edges. -/
theorem le (m : MirrorOrder θ H) {k : ℝ} (hk : 0 < k) {x y : Site}
    (hx : H x) (hy : H y) : pair k x (θ y) ≤ pair k x y := by
  apply le_of_tendsto_of_tendsto (stagePair_limit θ hk x (θ y)) (stagePair_limit θ hk x y)
  obtain ⟨N,hN⟩ := (boxes θ).exhaust {x,y}
  filter_upwards [eventually_ge_atTop N] with n hn
  let V := (boxes θ).volume n
  let t : V → V := fun i => ⟨θ i, m.stable n _ i.property⟩
  let side : V → Prop := fun i => H i
  have sep : Separator (inducedGraph (latticeGraph 3) V) t side := by
    refine ⟨fun i => Subtype.ext (m.inv _), fun i j => m.adj i j,
      fun i => m.cover i, fun i hi hi' => Subtype.ext (m.unique i hi hi'), ?_⟩
    intro i j hij hi hne hj
    exact Subtype.ext (m.cross i j hij hi (fun e => hne (Subtype.ext e)) hj)
  have ix : x ∈ V := hN n hn (by simp)
  have iy : y ∈ V := hN n hn (by simp)
  rw [stagePair_eq k ix (m.stable n _ iy), stagePair_eq k ix iy]
  exact sep.finite_le hk (x := ⟨x,ix⟩) (y := ⟨y,iy⟩) hx hy

end MirrorOrder
end StrictIsing.Cubic
