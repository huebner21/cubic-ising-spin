import StrictIsing.Probe
import IsingModel.PartitionFunctionIso
import IsingModel.AmbientLattice.CorrelationInfinite.ExhaustionIndependence

/-! Reflection through a separating set of fixed sites, in the free infinite state. -/
noncomputable section
namespace StrictIsing.Cubic.Probe
open IsingModel IsingModel.Ambient Filter
open scoped symmDiff Classical Topology

/-- A signed coordinate whose zero plane separates the two open halves. -/
structure Plane (p : Probe) (b c d : Site) (r : Site → ℤ) : Prop where
  inv : Function.Involutive p.mirror
  adj : ∀ x y, (latticeGraph 3).Adj (p.mirror x) (p.mirror y) ↔ (latticeGraph 3).Adj x y
  flip : ∀ x, r (p.mirror x) = - r x
  fixed : ∀ x, r x = 0 → p.mirror x = x
  sep : ∀ x y, (latticeGraph 3).Adj x y → 0 < r x → 0 ≤ r y
  support : ∀ x ∈ p.U, 0 ≤ r x
  marks : r b ≤ 0 ∧ r c ≤ 0 ∧ r d ≤ 0

variable {p : Probe} {b c d : Site} {r : Site → ℤ}
namespace Plane

variable (h : p.Plane b c d r) {V : Finset Site}
variable (hv : ∀ x ∈ V, p.mirror x ∈ V)

private abbrev Face (V : Finset Site) (r : Site → ℤ) := Config {x : V // r x = 0}
private abbrev Half (V : Finset Site) (r : Site → ℤ) := Config {x : V // 0 < r x}

private def join (h : p.Plane b c d r) (hv : ∀ x ∈ V, p.mirror x ∈ V)
    (s : Face V r) (u v : Half V r) : Config V := fun x =>
  if hx : r x = 0 then s ⟨x,hx⟩
  else if hp : 0 < r x then u ⟨x,hp⟩
  else v ⟨⟨p.mirror x, hv _ x.property⟩, by change 0 < r (p.mirror x); rw [h.flip]; omega⟩

private def mir (hv : ∀ x ∈ V, p.mirror x ∈ V) (x : V) : V := ⟨p.mirror x, hv _ x.property⟩

include h in
private theorem twice (x : V) : mir hv (mir hv x) = x := Subtype.ext (h.inv x)

private theorem swap (s : Face V r) (u v : Half V r) (x : V) :
    h.join hv s u v (mir hv x) = h.join hv s v u x := by
  have he : r (mir hv x) = -r x := h.flip _
  unfold join
  split_ifs with h₁ h₂ h₃ h₄ h₅ h₆ h₇
  all_goals try omega
  all_goals
    apply congrArg
    apply Subtype.ext
    apply Subtype.ext
    first | exact h.fixed _ (by omega) | exact h.inv x | rfl

private theorem left (s : Face V r) (u v : Half V r) (x : V) (hx : 0 ≤ r x) :
    h.join hv s u v x = h.join hv s u u x := by
  unfold join
  split_ifs <;> first | rfl | omega

private theorem right (s : Face V r) (u v : Half V r) (x : V) (hx : r x ≤ 0) :
    h.join hv s u v x = h.join hv s v v x := by
  unfold join
  split_ifs <;> first | rfl | omega

/-- A configuration is exactly one plane configuration and two separate side
configurations. Reflecting the second side identifies their index sets. -/
private def glue (h : p.Plane b c d r) (hv : ∀ x ∈ V, p.mirror x ∈ V) :
    (Face V r × Half V r × Half V r) ≃ Config V where
  toFun t := h.join hv t.1 t.2.1 t.2.2
  invFun σ := (fun x => σ x, fun x => σ x, fun x => σ (mir hv x))
  left_inv := by
    rintro ⟨s,u,v⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext x
      change h.join hv s u v x = s x
      simp only [join, dif_pos x.property]
    · funext x
      change h.join hv s u v x = u x
      simp only [join, dif_neg x.property.ne', dif_pos x.property]
    · funext x
      change h.join hv s u v (mir hv x) = v x
      rw [h.swap]
      simp only [join, dif_neg x.property.ne', dif_pos x.property]
  right_inv := by
    intro σ
    funext x
    change h.join hv (fun t => σ t) (fun t => σ t) (fun t => σ (mir hv t)) x = σ x
    unfold join
    split_ifs
    · rfl
    · rfl
    · exact congrArg σ (h.twice hv x)

private abbrev graph (V : Finset Site) := inducedGraph (latticeGraph 3) V
private abbrev par (K : ℝ) : IsingParams ℝ := ⟨1,0,K⟩

private theorem invariant (K : ℝ) (s : Face V r) (u v : Half V r) :
    hamiltonian (graph V) (par K) (h.join hv s u v) =
    hamiltonian (graph V) (par K) (h.join hv s v u) := by
  let e : V ≃ V := ⟨mir hv, mir hv, h.twice hv, h.twice hv⟩
  have same : (graph V).map e.toEmbedding = graph V := by
    ext x y
    rw [SimpleGraph.map_adj]
    constructor
    · rintro ⟨i,j,hij,rfl,rfl⟩
      exact (h.adj i j).mpr hij
    · intro hxy
      exact ⟨mir hv x, mir hv y, (h.adj x y).mpr hxy, h.twice hv x, h.twice hv y⟩
  have hi := hamiltonian_map_equiv e (graph V) (par K) (h.join hv s u v)
  have he : h.join hv s u v ∘ e = h.join hv s v u := funext (h.swap hv s u v)
  rw [he] at hi
  refine Eq.trans ?_ hi
  have replace (G G' : SimpleGraph V) [i : Fintype G.edgeSet] [j : Fintype G'.edgeSet]
      (e' : G = G') (σ : Config V) : hamiltonian G (par K) σ = hamiltonian G' (par K) σ := by
    subst G'
    have eq := Subsingleton.elim i j
    cases eq
    rfl
  exact replace _ _ same.symm _


/-- No edge joins the two open halves. Therefore the sum of energies of the two
mixed configurations equals the sum of energies of the two diagonal ones. -/
private theorem balance (K : ℝ) (s : Face V r) (u v : Half V r) :
    hamiltonian (graph V) (par K) (h.join hv s u v) +
      hamiltonian (graph V) (par K) (h.join hv s v u) =
    hamiltonian (graph V) (par K) (h.join hv s u u) +
      hamiltonian (graph V) (par K) (h.join hv s v v) := by
  simp only [hamiltonian, externalFieldEnergy, neg_zero, zero_mul, add_zero,
    interactionEnergy, ← mul_add, ← Finset.sum_add_distrib]
  apply congrArg
  apply Finset.sum_congr rfl
  intro e
  induction e using Sym2.ind with
  | _ x y =>
    intro he
    have hxy := (SimpleGraph.mem_edgeSet (graph V)).mp (SimpleGraph.mem_edgeFinset.mp he)
    have sides : (0 ≤ r x ∧ 0 ≤ r y) ∨ (r x ≤ 0 ∧ r y ≤ 0) := by
      have h₁ := h.sep x y hxy
      have h₂ := h.sep y x hxy.symm
      omega
    simp only [edgeSpin, Sym2.lift_mk]
    rcases sides with ⟨hx,hy⟩ | ⟨hx,hy⟩
    · rw [h.left hv s u v x hx, h.left hv s u v y hy, h.left hv s v u x hx,
        h.left hv s v u y hy]
    · rw [h.right hv s u v x hx, h.right hv s u v y hy, h.right hv s v u x hx,
        h.right hv s v u y hy, add_comm]

/-- Half of the diagonal energy allocates half of each in-plane bond to each side. -/
private def weight (h : p.Plane b c d r) (hv : ∀ x ∈ V, p.mirror x ∈ V)
    (K : ℝ) (s : Face V r) (u : Half V r) :=
  Real.exp (-K * hamiltonian (graph V) (par K) (h.join hv s u u) / 2)

private theorem factor (K : ℝ) (s : Face V r) (u v : Half V r) :
    boltzmannWeight (graph V) (par K) (h.join hv s u v) =
    h.weight hv K s u * h.weight hv K s v := by
  unfold weight boltzmannWeight
  rw [← Real.exp_add]
  apply congrArg
  change -K * _ = _
  have hb := h.balance hv K s u v
  rw [← h.invariant hv K s u v] at hb
  linarith only [congrArg (fun t : ℝ => -K * t) hb]

private def cut (V : Finset Site) (A : Finset Site) : Finset V :=
  Finset.univ.filter (fun x : V => x.val ∈ A)

private def obs (σ : Config V) (A : Finset Site) := spinProduct (cut V A) σ
private def signal (σ : Config V) (x : Site) := obs σ {x}

private theorem fusion (σ : Config V) (A B : Finset Site) :
    obs σ (A ∆ B) = obs σ A * obs σ B := by
  have hc : cut V (A ∆ B) = cut V A ∆ cut V B := by
    ext x; simp [cut, Finset.mem_symmDiff]
  unfold obs
  rw [hc, spinProduct_mul]

private theorem at_site (σ : Config V) (x : Site) (hx : x ∈ V) :
    signal σ x = ((σ ⟨x,hx⟩).toSign : ℝ) := by
  have hc : cut V {x} = {⟨x,hx⟩} := by
    ext y; simp [cut, Subtype.ext_iff]
  unfold signal obs
  rw [hc, spinProduct_singleton]

private def corr (V : Finset Site) (K : ℝ) (A : Finset Site) :=
  gibbsExpectation (graph V) (par K) (fun σ => obs σ A)

/-- A finite family of samples on the first half, paired with a reflected sample. -/
private def coeff (h : p.Plane b c d r) (hv : ∀ x ∈ V, p.mirror x ∈ V)
    (K : ℝ) (f : Config V → ℝ) (s : Face V r) :=
  ∑ u, f (h.join hv s u u) * h.weight hv K s u

/-- Pair the two half-box sums at each fixed configuration on the plane.
The only prefactor is the reciprocal of the full partition function. -/
private theorem gram (K : ℝ) (f g : Config V → ℝ) (A : Finset Site)
    (ha : ∀ s u v, obs (h.join hv s u v) A =
      f (h.join hv s u u) * g (h.join hv s v v)) :
    corr V K A = (partitionFunction (graph V) (par K))⁻¹ *
      ∑ s, h.coeff hv K f s * h.coeff hv K g s := by
  unfold corr gibbsExpectation
  rw [← Equiv.sum_comp (h.glue hv), Fintype.sum_prod_type]
  apply congrArg
  apply Finset.sum_congr rfl
  intro s _
  rw [Fintype.sum_prod_type]
  unfold coeff
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  change obs (h.join hv s u v) A * boltzmannWeight _ _ (h.join hv s u v) = _
  rw [ha, h.factor]
  ring

private def mono (x : Site) (σ : Config V) := signal σ x
private def trio (b c d : Site) (σ : Config V) := signal σ b * signal σ c * signal σ d

private theorem first (s : Face V r) (u v : Half V r) (x : Site) (hx : x ∈ V)
    (hr : 0 ≤ r x) :
    signal (h.join hv s u v) x = signal (h.join hv s u u) x := by
  rw [at_site _ _ hx, at_site _ _ hx, h.left hv s u v ⟨x,hx⟩ hr]

private theorem second (s : Face V r) (u v : Half V r) (x : Site) (hx : x ∈ V)
    (hr : 0 ≤ r x) :
    signal (h.join hv s u v) (p.mirror x) = signal (h.join hv s v v) x := by
  rw [at_site _ _ (hv x hx), at_site _ _ hx]
  change ((h.join hv s u v (mir hv ⟨x,hx⟩)).toSign : ℝ) = _
  rw [h.swap, h.left hv s v u ⟨x,hx⟩ hr]

private def S (p : Probe) (Q : Finset Site → ℝ) :=
  ∑ x ∈ p.U, ∑ y ∈ p.U, p.w x * p.w y * Q ({x} ∆ {p.mirror y})

private def M (p : Probe) (Q : Finset Site → ℝ) (b c d : Site) :=
  ∑ x ∈ p.U, p.w x * Q (StrictIsing.Cubic.marks x b c d)

private def T (p : Probe) (Q : Finset Site → ℝ) (b c d : Site) :=
  Q (tripleMarks b c d ∆ tripleMarks (p.mirror b) (p.mirror c) (p.mirror d))

private theorem estimate {ι : Type} [Fintype ι] (p : Probe) (Q : Finset Site → ℝ)
    (b c d : Site) (z : ℝ) (hz : 0 ≤ z)
    (f : Site → ι → ℝ) (g : ι → ℝ)
    (hff : ∀ x ∈ p.U, ∀ y ∈ p.U,
      Q ({x} ∆ {p.mirror y}) = z * ∑ s, f x s * f y s)
    (hfg : ∀ x ∈ p.U, Q (StrictIsing.Cubic.marks x b c d) = z * ∑ s, f x s * g s)
    (hgg : T p Q b c d = z * ∑ s, g s * g s) :
    0 ≤ S p Q ∧ M p Q b c d ^ 2 ≤ S p Q * T p Q b c d := by
  let F (s : ι) := ∑ x ∈ p.U, p.w x * f x s
  have hs : S p Q = z * ∑ s, F s ^ 2 := by
    unfold F S
    simp only [sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ)]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.sum_comm (s := Finset.univ)]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [hff x hx y hy, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun s _ => by ring)
  have hm : M p Q b c d = z * ∑ s, F s * g s := by
    unfold F M
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ)]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [hfg x hx, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun s _ => by ring)
  rw [hs, hm, hgg]
  constructor
  · exact mul_nonneg hz (Finset.sum_nonneg fun s _ => sq_nonneg _)
  · rw [mul_pow, mul_mul_mul_comm z _ z _, ← sq]
    simp only [← sq]
    exact mul_le_mul_of_nonneg_left (Finset.sum_mul_sq_le_sq_mul_sq _ F g) (sq_nonneg _)

private theorem other (s : Face V r) (u v : Half V r) (x : Site) (hx : x ∈ V)
    (hr : r x ≤ 0) :
    signal (h.join hv s u v) x = signal (h.join hv s v v) (p.mirror x) := by
  have hp := h.second hv s u v (p.mirror x) (hv _ hx) (by rw [h.flip]; omega)
  rwa [h.inv x] at hp

private theorem finite (K : ℝ) (hu : p.U ⊆ V) (hb : b ∈ V) (hc : c ∈ V) (hd : d ∈ V)
    (h : p.Plane b c d r) (hv : ∀ x ∈ V, p.mirror x ∈ V) :
    0 ≤ S p (corr V K) ∧ M p (corr V K) b c d ^ 2 ≤
      S p (corr V K) * T p (corr V K) b c d := by
  obtain ⟨hb',hc',hd'⟩ := h.marks
  have atom (σ : Config V) (z : Site) : obs σ {z} = signal σ z := rfl
  apply estimate p _ b c d _ (inv_nonneg.mpr (partitionFunction_pos (graph V) (par K)).le)
    (fun x => h.coeff hv K (mono x))
    (h.coeff hv K (trio (p.mirror b) (p.mirror c) (p.mirror d)))
  · intro x hx y hy
    apply h.gram
    intro s u v
    rw [fusion]
    exact congrArg₂ (· * ·) (h.first hv s u v x (hu hx) (h.support x hx))
      (h.second hv s u v y (hu hy) (h.support y hy))
  · intro x hx
    apply h.gram
    intro s u v
    simp only [StrictIsing.Cubic.marks, fusion, atom, mono, trio]
    rw [h.first hv s u v x (hu hx) (h.support x hx), h.other hv s u v b hb hb',
      h.other hv s u v c hc hc', h.other hv s u v d hd hd']
    ring
  · unfold T
    apply h.gram
    intro s u v
    simp only [tripleMarks, fusion, atom, trio]
    rw [h.other hv s u v b hb hb', h.other hv s u v c hc hc', h.other hv s u v d hd hd',
      h.first hv s u v (p.mirror b) (hv _ hb) (by rw [h.flip]; omega),
      h.first hv s u v (p.mirror c) (hv _ hc) (by rw [h.flip]; omega),
      h.first hv s u v (p.mirror d) (hv _ hd) (by rw [h.flip]; omega)]
    ring

/-- Symmetrization works for mirrors translated away from the origin. -/
private def boxes (p : Probe) : Exhaustion Site where
  volume n := (cubicExhaustion 3).volume n ∪ ((cubicExhaustion 3).volume n).image p.mirror
  mono := by
    intro m n hmn
    exact Finset.union_subset_union ((cubicExhaustion 3).mono hmn)
      (Finset.image_mono p.mirror ((cubicExhaustion 3).mono hmn))
  exhaust := by
    intro A
    obtain ⟨N,hN⟩ := (cubicExhaustion 3).exhaust A
    exact ⟨N,fun n hn => (hN n hn).trans Finset.subset_union_left⟩

include h in
private theorem stable (n : ℕ) : ∀ x ∈ (boxes p).volume n, p.mirror x ∈ (boxes p).volume n := by
  intro x hx
  rcases Finset.mem_union.mp hx with hx | hx
  · exact Finset.mem_union.mpr (Or.inr (Finset.mem_image_of_mem _ hx))
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
  rw [h.inv y]
  exact Finset.mem_union.mpr (Or.inl hy)

private theorem convergence (p : Probe) {K : ℝ} (hK : 0 < K) (A : Finset Site) :
    Tendsto (fun n => corr ((boxes p).volume n) K A) atTop (𝓝 (moment K A)) := by
  let G := latticeGraph 3
  have hf : Ferromagnetic (par K) := ⟨zero_le_one, le_rfl, hK⟩
  unfold moment
  rw [correlationInfinite_indep_exhaustion G _ (boxes p) (par K) hf A]
  refine (tendsto_correlationAlongExhaustion_correlationInfinite G (boxes p) (par K) hf A).congr' ?_
  obtain ⟨N,hN⟩ := (boxes p).exhaust A
  filter_upwards [eventually_ge_atTop N] with n hn
  have eq : liftFinset A (hN n hn) = cut ((boxes p).volume n) A := by
    ext x; simp [mem_liftFinset, cut]
  rw [correlationAlongExhaustion_of_subset _ _ _ (hN n hn), eq]
  rfl

end Plane

open Plane in
/-- Reflected Cauchy–Schwarz for a signed linear probe and three opposite spins.
The separation and reflection conditions are purely geometric. -/
theorem schwarz (p : Probe) {K : ℝ} (hK : 0 < K) (b c d : Site)
    {r : Site → ℤ} (h : p.Plane b c d r) :
    0 ≤ p.single K ∧ (p.mixed K b c d)^2 ≤ p.single K * p.triple K b c d := by
  let Q (n : ℕ) := corr ((boxes p).volume n) K
  have hs : Tendsto (fun n => S p (Q n)) atTop (𝓝 (p.single K)) := by
    unfold S single pair
    exact tendsto_finset_sum _ (fun x _ => tendsto_finset_sum _ (fun y _ =>
      tendsto_const_nhds.mul (convergence p hK _)))
  have hm : Tendsto (fun n => M p (Q n) b c d) atTop (𝓝 (p.mixed K b c d)) := by
    unfold M mixed
    exact tendsto_finset_sum _ (fun x _ => tendsto_const_nhds.mul (convergence p hK _))
  have ht : Tendsto (fun n => T p (Q n) b c d) atTop (𝓝 (p.triple K b c d)) :=
    convergence p hK _
  have hev : ∀ᶠ n in atTop, 0 ≤ S p (Q n) ∧ M p (Q n) b c d ^ 2 ≤
      S p (Q n) * T p (Q n) b c d := by
    obtain ⟨N,hN⟩ := (boxes p).exhaust (p.U ∪ {b,c,d})
    filter_upwards [eventually_ge_atTop N] with n hn
    have H := hN n hn
    exact Plane.finite K (Finset.subset_union_left.trans H)
      (H (by simp)) (H (by simp)) (H (by simp)) h (h.stable n)
  exact ⟨ge_of_tendsto hs (hev.mono fun _ he => he.1),
    le_of_tendsto_of_tendsto (hm.pow 2) (hs.mul ht) (hev.mono fun _ he => he.2)⟩



/-- Specialization to either side of any translated coordinate plane. -/
theorem schwarz_axis (p : Probe) {K : ℝ} (hK : 0 < K) (b c d : Site)
    (i : Fin 3) (m : ℤ)
    (hm : ∀ x j, p.mirror x j = if j = i then 2 * m - x j else x j)
    (hs : ((∀ x ∈ p.U, m ≤ x i) ∧ b i ≤ m ∧ c i ≤ m ∧ d i ≤ m) ∨
          ((∀ x ∈ p.U, x i ≤ m) ∧ m ≤ b i ∧ m ≤ c i ∧ m ≤ d i)) :
    0 ≤ p.single K ∧ (p.mixed K b c d)^2 ≤ p.single K * p.triple K b c d := by
  have inv : Function.Involutive p.mirror := by
    intro x; funext j
    rw [hm, hm]
    split <;> omega
  have adj : ∀ x y, (latticeGraph 3).Adj (p.mirror x) (p.mirror y) ↔
      (latticeGraph 3).Adj x y := by
    intro x y
    change (∑ j, |p.mirror x j - p.mirror y j|) = 1 ↔ (∑ j, |x j - y j|) = 1
    have e : (∑ j, |p.mirror x j - p.mirror y j|) = ∑ j, |x j - y j| := by
      apply Finset.sum_congr rfl
      intro j _
      rw [hm, hm]
      split
      · rw [show 2*m - x j - (2*m - y j) = y j - x j by ring, abs_sub_comm]
      · rfl
    rw [e]
  have fixed (x : Site) (hx : x i = m) : p.mirror x = x := by
    funext j
    rw [hm]
    split
    · subst j; omega
    · rfl
  have step (x y : Site) (hxy : (latticeGraph 3).Adj x y) :
      -1 ≤ x i - y i ∧ x i - y i ≤ 1 := by
    apply abs_le.mp
    have hsum : (∑ j, |x j - y j|) = 1 := hxy
    exact (Finset.single_le_sum (f := fun j => |x j - y j|)
      (fun j _ => abs_nonneg _) (Finset.mem_univ i)).trans hsum.le
  rcases hs with ⟨hu,hb,hc,hd⟩ | ⟨hu,hb,hc,hd⟩
  · apply p.schwarz hK b c d (r := fun x => x i - m)
    refine ⟨inv,adj,?_,?_,?_,?_,?_⟩
    · intro x; rw [hm, if_pos rfl]; omega
    · intro x hx; exact fixed x (by omega)
    · intro x y hxy hpos; have := step x y hxy; omega
    · intro x hx; exact sub_nonneg.mpr (hu x hx)
    · omega
  · apply p.schwarz hK b c d (r := fun x => m - x i)
    refine ⟨inv,adj,?_,?_,?_,?_,?_⟩
    · intro x; rw [hm, if_pos rfl]; omega
    · intro x hx; exact fixed x (by omega)
    · intro x y hxy hpos; have := step x y hxy; omega
    · intro x hx; exact sub_nonneg.mpr (hu x hx)
    · omega



/-- Repeated marks turn the three opposite spins into a single opposite spin. -/
theorem linear_schwarz (p : Probe) {K : ℝ} (hK : 0 < K)
    {b c d : Site} {r : Site → ℤ} (h : p.Plane b c d r) (y : Site) (hy : r y ≤ 0) :
    p.linear K y ^ 2 ≤ p.single K * pair K y (p.mirror y) := by
  have hp : p.Plane y y y r :=
    ⟨h.inv, h.adj, h.flip, h.fixed, h.sep, h.support, hy, hy, hy⟩
  have eq : p.mixed K y y y = p.linear K y := by
    unfold mixed linear StrictIsing.Cubic.marks pair
    simp only [symmDiff_self, symmDiff_bot]
  have eq' : p.triple K y y y = pair K y (p.mirror y) := by
    unfold triple pair tripleMarks
    rw [symmDiff_self, bot_symmDiff, symmDiff_self, bot_symmDiff]
  have hs := (p.schwarz hK y y y hp).2
  rwa [eq, eq'] at hs

end StrictIsing.Cubic.Probe
