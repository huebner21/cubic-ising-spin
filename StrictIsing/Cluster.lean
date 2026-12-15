import StrictIsing.BoxDef

/-! Separating a finite occupied edge set at the component of a marked site. -/
noncomputable section
namespace StrictIsing.Words
open StrictIsing.Cubic HigherVoa.Ising Finset
open scoped Classical

/-- Include the root even when it is isolated. -/
def cluster (E : Finset (Sym2 Site)) (a : Site) : Finset Site :=
  (insert a (E.biUnion Sym2.toFinset)).filter (Conn E a)

/-- Retain exactly those edges both of whose endpoints lie in the exposed set. -/
def inside (P : Finset (Sym2 Site)) (C : Finset Site) :=
  P.filter (fun e => ∀ x ∈ e, x ∈ C)

/-- Edges fully outside the exposed set, excluding the crossing edges. -/
def outside (P : Finset (Sym2 Site)) (C : Finset Site) :=
  P.filter (fun e => ∀ x ∈ e, x ∉ C)

variable {E P H L R : Finset (Sym2 Site)} {a x y : Site} {C : Finset Site}

@[simp] theorem mem_cluster : x ∈ cluster E a ↔ Conn E a x := by
  refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨?_,h⟩⟩
  unfold Conn at h
  cases h with
  | refl => exact mem_insert_self _ _
  | tail _ hjk =>
    exact mem_insert_of_mem (mem_biUnion.mpr ⟨_, hjk,
      Sym2.mem_toFinset.mpr (Sym2.mem_iff.mpr (Or.inr rfl))⟩)

theorem root_mem_cluster (E : Finset (Sym2 Site)) (a : Site) : a ∈ cluster E a :=
  mem_cluster.mpr (Conn.refl _ _)

@[simp] theorem mem_inside : s(x,y) ∈ inside P C ↔ s(x,y) ∈ P ∧ x ∈ C ∧ y ∈ C := by
  simp [inside, Sym2.mem_iff, or_imp, forall_and]

@[simp] theorem mem_outside : s(x,y) ∈ outside P C ↔ s(x,y) ∈ P ∧ x ∉ C ∧ y ∉ C := by
  simp [outside, Sym2.mem_iff, or_imp, forall_and]

theorem inside_subset (P : Finset (Sym2 Site)) (C : Finset Site) : inside P C ⊆ P :=
  filter_subset _ _

theorem outside_subset (P : Finset (Sym2 Site)) (C : Finset Site) : outside P C ⊆ P :=
  filter_subset _ _

theorem inside_disjoint_outside (P : Finset (Sym2 Site)) (C : Finset Site) :
    Disjoint (inside P C) (outside P C) := by
  apply Finset.disjoint_left.mpr
  intro e
  induction e using Sym2.ind with
  | _ x y => exact fun hi ho => (mem_outside.mp ho).2.1 (mem_inside.mp hi).2.1

theorem cluster_eq_union (hh : H ⊆ P) (hc : cluster H a = C) :
    H = H ∩ inside P C ∪ H ∩ outside P C := by
  apply Finset.Subset.antisymm _ (union_subset inter_subset_left inter_subset_left)
  intro e
  induction e using Sym2.ind with
  | _ x y =>
    intro h
    have e : x ∈ C ↔ y ∈ C := by
      rw [← hc, mem_cluster, mem_cluster]
      exact ⟨fun t => Conn.trans t (Conn.of_mem h), fun t => Conn.trans t (Conn.of_mem h).symm⟩
    by_cases hx : x ∈ C
    · exact mem_union.mpr (Or.inl (mem_inter.mpr ⟨h, mem_inside.mpr ⟨hh h,hx,e.mp hx⟩⟩))
    · exact mem_union.mpr (Or.inr (mem_inter.mpr ⟨h, mem_outside.mpr
        ⟨hh h,hx,mt e.mpr hx⟩⟩))

theorem cluster_inter_inside (hh : H ⊆ P) (hc : cluster H a = C) :
    cluster (H ∩ inside P C) a = C := by
  subst C
  ext x
  rw [mem_cluster, mem_cluster]
  refine ⟨Conn.mono inter_subset_left, fun h => ?_⟩
  unfold Conn at h ⊢
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail hxy hyz ih =>
    exact ih.tail (mem_inter.mpr ⟨hyz, mem_inside.mpr
      ⟨hh hyz, mem_cluster.mpr hxy, mem_cluster.mpr (hxy.tail hyz)⟩⟩)

theorem cluster_union_outside (hc : cluster L a = C) (hr : R ⊆ outside P C) :
    cluster (L ∪ R) a = C := by
  subst C
  ext x
  rw [mem_cluster, mem_cluster]
  refine ⟨fun h => ?_, Conn.mono subset_union_left⟩
  unfold Conn at h ⊢
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hyz ih =>
    rcases mem_union.mp hyz with h | h
    · exact ih.tail h
    · exact False.elim ((mem_outside.mp (hr h)).2.1 (mem_cluster.mpr ih))

theorem union_inter_inside (hl : L ⊆ inside P C) (hr : R ⊆ outside P C) :
    (L ∪ R) ∩ inside P C = L := by
  ext e
  constructor
  · intro h
    obtain ⟨he,hi⟩ := mem_inter.mp h
    exact (mem_union.mp he).resolve_right (fun he' =>
      Finset.disjoint_left.mp (inside_disjoint_outside P C) hi (hr he'))
  · intro he
    exact mem_inter.mpr ⟨mem_union.mpr (Or.inl he), hl he⟩

theorem union_inter_outside (hl : L ⊆ inside P C) (hr : R ⊆ outside P C) :
    (L ∪ R) ∩ outside P C = R := by
  ext e
  constructor
  · intro h
    obtain ⟨he,ho⟩ := mem_inter.mp h
    exact (mem_union.mp he).resolve_left (fun he' =>
      Finset.disjoint_left.mp (inside_disjoint_outside P C) (hl he') ho)
  · intro he
    exact mem_inter.mpr ⟨mem_union.mpr (Or.inr he), hr he⟩

/-- After fixing the occupied interior, the exterior is completely unrestricted. -/
theorem sum_by_cluster_inside (P : Finset (Sym2 Site)) (a : Site) (C : Finset Site)
    (L : Finset (Sym2 Site)) (F : Finset (Sym2 Site) → ℝ)
    (hl : L ⊆ inside P C) (hc : cluster L a = C) :
    (∑ H ∈ P.powerset with cluster H a = C ∧ H ∩ inside P C = L, F H) =
      ∑ R ∈ (outside P C).powerset, F (L ∪ R) := by
  symm
  apply Finset.sum_bij (fun R _ => L ∪ R)
  · intro R hR
    have hr := mem_powerset.mp hR
    exact mem_filter.mpr ⟨mem_powerset.mpr (union_subset (hl.trans (inside_subset _ _))
      (hr.trans (outside_subset _ _))), cluster_union_outside hc hr, union_inter_inside hl hr⟩
  · intro R hR S hS he
    have h := congrArg (fun E => E ∩ outside P C) he
    exact (union_inter_outside hl (mem_powerset.mp hR)).symm.trans
      (h.trans (union_inter_outside hl (mem_powerset.mp hS)))
  · intro H hH
    obtain ⟨hh,hc',hi⟩ := mem_filter.mp hH
    refine ⟨H ∩ outside P C, mem_powerset.mpr inter_subset_right, ?_⟩
    rw [← hi]
    exact (cluster_eq_union (mem_powerset.mp hh) hc').symm
  · intro R _
    rfl

/-- Decompose the complete fiber of the component map into its possible
interiors and, independently, all occupations on the outside. -/
theorem sum_by_cluster (P : Finset (Sym2 Site)) (a : Site) (C : Finset Site)
    (F : Finset (Sym2 Site) → ℝ) :
    (∑ H ∈ P.powerset with cluster H a = C, F H) =
      ∑ L ∈ (inside P C).powerset with cluster L a = C,
        ∑ R ∈ (outside P C).powerset, F (L ∪ R) := by
  have maps : ∀ H ∈ P.powerset.filter (fun H => cluster H a = C),
      H ∩ inside P C ∈ (inside P C).powerset.filter (fun L => cluster L a = C) := by
    intro H hH
    obtain ⟨hh,hc⟩ := mem_filter.mp hH
    exact mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right,
      cluster_inter_inside (mem_powerset.mp hh) hc⟩
  rw [← sum_fiberwise_of_maps_to (g := fun H => H ∩ inside P C) maps F]
  refine Finset.sum_congr rfl fun L hL => ?_
  obtain ⟨hl,hc⟩ := mem_filter.mp hL
  rw [Finset.filter_filter]
  exact sum_by_cluster_inside P a C L F (mem_powerset.mp hl) hc

end StrictIsing.Words
