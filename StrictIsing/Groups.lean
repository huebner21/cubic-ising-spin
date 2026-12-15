import StrictIsing.Transfer
import StrictIsing.Restricted
import StrictIsing.Allocation

/-! Independence of the two colour groups follows by testing their
occupied sets on rectangles of restrictions, then by finite inversion. -/
noncomputable section
namespace StrictIsing.Words
open StrictIsing.Cubic Finset HigherVoa.Ising
open scoped symmDiff Classical

def eitherMask (P : Finset Colour) (D E : Pool) (i : Colour) :=
  if i ∈ P then D else E

variable {N : ℕ} {k : ℝ} {a b c d : Site}

theorem groups_mask (t : BoxWord N) (s : Colour → Finset Site)
    (P Q : Finset Colour) (hp : ∀ i, i ∈ Q ↔ i ∉ P) (D E : Pool) :
    (masked t s (eitherMask P D E)).card =
      ∑ c ∈ colourings (ends t) s,
        (if occ (ends t) c P ⊆ D ∧ occ (ends t) c Q ⊆ E then 1 else 0 : ℕ) := by
  unfold masked
  rw [card_filter]
  refine sum_congr rfl fun c _ => ?_
  have h (S : Finset Colour) (L : Pool) :
      occ (ends t) c S ⊆ L ↔ ∀ i, c i ∈ S → ends t i ∈ L := by
    constructor
    · exact fun h i hi => h (mem_occ.mpr ⟨i,hi,rfl⟩)
    · intro he e hm
      obtain ⟨i,hi,rfl⟩ := mem_occ.mp hm
      exact he i hi
  simp only [h]
  have he : (∀ i, ends t i ∈ eitherMask P D E (c i)) ↔
      (∀ i, c i ∈ P → ends t i ∈ D) ∧ (∀ i, c i ∈ Q → ends t i ∈ E) := by
    constructor
    · intro hf
      exact ⟨fun i hi => by simpa [eitherMask,hi] using hf i,
        fun i hi => by simpa [eitherMask,(hp _).mp hi] using hf i⟩
    · rintro ⟨hl,hr⟩ i
      unfold eitherMask
      split
      · exact hl i ‹_›
      · exact hr i ((hp _).mpr ‹_›)
  simp only [he]

theorem groups_sum (hk : 0 ≤ k) (s : Colour → Finset Site) (hs : ∀ i, s i ⊆ region N)
    (P Q : Finset Colour) (hp : ∀ i, i ∈ Q ↔ i ∉ P)
    (A B C D : Finset Site)
    (prod : ∀ L R : Pool, (∏ i, restricted N k (eitherMask P L R i) (s i)) =
      restricted N k L A * restricted N k L B * (restricted N k R C * restricted N k R D))
    (f g : Pool → ℝ) :
    HasSum (fun t : BoxWord N => mass k t * ∑ c ∈ colourings (ends t) s,
      f (occ (ends t) c P) * g (occ (ends t) c Q))
      (mean N k A B f * mean N k C D g) := by
  refine support_transfer s P (fun t c => g (occ (ends t) c Q)) A B (mean N k C D g) ?_ f
  intro L _
  rw [mul_comm _ (mean N k C D g)]
  have he := support_transfer (N := N) (k := k) s Q (fun t c => below L (occ (ends t) c P))
    C D (restricted N k L A * restricted N k L B)
  suffices hh : ∀ R ⊆ pool N, HasSum (fun t : BoxWord N =>
        mass k t * ∑ c ∈ colourings (ends t) s,
          below R (occ (ends t) c Q) * below L (occ (ends t) c P))
      (restricted N k R C * restricted N k R D * (restricted N k L A * restricted N k L B)) by
    apply (he hh g).congr_fun
    exact fun t => congrArg (mass k t * ·) (sum_congr rfl fun _ _ => mul_comm _ _)
  intro R _
  rw [mul_comm,← prod L R]
  apply (restricted_sum hk s hs (eitherMask P L R)).congr_fun
  intro t
  rw [groups_mask t s P Q hp]
  push_cast
  refine congrArg (mass k t * ·) (sum_congr rfl fun c _ => ?_)
  unfold below
  by_cases u : occ (ends t) c P ⊆ L <;> by_cases v : occ (ends t) c Q ⊆ R <;> simp [u,v]

theorem two_subset {x y : Site} (hx : x ∈ region N) (hy : y ∈ region N) :
    two x y ⊆ region N := by
  intro z hz
  rcases mem_symmDiff.mp hz with he|he
  · exact singleton_subset_iff.mpr hx he.1
  · exact singleton_subset_iff.mpr hy he.1

theorem double_zero_sum (hk : 0 ≤ k) (ha : a ∈ region N) (hb : b ∈ region N)
    (hc : c ∈ region N) (hd : d ∈ region N) (z y : Site) :
    HasSum (fun t : BoxWord N => mass k t * double₀ (ends t) a b c d z y)
      (visitsMass N k a b z y * visitsMass N k c d z y) := by
  refine groups_sum hk (src4 ∅ (two a b) ∅ (two c d)) ?_
    {(0,0),(0,1)} {(1,0),(1,1)} (by decide)
    ∅ (two a b) ∅ (two c d) ?_
    (fun H => connInd H a z * connInd H a y) (fun H => connInd H c z * connInd H c y)
  · intro i
    unfold src4
    split_ifs <;> first | exact empty_subset _ | exact two_subset ha hb | exact two_subset hc hd
  · intro L R
    rw [prod_F2]
    simp [eitherMask,src4,mul_assoc]

theorem double_one_sum (hk : 0 ≤ k) (ha : a ∈ region N) (hb : b ∈ region N)
    (hc : c ∈ region N) (hd : d ∈ region N) (z y : Site) :
    HasSum (fun t : BoxWord N => mass k t * double₁ (ends t) a b c d z y)
      (visitsMass N k a c z y * visitsMass N k b d z y) := by
  refine groups_sum hk (src4 ∅ ∅ (two a c) (two b d)) ?_
    {(0,0),(1,0)} {(0,1),(1,1)} (by decide)
    ∅ (two a c) ∅ (two b d) ?_
    (fun H => connInd H a z * connInd H a y) (fun H => connInd H b z * connInd H b y)
  · intro i
    unfold src4
    split_ifs <;> first | exact empty_subset _ | exact two_subset ha hc | exact two_subset hb hd
  · intro L R
    rw [prod_F2]
    simp [eitherMask,src4]
    ring

end StrictIsing.Words
