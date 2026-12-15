/-
Adapted from Zhongpu Qiu, Universal rotational invariance of two-point functions
in cubic lattice models, rp-rotation-lean, commit 371626b2359e5b23be0e87f1473fa389364db8a7.
CC BY 4.0. See third_party/Qiu/LICENSE and third_party/Qiu/README.md.
Modified for Lean 4.29.0, combined imports, sections and adjusted proofs.
-/
import StrictIsing.QiuBase

/-! Source 19 · MathlibProbe.RotorPacketParitySmoothing. -/
section
/-! # A physical finite stencil for the even-layer spectrum

Average each lattice mark with the product tent supported on the 27 adjacent
sites. The covariance of the new marks is the double convolution below. For
either mirror one unit of inward translation puts every constituent in the
closed half lattice. Reindexing the second tent by that mirror gives the
original positive-time packet of the smoothed covariance with delay one.
The one-dimensional tent also converts a one-step increment to two
two-step increments. The measure-level proof and the normalization for the
unsmoothed susceptibility are given in SM-1--5 of the packet manuscript.
-/

noncomputable section
open Finset MeasureTheory
namespace IsingScaling.Packet.ParitySmoothing

abbrev Offset := Fin 3 × Fin 3 × Fin 3

def value (a : Fin 3) : ℤ := (a.val : ℤ) - 1
def weight (a : Fin 3) : ℝ := if a = 1 then 1/2 else 1/4
def place (a : Offset) : Site := ![value a.1, value a.2.1, value a.2.2]
def mass (a : Offset) : ℝ := weight a.1 * weight a.2.1 * weight a.2.2

theorem mass_nonneg (a : Offset) : 0 ≤ mass a := by
  have hw (i : Fin 3) : 0 ≤ weight i := by unfold weight; split_ifs <;> norm_num
  exact mul_nonneg (mul_nonneg (hw _) (hw _)) (hw _)

theorem sum_mass : ∑ a : Offset, mass a = 1 := by
  simp only [Fintype.sum_prod_type, mass, Fin.sum_univ_three]
  norm_num [show weight 0 = 1/4 by rfl, show weight 1 = 1/2 by rfl,
    show weight 2 = 1/4 by rfl]

/-- The actual same-stencil two-site function after replacing each mark by
the finite weighted sum. -/
def smooth (g : Site → ℝ) (z : Site) : ℝ :=
  ∑ a : Offset, ∑ b : Offset, mass a * mass b * g (z + place a - place b)

theorem smooth_nonneg {g : Site → ℝ} (h : ∀ x, 0 ≤ g x) (z : Site) :
    0 ≤ smooth g z :=
  sum_nonneg fun a _ => sum_nonneg fun b _ =>
    mul_nonneg (mul_nonneg (mass_nonneg a) (mass_nonneg b)) (h _)

def tip : Bool → Site → ℤ
  | false, z => z 0
  | true, z => z 0 - z 1

def reflection : Bool → Site → Site
  | false, z => signedPerm (Equiv.refl _) (fun k => decide (k = 0)) z
  | true, z => signedPerm (Equiv.swap 0 1) (fun _ => false) z

def layered : Bool → ℤ → ℤ → ℤ → Site
  | false, m, x, y => ![m,x,y]
  | true, m, x, y => ![x+m,x-m,y]

private def offsetMirror : Bool → Equiv.Perm Offset
  | false => Equiv.prodCongr (Equiv.swap 0 2) (Equiv.refl _)
  | true => { toFun := fun p => (p.2.1,p.1,p.2.2),
              invFun := fun p => (p.2.1,p.1,p.2.2),
              left_inv := fun _ => rfl, right_inv := fun _ => rfl }

private theorem mass_mirror (d : Bool) (a : Offset) : mass (offsetMirror d a) = mass a := by
  rcases a with ⟨i,j,k⟩
  cases d
  · have hi : weight (Equiv.swap 0 2 i) = weight i := by fin_cases i <;> rfl
    change weight (Equiv.swap 0 2 i) * weight j * weight k = _
    rw [hi]
    rfl
  · change weight j * weight i * weight k = weight i * weight j * weight k
    ring

private theorem place_mirror (d : Bool) (a : Offset) :
    place (offsetMirror d a) = reflection d (place a) := by
  rcases a with ⟨i,j,k⟩
  cases d
  · fin_cases i <;> funext c <;> fin_cases c <;> rfl
  · funext c; fin_cases c <;> rfl

private theorem coord_bound (i : Fin 3) : -1 ≤ value i ∧ value i ≤ 1 := by
  fin_cases i <;> norm_num [value]

theorem place_bound (a : Offset) (i : Fin 3) : -1 ≤ place a i ∧ place a i ≤ 1 := by
  fin_cases i <;> exact coord_bound _

private theorem mark_inside (d : Bool) (p : ℕ) (x y : ℤ) (a : Offset) :
    0 ≤ tip d (layered d ((p:ℤ)+1) x y + place a) := by
  have hp : 0 ≤ (p : ℤ) := Int.natCast_nonneg _
  have h₀ := coord_bound a.1
  have h₁ := coord_bound a.2.1
  cases d
  · change 0 ≤ (p:ℤ)+1+value a.1
    omega
  · change 0 ≤ x+((p:ℤ)+1)+value a.1-(x-((p:ℤ)+1)+value a.2.1)
    omega

private theorem mark_difference (d : Bool) (p q : ℕ) (x y X Y : ℤ) (a b : Offset) :
    (layered d ((p:ℤ)+1) x y + place a) -
      reflection d (layered d ((q:ℤ)+1) X Y + place b) =
    layered d ((p+q:ℕ)+2) (x-X) (y-Y) + place a - place (offsetMirror d b) := by
  rw [place_mirror]
  have h0 (z : Site) : reflection false z = ![-z 0,z 1,z 2] := by funext i; fin_cases i <;> rfl
  have h1 (z : Site) : reflection true z = ![z 1,z 0,z 2] := by funext i; fin_cases i <;> rfl
  funext c
  cases d <;> fin_cases c <;>
    simp [layered,h0,h1,place] <;> ring

private theorem packet_prod_sum {ι : Type} [Fintype ι] (a : ι × Offset → ℝ) :
    ∑ t, a t = ∑ i, ∑ b : Offset, a (i,b) := Fintype.sum_prod_type _

private theorem expand (d : Bool) {ι : Type} [Fintype ι] (g : Site → ℝ) (c : ι → ℝ)
    (x y : ι → ℤ) (n : ℕ) :
    evenPacket (fun t : ι × Offset => c t.1 * mass t.2)
      (fun m i j => g (layered d ((m:ℤ)+2) (x i.1-x j.1) (y i.1-y j.1) +
        place i.2 - place (offsetMirror d j.2))) n =
      Packet.gridPacket d (smooth g) c x y (n+1) := by
  classical
  have hrhs : Packet.gridPacket d (smooth g) c x y (n+1) =
      ∑ i, ∑ j, c i * c j * smooth g
        (layered d (((2*n:ℕ):ℤ)+2) (x i-x j) (y i-y j)) := by
    have hh : ((2*(n+1):ℕ):ℤ) = ((2*n:ℕ):ℤ)+2 := by omega
    cases d <;> simp [Packet.gridPacket, evenPacket, layered, hh]
  rw [hrhs]
  simp only [evenPacket, packet_prod_sum]
  apply sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro j _
  simp only [smooth, Finset.mul_sum]
  apply sum_congr rfl
  intro a _
  let B (b : Offset) := c i * c j * (mass a * mass b *
    g (layered d (((2*n:ℕ):ℤ)+2) (x i-x j) (y i-y j) + place a - place b))
  change _ = ∑ b, B b
  rw [← Equiv.sum_comp (offsetMirror d) B]
  apply sum_congr rfl
  intro b _
  simp only [B,mass_mirror]
  ring

/-- A single delayed positive Hausdorff measure for all times of the
physical smoothed packet. There is no hypothesis on a second parallel mirror. -/
theorem delayed_gridPacket_of_site_form (d : Bool) (g : Site → ℝ)
    (hg : ∀ z, |g z| ≤ 1) (hr : Packet.SiteReflectedPositive g (tip d) (reflection d))
    {ι : Type} [Fintype ι] (c : ι → ℝ) (x y : ι → ℤ) :
    ∃ ν : FiniteMeasure Packet.UnitInterval, ∀ n,
      (∫ t, (t:ℝ)^n ∂(ν : Measure Packet.UnitInterval)) =
        Packet.gridPacket d (smooth g) c x y (n+1) := by
  let T (p : ℕ) (i : ι × Offset) := layered d ((p:ℤ)+1) (x i.1) (y i.1) + place i.2
  let K (m : ℕ) (i j : ι × Offset) := g
    (layered d ((m:ℤ)+2) (x i.1-x j.1) (y i.1-y j.1) + place i.2 - place (offsetMirror d j.2))
  let w (i : ι × Offset) := c i.1 * mass i.2
  obtain ⟨ν,hν⟩ := Packet.hausdorff_moments (a := evenPacket w K)
    (fun k n => Packet.completeMonotone_of_site_reflection hg (tip d) (reflection d) hr T
      (fun p i => mark_inside d p _ _ i.2) K
      (fun p q i j => congrArg g (mark_difference d p q _ _ _ _ i.2 j.2)) w k n)
  exact ⟨ν, fun n => (hν n).trans (expand d g c x y n)⟩

/-- One-dimensional binomial tent, applied to an arbitrary lattice field. -/
def along (v : Site) (g : Site → ℝ) (x : Site) : ℝ :=
  (g (x-v) + 2*g x + g (x+v)) / 4

/-- Exact conversion of a one-step difference to two even-step differences
on adjacent starting sites. -/
theorem along_step (v : Site) (g : Site → ℝ) (x : Site) :
    along v g (x+v) - along v g x =
    ((g (x+v+v)-g x) + (g (x+v)-g (x-v)))/4 := by
  simp only [along, add_sub_cancel_right]
  ring

private def axis (i : Fin 3) : Site := Pi.single i 1

private def atom (v : Site) (g : Site → ℝ) (x : Site) : ℝ :=
  ∑ i : Fin 3, weight i * g (x + value i • v)

private lemma atom_eq (v : Site) (g : Site → ℝ) : atom v g = along v g := by
  funext x
  rw [atom, Fin.sum_univ_three]
  simp only [show value 0 = -1 by rfl, show value 1 = 0 by rfl, show value 2 = 1 by rfl,
    show weight 0 = 1/4 by rfl, show weight 1 = 1/2 by rfl, show weight 2 = 1/4 by rfl,
    neg_one_zsmul, zero_zsmul,one_zsmul,add_zero,← sub_eq_add_neg,along]
  ring

private theorem atom_comm (u v : Site) (g : Site → ℝ) : atom u (atom v g) = atom v (atom u g) := by
  funext z
  simp only [atom, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [add_right_comm z]
  ring

private theorem place_axes (i j k : Fin 3) :
    place (i,j,k) = value i • axis 0 + value j • axis 1 + value k • axis 2 := by
  funext c
  fin_cases c <;> simp [place,axis]

private def oneSite (g : Site → ℝ) (z : Site) := ∑ a : Offset, mass a * g (z + place a)

private theorem oneSite_eq (g : Site → ℝ) :
    oneSite g = atom (axis 0) (atom (axis 1) (atom (axis 2) g)) := by
  funext z
  simp only [oneSite, atom, Fintype.sum_prod_type, Finset.mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  rw [place_axes]
  simp only [mass, mul_assoc, add_assoc]

/-- Average in the two coordinate directions other than i. -/
def rest (i : Fin 3) (g : Site → ℝ) : Site → ℝ :=
  if i = 0 then atom (axis 1) (atom (axis 2) g)
  else if i = 1 then atom (axis 0) (atom (axis 2) g)
  else atom (axis 0) (atom (axis 1) g)

private theorem oneSite_factor (i : Fin 3) (g : Site → ℝ) :
    oneSite g = along (axis i) (rest i g) := by
  rw [oneSite_eq, ← atom_eq]
  fin_cases i
  · rfl
  · change atom (axis 0) (atom (axis 1) (atom (axis 2) g)) =
      atom (axis 1) (atom (axis 0) (atom (axis 2) g))
    exact atom_comm _ _ _
  · change atom (axis 0) (atom (axis 1) (atom (axis 2) g)) =
      atom (axis 2) (atom (axis 0) (atom (axis 1) g))
    rw [atom_comm (axis 1) (axis 2), atom_comm (axis 0) (axis 2)]

private theorem smooth_oneSite (g : Site → ℝ) (z : Site) :
    smooth g z = ∑ b : Offset, mass b * oneSite g (z - place b) := by
  simp only [smooth,oneSite,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [show z + place j - place i = z - place i + place j by abel]
  ring

/-- In every coordinate the very same covariance used in the delayed
spectral theorem is a binomial average of a positive finite stencil.
Thus its one-step increment is controlled by even-step data. -/
theorem smooth_coordinate_factor (i : Fin 3) (g : Site → ℝ) :
    ∃ h : Site → ℝ, smooth g = along (Pi.single i 1) h ∧
      ∀ z, h z = ∑ b : Offset, mass b * rest i g (z - place b) := by
  let h (z : Site) := ∑ b : Offset, mass b * rest i g (z - place b)
  refine ⟨h, ?_, fun _ => rfl⟩
  funext z
  rw [smooth_oneSite, oneSite_factor i, along]
  change (∑ b : Offset, mass b * along (axis i) (rest i g) (z-place b)) =
    ((∑ b, mass b * rest i g (z-axis i-place b)) + 2*(∑ b, mass b * rest i g (z-place b))
      + ∑ b, mass b * rest i g (z+axis i-place b))/4
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
  refine sum_congr rfl fun b _ => ?_
  rw [along, show z-place b-axis i = z-axis i-place b by abel,
    show z-place b+axis i = z+axis i-place b by abel]
  ring

private def digits : Offset ≃ (Fin 3 → Fin 3) where
  toFun a := ![a.1, a.2.1, a.2.2]
  invFun f := (f 0,f 1,f 2)
  left_inv _ := rfl
  right_inv f := by funext j; fin_cases j <;> rfl

private def flip : Bool → Fin 3 → Fin 3
  | true, a => Equiv.swap 0 2 a
  | false, a => a

private theorem flip_twice (s : Bool) (i : Fin 3) : flip s (flip s i) = i := by
  cases s <;> fin_cases i <;> rfl

private def movedDigits (p : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) :
    Equiv.Perm (Fin 3 → Fin 3) where
  toFun f i := flip (s i) (f (p i))
  invFun f i := flip (s (p.symm i)) (f (p.symm i))
  left_inv f := by funext j; simp only [Equiv.apply_symm_apply, flip_twice]
  right_inv f := by funext j; simp only [Equiv.symm_apply_apply, flip_twice]

private def moved (p : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) : Equiv.Perm Offset :=
  digits.trans ((movedDigits p s).trans digits.symm)

private theorem digits_moved (p : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool)
    (a : Offset) (i : Fin 3) : digits (moved p s a) i = flip (s i) (digits a (p i)) := by
  simp only [moved,Equiv.trans_apply,Equiv.apply_symm_apply]
  rfl

private theorem place_digits (a : Offset) (i : Fin 3) : place a i = value (digits a i) := by
  fin_cases i <;> rfl

private theorem mass_digits (a : Offset) : mass a = ∏ i, weight (digits a i) := by
  rw [Fin.prod_univ_three]
  rfl

private theorem place_moved (p : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) (a : Offset) :
    place (moved p s a) = signedPerm p s (place a) := by
  funext i
  change place (moved p s a) i = (if s i then -place a (p i) else place a (p i))
  rw [place_digits, digits_moved, place_digits]
  generalize digits a (p i) = k
  cases s i <;> fin_cases k <;> rfl

private theorem mass_moved (p : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) (a : Offset) :
    mass (moved p s a) = mass a := by
  have hf (b : Bool) (i : Fin 3) : weight (flip b i) = weight i := by
    cases b <;> fin_cases i <;> rfl
  simp only [mass_digits,digits_moved,hf]
  exact Equiv.prod_comp p (fun i => weight (digits a i))

private theorem double_reindex {T : Type} [Fintype T] (e : Equiv.Perm T) (P : T → T → ℝ) :
    ∑ a, ∑ b, P (e a) (e b) = ∑ a, ∑ b, P a b := by
  simp_rw [Equiv.sum_comp e]
  exact Equiv.sum_comp e (fun a => ∑ b, P a b)

theorem smooth_cubic {g : Site → ℝ} (hc : CubicKernel g) : CubicKernel (smooth g) := by
  intro p s z
  let e := moved p s
  let S := signedPerm p s
  let P (a b : Offset) := mass a * mass b * g (S z + place a - place b)
  change (∑ a, ∑ b, P a b) = _
  rw [← double_reindex e P]
  unfold smooth
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  have hd : S z + S (place a) - S (place b) = S (z + place a - place b) := by
    funext i
    change ((if s i then -z (p i) else z (p i)) +
        (if s i then -place a (p i) else place a (p i)) -
        (if s i then -place b (p i) else place b (p i))) =
      (if s i then -(z (p i)+place a (p i)-place b (p i)) else _)
    cases s i <;> simp
    ring
  simp only [P,e,mass_moved,place_moved]
  change mass a * mass b * g (S z + S (place a) - S (place b)) = _
  rw [hd, hc p s]

theorem smooth_stationary_positive {g : Site → ℝ} (hg : SpatialEnvelope.StationaryPositive g) :
    SpatialEnvelope.StationaryPositive (smooth g) := by
  intro ι _ x c
  have h := hg (fun i : ι × Offset => x i.1 + place i.2) (fun i => c i.1 * mass i.2)
  apply h.trans_eq
  simp only [packet_prod_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp only [smooth,Finset.mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [show x i + place a - (x j + place b) = (x i - x j) + place a - place b by abel]
  ring

/-- Using the pair of central marks alone bounds the original point by
64 times the positively smoothed covariance. -/
theorem original_le_smooth {g : Site → ℝ} (h : ∀ z, 0 ≤ g z) (z : Site) :
    g z ≤ 64 * smooth g z := by
  let o : Offset := (1,1,1)
  let P (a b : Offset) := mass a * mass b * g (z + place a - place b)
  have hn (a b : Offset) : 0 ≤ P a b := mul_nonneg (mul_nonneg (mass_nonneg a) (mass_nonneg b)) (h _)
  have h₁ : P o o ≤ ∑ b, P o b := single_le_sum (fun b _ => hn o b) (mem_univ o)
  have h₂ : ∑ b, P o b ≤ ∑ a, ∑ b, P a b :=
    single_le_sum (fun a _ => sum_nonneg fun b _ => hn a b) (mem_univ o)
  have hm : mass o = (1/8:ℝ) := by norm_num [mass,o,weight]
  have hh := h₁.trans h₂
  change P o o ≤ smooth g z at hh
  simp only [P,hm,add_sub_cancel_right] at hh
  linarith only [hh]

theorem smooth_le_one {g : Site → ℝ} (h : ∀ z, g z ≤ 1) (z : Site) : smooth g z ≤ 1 := by
  calc
    _ ≤ ∑ a : Offset, ∑ b : Offset, mass a * mass b := by
      apply sum_le_sum; intro a _
      apply sum_le_sum; intro b _
      exact mul_le_of_le_one_right (mul_nonneg (mass_nonneg a) (mass_nonneg b)) (h _)
    _ = 1 := by simp only [← Finset.mul_sum,sum_mass,mul_one]

theorem tail_le_smoothed {g : Site → ℝ} (hn : ∀ z, 0 ≤ g z) (hb : ∀ z, g z ≤ 1) (r : ℕ) :
    SpatialEnvelope.tail g r ≤ 64 * SpatialEnvelope.tail (smooth g) r := by
  have h0 := SpatialEnvelope.tail_nonneg (smooth_le_one hb) r
  apply SpatialEnvelope.tail_le (by positivity)
  intro x hx
  exact (original_le_smooth hn x).trans (mul_le_mul_of_nonneg_left
    (SpatialEnvelope.le_tail (smooth_le_one hb) hx) (by norm_num))

private def InBox (z : Site) (r : ℤ) (y : Site) : Prop :=
  ∀ j, z j-r ≤ y j ∧ y j ≤ z j+r

private def BoxDiff (g : Site → ℝ) (z : Site) (r : ℤ) (u : Site) (b : ℝ) : Prop :=
  ∀ y, InBox z r y → |g (y+u) - g y| ≤ b

private theorem atomShift_bound (i : Fin 3) (a j : Fin 3) :
    -1 ≤ (value a • axis i) j ∧ (value a • axis i) j ≤ 1 := by
  have h := coord_bound a
  by_cases hj : j = i
  · subst j
    simpa [axis] using h
  · simp [axis, Pi.single_eq_of_ne hj]

private theorem mean_diff {T : Type} [Fintype T] (w : T → ℝ) (hw : ∀ t, 0 ≤ w t)
    (hs : ∑ t, w t = 1) (X Y : T → ℝ) {b : ℝ} (h : ∀ t, |X t-Y t| ≤ b) :
    |(∑ t, w t * X t)-(∑ t, w t * Y t)| ≤ b := by
  rw [← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  calc
    _ ≤ ∑ t, |w t * (X t-Y t)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ t, w t*b := by
      apply sum_le_sum; intro t _
      rw [abs_mul, abs_of_nonneg (hw t)]
      exact mul_le_mul_of_nonneg_left (h t) (hw t)
    _ = b := by rw [← Finset.sum_mul,hs,one_mul]

private theorem atom_boxDiff (i : Fin 3) {g : Site → ℝ} {z u : Site} {r : ℤ} {b : ℝ}
    (h : BoxDiff g z (r+1) u b) : BoxDiff (atom (axis i) g) z r u b := by
  intro y hy
  have hw (a : Fin 3) : 0 ≤ weight a := by unfold weight; split_ifs <;> norm_num
  have hs : ∑ a, weight a = 1 := by
    rw [Fin.sum_univ_three]
    norm_num [show weight 0 = 1/4 by rfl, show weight 1 = 1/2 by rfl, show weight 2 = 1/4 by rfl]
  apply mean_diff weight hw hs
  intro a
  rw [add_right_comm y u]
  apply h
  intro j
  have h₁ := hy j
  have h₂ := atomShift_bound i a j
  change z j - (r+1) ≤ y j + (value a • axis i) j ∧ y j + (value a • axis i) j ≤ z j + (r+1)
  omega

private theorem rest_boxDiff (i : Fin 3) {g : Site → ℝ} {z u : Site} {r : ℤ} {b : ℝ}
    (h : BoxDiff g z (r+2) u b) : BoxDiff (rest i g) z r u b := by
  unfold rest
  have h' : BoxDiff g z (r+1+1) u b := by rw [show r+1+1 = r+2 by omega]; exact h
  split_ifs <;> exact atom_boxDiff _ (atom_boxDiff _ h')

/-- A raw two-step coordinate estimate on the radius-four collar controls
the one-step increment of the concrete 27-site averaged covariance. -/
theorem smooth_step_le {g : Site → ℝ} (x : Site) (i : Fin 3) (b : ℝ)
    (h : ∀ y : Site, (∀ j, x j-4 ≤ y j ∧ y j ≤ x j+4) →
      |g (y + Pi.single i (2:ℤ)) - g y| ≤ b) :
    |smooth g (x + Pi.single i (1:ℤ)) - smooth g x| ≤ b / 2 := by
  let v := axis i
  have hu : v+v = Pi.single i (2:ℤ) := by
    funext j
    by_cases hji : j=i
    · subst j; simp [v,axis]
    · simp [v,axis,Pi.single_eq_of_ne hji]
  obtain ⟨f,hf,hform⟩ := smooth_coordinate_factor i g
  have hraw : BoxDiff g x (2+2) (v+v) b := by rw [hu]; exact h
  have hr := rest_boxDiff i hraw
  have hnear : BoxDiff f x 1 (v+v) b := by
    intro y hy
    rw [hform,hform]
    apply mean_diff mass mass_nonneg sum_mass
    intro a
    rw [show y+(v+v)-place a = (y-place a)+(v+v) by abel]
    apply hr
    intro j
    have h₁ := hy j
    have h₂ := place_bound a j
    change x j-2 ≤ y j-place a j ∧ y j-place a j ≤ x j+2
    omega
  have H₀ := hnear x (fun j => by omega)
  have H₁ := hnear (x-v) (by
    intro j
    have hh : -1 ≤ v j ∧ v j ≤ 1 := by
      by_cases hji : j=i
      · subst j; norm_num [v,axis]
      · simp [v,axis,Pi.single_eq_of_ne hji]
    change x j-1 ≤ x j-v j ∧ x j-v j ≤ x j+1
    omega)
  rw [show x-v+(v+v) = x+v by abel] at H₁
  rw [hf]
  change |along v f (x+v) - along v f x| ≤ b/2
  rw [along_step,abs_div,abs_of_pos (by norm_num : (0:ℝ)<4), add_assoc]
  linarith only [abs_add_le (f (x+(v+v))-f x) (f (x+v)-f (x-v)), H₀,H₁]

theorem smooth_susceptibility_pos {g : Site → ℝ} (h : ∀ z, 0 ≤ g z) (h₀ : 0 < g 0) (r : ℕ) :
    0 < susceptibility (smooth g) r := by
  have hp := original_le_smooth h 0
  have hz : (0 : Site) ∈ cube r := by simp [cube,Fintype.mem_piFinset]
  have hh : smooth g 0 ≤ susceptibility (smooth g) r :=
    Finset.single_le_sum (fun i _ => smooth_nonneg h i) hz
  linarith only [hp,h₀,hh]

/-- The physical site forms construct the full normalized delayed packet
source at every choice of scales for the explicitly smoothed correlation. -/
theorem normalizedPacketSource {g : Site → ℝ} (hg : ∀ z, |g z| ≤ 1)
    (hn : ∀ z, 0 ≤ g z) (h₀ : 0 < g 0) (hc : CubicKernel g)
    (hr : ∀ d, Packet.SiteReflectedPositive g (tip d) (reflection d)) (R : ℕ → ℕ) :
    NormalizedPacketSource (smooth g) R 1 := by
  exact ⟨fun d {_} _ c x y => delayed_gridPacket_of_site_form d g hg (hr d) c x y,
    smooth_cubic hc, fun n => smooth_susceptibility_pos hn h₀ (R n)⟩





end IsingScaling.Packet.ParitySmoothing
end
end

/-! Source 20 · MathlibProbe.IsingAnnularMass. -/
section
/-! Reflection comparisons and annular estimates for the physical free Gibbs
two-point function. The site-mirror folding retains the wall spins. -/
noncomputable section
open Finset Filter MeasureTheory
open scoped BigOperators Topology
namespace IsingScaling

theorem thermodynamic_even_axis_antitone {β : ℝ} (hβ : 0≤β) :
    Antitone (fun n : ℕ => thermodynamicTwoPoint β ![(2*(n:ℤ)),0,0]) := by
  apply antitone_nat_of_succ_le
  intro n
  have h := axis_evenPacket_completeMonotone (thermodynamicTwoPoint_stationary hβ)
    (fun _ : Unit => (1:ℝ)) (fun _ => 0) (fun _ => 0) 1 n
  simpa [Function.iterate_one, Packet.diff, evenPacket, sub_nonneg] using h

namespace BoxSiteMirror
variable {L : ℕ} (M : BoxSiteMirror L)

abbrev ClosedSite := {x : BoxSite L // 0 ≤ M.tip x}

def fold (x : BoxSite L) : M.ClosedSite :=
  if hx : 0 ≤ M.tip x then ⟨x,hx⟩ else ⟨M.refl x, by rw [M.neg]; omega⟩

lemma fold_refl (x : BoxSite L) : M.fold (M.refl x) = M.fold x := by
  apply Subtype.ext
  by_cases hx : M.tip x = 0
  · rw [M.wall x hx]
  by_cases hpos : 0 < M.tip x
  · simp [fold,M.neg,M.invol, hpos.le, not_le.mpr hpos]
  · have hneg : M.tip x < 0 := by omega
    simp [fold,M.neg,not_le.mpr hneg,hneg.le]

private def prodSign (a b : Bool) : Bool := (a == b)

private lemma value_prodSign (a b : Bool) : value (prodSign a b) = value a * value b := by
  cases a <;> cases b <;> norm_num [value, prodSign]

def flipSign (η : M.Half) (x : BoxSite L) : Bool :=
  if hx : M.tip x < 0 then η ⟨M.refl x, by rw [M.neg]; omega⟩ else true

def gaugeSpin (u : M.ClosedSite → Bool) (η : M.Half) (x : BoxSite L) : Bool :=
  prodSign (u (M.fold x)) (M.flipSign η x)

def gaugeEquiv : Spin L ≃ M.Half × (M.ClosedSite → Bool) where
  toFun σ := (fun z => prodSign (σ z) (σ (M.refl z)), fun z => σ z)
  invFun q := M.gaugeSpin q.2 q.1
  left_inv σ := by
    funext x
    by_cases hx : 0 ≤ M.tip x
    · simp [gaugeSpin,fold,flipSign,hx,not_lt.mpr hx,prodSign]
    · have hn : M.tip x < 0 := by omega
      simp only [gaugeSpin,fold,flipSign,dif_neg hx,dif_pos hn,M.invol]
      cases σ (M.refl x) <;> cases σ x <;> rfl
  right_inv q := by
    apply Prod.ext
    · funext z
      have hz := z.property
      simp only [gaugeSpin,fold,flipSign,M.neg,M.invol,dif_pos hz.le,
        dif_neg (not_lt.mpr hz.le),dif_neg (not_le.mpr (neg_lt_zero.mpr hz)),
        dif_pos (neg_lt_zero.mpr hz)]
      cases q.2 ⟨z,hz.le⟩ <;> cases q.1 z <;> rfl
    · funext z
      simp [gaugeSpin,fold,flipSign,z.property,not_lt.mpr z.property,prodSign]

private def effective (η : M.Half) (β : ℝ) (e : BoxSite L × BoxSite L) : ℝ :=
  if latticeDistance e.1 e.2 = 1 then (β/4) *
    (value (M.flipSign η e.1)*value (M.flipSign η e.2) +
      value (M.flipSign η (M.refl e.1))*value (M.flipSign η (M.refl e.2))) else 0

private lemma effective_nonneg (η : M.Half) {β : ℝ} (hβ : 0 ≤ β) (e : BoxSite L × BoxSite L) :
    0 ≤ M.effective η β e := by
  unfold effective
  split_ifs with he
  · apply mul_nonneg (by positivity)
    have aux (x y : BoxSite L) : -1 ≤ value (M.flipSign η x)*value (M.flipSign η y) := by
      cases M.flipSign η x <;> cases M.flipSign η y <;> norm_num [value]
    have hf (x : BoxSite L) (hx : 0≤M.tip x) : M.flipSign η x = true := by
      simp [flipSign,not_lt.mpr hx]
    by_cases h : 0 ≤ M.tip e.1 ∧ 0 ≤ M.tip e.2
    · rw [hf _ h.1,hf _ h.2]
      rw [show value true = (1:ℝ) by rfl]; linarith [aux (M.refl e.1) (M.refl e.2)]
    · have hxy : latticeDistance e.2 e.1 = latticeDistance e.1 e.2 := by
        unfold latticeDistance
        apply sum_congr rfl
        intro i _
        rw [show e.2.val i - e.1.val i = -(e.1.val i-e.2.val i) by omega, Int.natAbs_neg]
      have h1 := M.separated e.1 e.2
      have h2 := M.separated e.2 e.1
      rw [hxy] at h2
      have hx : 0≤M.tip (M.refl e.1) := by rw [M.neg]; omega
      have hy : 0≤M.tip (M.refl e.2) := by rw [M.neg]; omega
      rw [hf _ hx,hf _ hy]
      rw [show value true = (1:ℝ) by rfl]; linarith [aux e.1 e.2]
  · exact le_rfl

private def foldedPair (u : M.ClosedSite → Bool) (e : BoxSite L × BoxSite L) : ℝ :=
  value (u (M.fold e.1))*value (u (M.fold e.2))

private theorem gaugeWeight (u : M.ClosedSite → Bool) (η : M.Half) (β : ℝ) :
    gibbsWeight β L (M.gaugeSpin u η) =
      Real.exp (∑ e : BoxSite L × BoxSite L, M.effective η β e * M.foldedPair u e) := by
  let a (x y : BoxSite L) := if latticeDistance x y = 1 then
    value (M.gaugeSpin u η x)*value (M.gaugeSpin u η y) else 0
  have hsum : (∑ x, ∑ y, a (M.refl x) (M.refl y)) = ∑ x, ∑ y, a x y := by
    simp_rw [fun x => Equiv.sum_comp M.refl (a (M.refl x))]
    exact Equiv.sum_comp M.refl (fun x => ∑ y, a x y)
  have he (x y : BoxSite L) :
      M.effective η β (x,y)*M.foldedPair u (x,y) = (β/4)*(a x y + a (M.refl x) (M.refl y)) := by
    dsimp [effective,foldedPair,a,gaugeSpin]
    simp only [M.dist,M.fold_refl,value_prodSign]
    split_ifs <;> ring
  unfold gibbsWeight interaction
  congr 1
  rw [Fintype.sum_prod_type]
  simp_rw [he, ← Finset.mul_sum, Finset.sum_add_distrib]
  rw [hsum]
  change β*((∑ x, ∑ y, a x y)/2) = β/4 * _
  ring

/-- Same-side Gibbs correlation dominates its reflected endpoint. Both spins
can lie on the wall. The statement is for an actual free cubic Gibbs law. -/
theorem same_side_pair_ge {β : ℝ} (hβ : 0≤β) (x y : BoxSite L)
    (hx : 0≤M.tip x) (hy : 0≤M.tip y) :
    boxCorrelation β L x (M.refl y) ≤ boxCorrelation β L x y := by
  classical
  let H (σ : Spin L) := gibbsWeight β L σ * value (σ x) * (value (σ y)-value (σ (M.refl y)))
  have hH : 0 ≤ ∑ σ : Spin L, H σ := by
    rw [← Equiv.sum_comp M.gaugeEquiv.symm H, Fintype.sum_prod_type]
    apply Finset.sum_nonneg
    intro η _
    let d := 1-value (M.flipSign η (M.refl y))
    have hd : 0 ≤ d := by
      dsimp only [d]; cases M.flipSign η (M.refl y) <;> norm_num [value]
    have hpos (u : M.ClosedSite → Bool) (z : BoxSite L) (hz : 0≤M.tip z) :
        value (M.gaugeSpin u η z) = value (u (M.fold z)) := by
      simp [gaugeSpin, flipSign, not_lt.mpr hz, prodSign]
    have hterm (u : M.ClosedSite → Bool) : H (M.gaugeEquiv.symm (η,u)) =
        d*((value (u (M.fold x))*value (u (M.fold y))) *
          Real.exp (∑ e : BoxSite L × BoxSite L, M.effective η β e * M.foldedPair u e)) := by
      change H (M.gaugeSpin u η) = _
      dsimp only [H]
      rw [M.gaugeWeight,hpos u x hx,hpos u y hy]
      simp only [gaugeSpin,value_prodSign,M.fold_refl,d]
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    exact mul_nonneg hd (finite_pair_bond_sum_nonneg Finset.univ
      (fun e : BoxSite L × BoxSite L => (M.fold e.1,M.fold e.2)) (M.effective η β)
      (M.effective_nonneg η hβ) (M.fold x) (M.fold y))
  apply div_le_div_of_nonneg_right _ (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
  apply sub_nonneg.mp
  rw [← Finset.sum_sub_distrib]
  apply hH.trans_eq
  apply Finset.sum_congr rfl
  intro σ _
  dsimp [H]
  ring

end BoxSiteMirror

private lemma eventually_in_cube (x : Site) : ∀ᶠ L : ℕ in atTop, x ∈ cube L := by
  filter_upwards [eventually_ge_atTop (∑ j, (x j).natAbs)] with L hL
  simp only [cube, Fintype.mem_piFinset, Finset.mem_Icc]
  intro i
  have hi : (x i).natAbs ≤ ∑ j, (x j).natAbs :=
    Finset.single_le_sum (f := fun j => (x j).natAbs) (fun j _ => Nat.zero_le _) (mem_univ i)
  omega

theorem IsFreePairLimit.same_side_pair_ge {β G} (hG : IsFreePairLimit β G) (hβ : 0≤β)
    (t : Site → ℤ) (r : Site → Site) (M : ∀ L, BoxSiteMirror L)
    (ht : ∀ L (z : BoxSite L), (M L).tip z = t z)
    (hr : ∀ L (z : BoxSite L), ((M L).refl z).val = r z)
    (x y : Site) (hx : 0≤t x) (hy : 0≤t y) : G x (r y) ≤ G x y := by
  apply le_of_tendsto_of_tendsto (hG _ _) (hG _ _)
  filter_upwards [eventually_in_cube x, eventually_in_cube y] with L hL hL'
  let X : BoxSite L := ⟨x,hL⟩
  let Y : BoxSite L := ⟨y,hL'⟩
  have hX : 0≤(M L).tip X := (ht _ _).symm ▸ hx
  have hY : 0≤(M L).tip Y := (ht _ _).symm ▸ hy
  simpa only [boxCorrelation_eq_freePair,hr,X,Y] using (M L).same_side_pair_ge hβ X Y hX hY

private lemma swap01_vec (x y z : ℤ) :
    signedPerm (Equiv.swap 0 1) (fun _ => false) ![x,y,z] = ![y,x,z] := by
  funext i
  fin_cases i <;> rfl

private lemma swap12_vec (x y z : ℤ) :
    signedPerm (Equiv.swap 1 2) (fun _ => false) ![x,y,z] = ![x,z,y] := by
  funext i
  fin_cases i <;> rfl

private lemma axis_refl_vec (x y z : ℤ) :
    signedPerm (Equiv.refl _) (fun i => decide (i=0)) ![x,y,z] = ![-x,y,z] := by
  funext i
  fin_cases i <;> rfl

private lemma vec_sub (a b c d e f : ℤ) :
    (![a,b,c]:Site)-![d,e,f] = ![a-d,b-e,c-f] := by
  funext i; fin_cases i <;> rfl

/-- Folding a nonnegative pair of horizontal displacements toward a single
axis only decreases the true free-limit two-point function. -/
theorem IsFreeTwoPoint.diagonal_fold {β g} (hg : IsFreeTwoPoint β g) (hβ : 0≤β)
    {a b : ℤ} (ha : 0≤a) (hb : 0≤b) (c : ℤ) :
    g ![a+b,0,c] ≤ g ![a,b,c] := by
  have h := (hg.stationary_pair_limit hβ).same_side_pair_ge hβ
    (fun v => v 0-v 1) (signedPerm (Equiv.swap 0 1) (fun _ => false))
    diagonalSiteMirror (fun _ _ => rfl) (fun _ _ => rfl)
    ![a,0,0] ![0,-b,-c] (by simpa using ha) (by simpa using hb)
  change g (![a,0,0] - _) ≤ g (![a,0,0] - ![0,-b,-c]) at h
  simpa only [swap01_vec,vec_sub,zero_sub,sub_zero,sub_neg_eq_add,neg_neg,zero_add] using h

/-- The axis comparison two steps at a time includes both parity classes. -/
theorem IsFreeTwoPoint.axis_extend {β g} (hg : IsFreeTwoPoint β g) (hβ : 0≤β)
    {l m : ℤ} (hl : 0≤l) (hm : 0≤m) : g ![l+2*m,0,0] ≤ g ![l,0,0] := by
  have h := (hg.stationary_pair_limit hβ).same_side_pair_ge hβ
    (fun v => v 0) (signedPerm (Equiv.refl _) (fun i => decide (i=0)))
    axisSiteMirror (fun _ _ => rfl) (fun _ _ => rfl)
    ![l+m,0,0] ![m,0,0] (by simpa using add_nonneg hl hm) hm
  change g (![l+m,0,0] - _) ≤ g (![l+m,0,0] - ![m,0,0]) at h
  simpa only [axis_refl_vec,vec_sub,sub_neg_eq_add,sub_self,add_sub_cancel_right,
    show l+m+m=l+2*m by ring] using h

/-- Manhattan axial lower envelope in a positive octant. -/
theorem IsFreeTwoPoint.axis_lower_envelope {β g} (hg : IsFreeTwoPoint β g) (hβ : 0≤β)
    {a b c : ℤ} (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) :
    g ![a+b+c,0,0] ≤ g ![a,b,c] := by
  have hs : g ![a+b,c,0] = g ![a+b,0,c] := by
    simpa only [swap12_vec] using freeLimit_signedPerm hg (Equiv.swap 1 2)
      (fun _ => false) ![a+b,0,c]
  exact ((hg.diagonal_fold hβ (add_nonneg ha hb) hc 0).trans_eq hs).trans (hg.diagonal_fold hβ ha hb c)

/-- Count an octant sublattice with the prescribed parity. All its
correlations dominate the axial value, by two site folds and the axial
same-parity comparison. -/
theorem IsFreeTwoPoint.axial_mass_count {β g} (hg : IsFreeTwoPoint β g) (hβ : 0≤β)
    (m k R : ℕ) (hk : 6*m+1≤k) (hR : 2*m+1≤R) :
    ((m+1:ℕ):ℝ)^3 * g ![(k:ℤ),0,0] ≤ susceptibility g R := by
  classical
  let I := Fin 3 → Fin (m+1)
  let z (i : I) (j : Fin 3) : ℤ :=
    2*((i j).val:ℤ) + (if j=0 then ((k%2:ℕ):ℤ) else 0)
  let e : I ↪ Site := ⟨z, by
    intro i i' hz
    funext j
    apply Fin.ext
    have h := congrFun hz j
    dsimp only [z] at h
    omega⟩
  have hem (i : I) : e i ∈ cube R := by
    simp only [cube,Fintype.mem_piFinset,Finset.mem_Icc]
    intro j
    have hi := (i j).isLt
    change -(R:ℤ) ≤ z i j ∧ z i j ≤ (R:ℤ)
    dsimp only [z]
    split_ifs <;> omega
  have hh (i : I) : g ![(k:ℤ),0,0] ≤ g (e i) := by
    have ha := (i 0).isLt
    have hb := (i 1).isLt
    have hc := (i 2).isLt
    let d : ℤ := (k/2:ℕ) - ((i 0).val:ℤ) - ((i 1).val:ℤ) - ((i 2).val:ℤ)
    have hd : 0≤d := by dsimp [d]; omega
    have hz (j : Fin 3) : 0 ≤ z i j := by dsimp [z]; split_ifs <;> omega
    have hz' : e i = ![z i 0,z i 1,z i 2] := by funext j; fin_cases j <;> rfl
    have H := hg.axis_extend hβ (add_nonneg (add_nonneg (hz 0) (hz 1)) (hz 2)) hd
    have hsum : z i 0 + z i 1 + z i 2 + 2*d = (k:ℤ) := by simp [z,d]; omega
    rw [hsum] at H
    rw [hz']
    exact H.trans (hg.axis_lower_envelope hβ (hz 0) (hz 1) (hz 2))
  have hpos := (hg.positive_cube_mass hβ).1
  calc _ = ∑ _i : I, g ![(k:ℤ),0,0] := by simp [I, nsmul_eq_mul]
       _ ≤ ∑ i : I, g (e i) := Finset.sum_le_sum fun i _ => hh i
       _ = ∑ x ∈ Finset.univ.map e, g x := by simp
       _ ≤ susceptibility g R := Finset.sum_le_sum_of_subset_of_nonneg
           (fun x hx => by obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx; exact hem i)
           (fun x _ _ => hpos x)

/-- Actual all-scale cube estimate with a universal numerical constant. -/
theorem IsFreeTwoPoint.axial_susceptibility_density {β g} (hg : IsFreeTwoPoint β g) (hβ : 0≤β)
    (k R : ℕ) (hk : 0<k) (hR : 0<R) :
    ((min k R:ℕ):ℝ)^3 * g ![(k:ℤ),0,0] ≤ 216 * susceptibility g R := by
  let s := min k R
  let m := (s-1)/6
  have hs : 0<s := lt_min hk hR
  have hsk : s≤k := min_le_left _ _
  have hsR : s≤R := min_le_right _ _
  have hm : s≤6*(m+1) := by dsimp [m]; omega
  have hm' : (s:ℝ) ≤ 6*((m+1:ℕ):ℝ) := by exact_mod_cast hm
  have HC := hg.axial_mass_count hβ m k R (by dsimp [m]; omega) (by dsimp [m]; omega)
  have hgp := (hg.positive_cube_mass hβ).1 ![(k:ℤ),0,0]
  calc _ ≤ (6*((m+1:ℕ):ℝ))^3 * g ![(k:ℤ),0,0] :=
         mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hm' _) hgp
       _ = 216 * (((m+1:ℕ):ℝ)^3 * g ![(k:ℤ),0,0]) := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_left HC (by norm_num)

private lemma tangential_sign_vec (x y z : ℤ) :
    signedPerm (Equiv.refl _) (fun i => decide (i≠0)) ![x,y,z] = ![x,-y,-z] := by
  funext i; fin_cases i <;> rfl

/-- A two-site reflected packet bounds a general transverse displacement
by the arithmetic mean of the two axial self-correlations. -/
theorem IsFreeTwoPoint.axis_packet_upper {β g} (hg : IsFreeTwoPoint β g) (hβ : 0≤β)
    {l n : ℤ} (hl : 0≤l) (hn : 0≤n) (b c : ℤ) :
    2*g ![l+n,b,c] ≤ g ![2*l,0,0] + g ![2*n,0,0] := by
  let X : Fin 2 → Site := ![![l,b,c], ![n,0,0]]
  let C : Fin 2 → ℝ := ![1,-1]
  have H := (hg.stationary_pair_limit hβ).axis_reflected_positive X
    (fun i => by fin_cases i; exact hl; exact hn) C
  change 0 ≤ ∑ i, ∑ j, C i*C j * g (X i - signedPerm _ _ (X j)) at H
  have hsign : g ![n+l,-b,-c] = g ![l+n,b,c] := by
    rw [add_comm n l]
    simpa only [tangential_sign_vec] using freeLimit_signedPerm hg (Equiv.refl _)
      (fun i => decide (i≠0)) ![l+n,b,c]
  simp only [Fin.sum_univ_two, C,X, Matrix.cons_val_zero, Matrix.cons_val_one,
    axis_refl_vec,vec_sub,sub_neg_eq_add,sub_zero,zero_sub,sub_self,
    ← two_mul,hsign,one_mul,neg_mul,mul_neg,neg_neg] at H
  linarith

/-- Uniform macroscopic point bound in each coordinate chart of the cube.
The two signed-permutation parameters range over all choices of axial
coordinate and its orientation. -/
theorem IsFreeTwoPoint.site_susceptibility_density {β g} (hg : IsFreeTwoPoint β g) (hβ : 0≤β)
    (k R : ℕ) (hk : 2≤k) (hR : 0<R) (b c : ℤ)
    (p : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) :
    ((min k R:ℕ):ℝ)^3 * g (signedPerm p s ![(k:ℤ),b,c]) ≤ 1728 * susceptibility g R := by
  rw [freeLimit_signedPerm hg]
  let n : ℕ := k/2
  let d : ℕ := k%2
  have hkn : (n:ℤ)+(n+d)=k := by dsimp [n,d]; omega
  have hh := hg.axis_packet_upper hβ (show 0≤(n:ℤ) by positivity) (show 0≤(n:ℤ)+d by positivity) b c
  have hmore := hg.axis_extend hβ (show 0≤2*(n:ℤ) by positivity) (show 0≤(d:ℤ) by positivity)
  rw [← show 2*((n:ℤ)+d)=2*n+2*d by ring] at hmore
  rw [hkn] at hh
  have hle : g ![(k:ℤ),b,c] ≤ g ![2*(n:ℤ),0,0] := by linarith
  have hn : 0<2*n := by dsimp [n]; omega
  have hmin : min k R ≤ 2*min (2*n) R := by dsimp [n]; omega
  have hmin' : ((min k R:ℕ):ℝ) ≤ 2*((min (2*n) R:ℕ):ℝ) := by exact_mod_cast hmin
  have hax := hg.axial_susceptibility_density hβ (2*n) R hn hR
  push_cast at hax
  have hgp := (hg.positive_cube_mass hβ).1 ![(k:ℤ),b,c]
  calc _ ≤ (2*((min (2*n) R:ℕ):ℝ))^3 * g ![2*(n:ℤ),0,0] :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) hmin' _) hle hgp (by positivity)
       _ = 8 * (((min (2*n) R:ℕ):ℝ)^3 * g ![2*(n:ℤ),0,0]) := by ring
       _ ≤ _ := by push_cast; linarith

end IsingScaling
end
end

/-! Source 21 · MathlibProbe.IsingSpatialPacketDifferences. -/
section
/-! Source estimates for the actual free thermodynamic two-point law.
The normal increment is two lattice layers, so different lattice parity
classes are kept explicit. -/
noncomputable section
open Finset Filter MeasureTheory
open scoped BigOperators
namespace IsingScaling
namespace Packet

private lemma decreasing_iter {a : ℕ → ℝ}
    (h : ∀ j n, 0 ≤ (diff^[j]) a n) (j : ℕ) : Antitone ((diff^[j]) a) := by
  apply antitone_nat_of_succ_le
  intro n
  have H := h (j+1) n
  rwa [Function.iterate_succ_apply', diff, sub_nonneg] at H

private lemma sum_diff (a : ℕ → ℝ) (n k : ℕ) :
    ∑ t ∈ Finset.range k, diff a (n+t) = a n - a (n+k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; dsimp only [diff]; rw [← Nat.add_assoc]; ring

/-- All-order scalar smoothing, proved just from finite differences. -/
theorem decay_complete {a : ℕ → ℝ} (h : ∀ j n, 0 ≤ (diff^[j]) a n)
    (j k n : ℕ) (hn : (j+1)*k ≤ n) :
    ((k+1:ℕ):ℝ)^j * (diff^[j]) a n ≤ a k := by
  have hrec (i m : ℕ) :
      ((k+1:ℕ):ℝ) * (diff^[i+1]) a (m+k) ≤ (diff^[i]) a m := by
    let b := (diff^[i]) a
    have H : ∀ t ∈ Finset.range (k+1), (diff^[i+1]) a (m+k) ≤ diff b (m+t) :=
      fun t ht => by
        have H := decreasing_iter h (i+1) (Nat.add_le_add_left (show t≤k by simpa using ht) m)
        simpa only [Function.iterate_succ_apply'] using H
    have H' := Finset.sum_le_sum H
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, sum_diff] at H'
    exact H'.trans (sub_le_self _ (h i _))
  have hmid (b : ℕ) : ((k+1:ℕ):ℝ)^b * (diff^[b]) a ((b+1)*k) ≤ a k := by
    induction b with
    | zero => simp
    | succ b ih =>
      rw [pow_succ, Nat.succ_mul (b+1), mul_assoc]
      exact (mul_le_mul_of_nonneg_left (hrec b ((b+1)*k)) (by positivity)).trans ih
  exact (mul_le_mul_of_nonneg_left (decreasing_iter h j hn) (by positivity)).trans (hmid j)

private lemma linear_three (j : ℕ) (a b c : ℝ) (f g h : ℕ → ℝ) :
    (diff^[j]) (fun n => a*f n + b*g n + c*h n) =
      fun n => a*(diff^[j]) f n+b*(diff^[j]) g n+c*(diff^[j]) h n := by
  induction j with
  | zero => rfl
  | succ j ih =>
    funext n
    simp only [Function.iterate_succ_apply',ih,diff]
    ring

end Packet

namespace NormalDifference

def tip : PacketNormal → Site → ℤ
  | .axis,z => z 0
  | .faceDiagonal,z => z 0-z 1

def refl : PacketNormal → Site → Site
  | .axis,z => ![-z 0,z 1,z 2]
  | .faceDiagonal,z => ![z 1,z 0,z 2]

def step : PacketNormal → ℤ → Site
  | .axis,n => ![n,0,0]
  | .faceDiagonal,n => ![n,-n,0]

def mirror (d : PacketNormal) (L : ℕ) : BoxSiteMirror L :=
  match d with
  | .axis => axisSiteMirror L
  | .faceDiagonal => diagonalSiteMirror L

private theorem mirror_tip (d : PacketNormal) (L) (x : BoxSite L) : (mirror d L).tip x = tip d x := by
  cases d <;> rfl

private theorem mirror_refl (d : PacketNormal) (L) (x : BoxSite L) :
    ((mirror d L).refl x).val = refl d x := by
  ext i
  cases d <;> fin_cases i <;> rfl

def kernel (d : PacketNormal) (g : Site → ℝ) (w z : Site) (m : ℕ) : ℝ :=
  g (step d (m:ℤ)+w-refl d z)

private lemma shifted_tip (d : PacketNormal) {z : Site} (hz : 0≤tip d z) (n : ℕ) :
    0≤tip d (step d n+z) := by
  cases d <;> simp [tip,step] at * <;> omega

private lemma shifted_displacement (d : PacketNormal) (w z : Site) (p q : ℕ) :
    (step d p + w) - refl d (step d q + z) = step d ((p+q:ℕ):ℤ)+w-refl d z := by
  ext i
  cases d <;> fin_cases i <;> simp [step,refl] <;> ring

private lemma kernel_symm {β g} (hg : IsFreeTwoPoint β g) (d : PacketNormal) (w z : Site) (m : ℕ) :
    kernel d g w z m = kernel d g z w m := by
  cases d with
  | axis =>
    let S := signedPerm (Equiv.refl _) (fun i => decide (i≠0))
    have hs : S (step .axis m + w - refl .axis z) = step .axis m + z - refl .axis w := by
      have hh (v : Site) : S v = ![v 0,-v 1,-v 2] := by ext i; fin_cases i <;> rfl
      rw [hh]; ext i; fin_cases i <;> (simp [step,refl,Matrix.vecHead,Matrix.vecTail]; try ring)
    exact (freeLimit_signedPerm hg _ _ _).symm.trans (congrArg g hs)
  | faceDiagonal =>
    let S := signedPerm (Equiv.swap 0 1) (fun _ => true)
    have hs : S (step .faceDiagonal m + w - refl .faceDiagonal z) =
        step .faceDiagonal m + z - refl .faceDiagonal w := by
      have hh (v : Site) : S v = ![-v 1,-v 0,-v 2] := by ext i; fin_cases i <;> rfl
      rw [hh]; ext i; fin_cases i <;> (simp [step,refl,Matrix.vecHead,Matrix.vecTail]; try ring)
    exact (freeLimit_signedPerm hg _ _ _).symm.trans (congrArg g hs)

private theorem packet_positive {β g} (hg : IsFreeTwoPoint β g) (hβ : 0≤β)
    (d : PacketNormal) {ι : Type} [Fintype ι] (Z : ι → Site) (hZ : ∀ i, 0≤tip d (Z i))
    (c : ι → ℝ) (j n : ℕ) :
    0 ≤ (Packet.diff^[j]) (evenPacket c (fun m i k => kernel d g (Z i) (Z k) m)) n := by
  apply (hg.stationary_pair_limit hβ).completeMonotone_evenPacket (tip d) (refl d) (mirror d)
    (mirror_tip d) (mirror_refl d) (fun n i => step d n + Z i) (fun n i => shifted_tip d (hZ i) n)
  intro p q i k
  rw [shifted_displacement]; rfl

/-- Polarization of the actual complete-monotone packets, including noncoplanar
end labels. These offsets contain both parity choices of the normal layer. -/
theorem polarized_decay {β g} (hg : IsFreeTwoPoint β g) (hβ : 0≤β)
    (d : PacketNormal) (w z : Site) (hw : 0≤tip d w) (hz : 0≤tip d z)
    (j k n : ℕ) (hn : (j+1)*k≤n) :
    2*((k+1:ℕ):ℝ)^j * |(Packet.diff^[j]) (fun n => kernel d g w z (2*n)) n| ≤
      kernel d g w w (2*k)+kernel d g z z (2*k) := by
  let A (m : ℕ) := kernel d g w w (2*m)
  let B (m : ℕ) := kernel d g z z (2*m)
  let F (m : ℕ) := kernel d g w z (2*m)
  let Z : Fin 2 → Site := ![w,z]
  have hp (v : ℝ) (i m : ℕ) : 0 ≤ (Packet.diff^[i])
      (fun l => (1:ℝ)*A l + (v*v)*B l + (2*v)*F l) m := by
    let C : Fin 2 → ℝ := ![1,v]
    have hpos := packet_positive hg hβ d Z (fun a => by fin_cases a; exact hw; exact hz) C i m
    have hid : evenPacket C (fun m a b => kernel d g (Z a) (Z b) m) =
        fun l => (1:ℝ)*A l + (v*v)*B l + (2*v)*F l := by
      funext l
      simp only [evenPacket,Fin.sum_univ_two,Z,C,Matrix.cons_val_zero,Matrix.cons_val_one,A,B,F]
      rw [kernel_symm hg d z w (2*l)]; ring
    rwa [hid] at hpos
  have ha : ∀ i m, 0≤(Packet.diff^[i]) A m := by
    intro i m
    have hh := hp 0 i m
    simpa only [zero_mul,mul_zero,zero_add,add_zero,one_mul] using hh
  have hb : ∀ i m, 0≤(Packet.diff^[i]) B m := by
    intro i m
    have hh := packet_positive hg hβ d (fun _ : Unit => z) (fun _ => hz) (fun _ => 1) i m
    have he : evenPacket (fun _: Unit => (1:ℝ)) (fun m _ _ => kernel d g z z m) = B := by
      funext l; simp [evenPacket,B]
    rwa [he] at hh
  have hu := hp 1 j n
  have hl := hp (-1) j n
  rw [Packet.linear_three] at hu hl
  have hbound : 2*|(Packet.diff^[j]) F n| ≤ (Packet.diff^[j]) A n + (Packet.diff^[j]) B n := by
    rcases le_total 0 ((Packet.diff^[j]) F n) with h | h
    · rw [abs_of_nonneg h]; linarith
    · rw [abs_of_nonpos h]; linarith
  have ht := mul_le_mul_of_nonneg_left hbound (show 0≤((k+1:ℕ):ℝ)^j by positivity)
  have ha' := Packet.decay_complete ha j k n hn
  have hb' := Packet.decay_complete hb j k n hn
  change 2*((k+1:ℕ):ℝ)^j * |(Packet.diff^[j]) F n| ≤ A k+B k
  nlinarith only [ht,ha',hb']

private lemma self_susceptibility {β g} (hg : IsFreeTwoPoint β g) (hβ : 0≤β)
    (d : PacketNormal) (z : Site) (hz : 0≤tip d z) (k R : ℕ) (hk : 0<k) (hR : 0<R) :
    ((min (2*k) R:ℕ):ℝ)^3 * kernel d g z z (2*k) ≤ 1728*susceptibility g R := by
  let v : Site := step d (2*k:ℕ) + z - refl d z
  have hv : ((2*k:ℕ):ℤ) ≤ v 0 := by cases d <;> simp [v,step,refl,tip,Matrix.vecHead,Matrix.vecTail] at * <;> omega
  let K := (v 0).toNat
  have hK : 2*k ≤ K := by dsimp [K]; omega
  have heq : signedPerm (Equiv.refl _) (fun _ => false) ![(K:ℤ), v 1, v 2] = v := by
    ext i
    fin_cases i
    · change (K:ℤ)=v 0; dsimp [K]; omega
    · rfl
    · rfl
  have H := hg.site_susceptibility_density hβ K R (by omega) hR (v 1) (v 2)
    (Equiv.refl _) (fun _ => false)
  rw [heq] at H
  have hmin : ((min (2*k) R:ℕ):ℝ) ≤ ((min K R:ℕ):ℝ) := by exact_mod_cast min_le_min_right R hK
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hmin 3)
    ((hg.positive_cube_mass hβ).1 v)).trans H

/-- Actual susceptibility-normalized spatial difference estimate, at every
order, in each coordinate or face-diagonal positive-time packet chart. -/
theorem susceptibility_difference {β g} (hg : IsFreeTwoPoint β g) (hβ : 0≤β)
    (d : PacketNormal) (w z : Site) (hw : 0≤tip d w) (hz : 0≤tip d z)
    (j k n R : ℕ) (hk : 0<k) (hR : 0<R) (hn : (j+1)*k≤n) :
    ((min (2*k) R : ℕ):ℝ)^3 * ((k+1:ℕ):ℝ)^j *
      |(Packet.diff^[j]) (fun m => kernel d g w z (2*m)) n| ≤ 1728*susceptibility g R := by
  have H := polarized_decay hg hβ d w z hw hz j k n hn
  have H' := mul_le_mul_of_nonneg_left H (show 0≤((min (2*k) R:ℕ):ℝ)^3 by positivity)
  have h1 := self_susceptibility hg hβ d w hw k R hk hR
  have h2 := self_susceptibility hg hβ d z hz k R hk hR
  nlinarith only [H',h1,h2]

end NormalDifference
end IsingScaling
end
end

/-! Source 22 · MathlibProbe.IsingSpatialFiniteStencil. -/
section
/-! Off-plane reflected sites allow both parities of each displacement.
A signed two-site stencil and its two diagonal terms are evaluated in the
same kernel. Taking the tail supremum only after controlling those diagonal
terms keeps the envelope needed for the translated-block bootstrap. -/
noncomputable section
open Finset Filter
open scoped BigOperators
namespace IsingScaling.GeneralizedNormalDifference
open NormalDifference
private lemma linear_three (j : ℕ) (a b c : ℝ) (f g h : ℕ → ℝ) :
    (Packet.diff^[j]) (fun n => a*f n + b*g n + c*h n) =
      fun n => a*(Packet.diff^[j]) f n+b*(Packet.diff^[j]) g n+c*(Packet.diff^[j]) h n := by
  induction j with
  | zero => rfl
  | succ j ih =>
    funext n
    simp only [Function.iterate_succ_apply',ih,Packet.diff]
    ring
private lemma shifted_tip (d : PacketNormal) {z : Site} (hz : 0≤tip d z) (n : ℕ) :
    0≤tip d (step d n+z) := by
  cases d <;> simp [tip,step] at * <;> omega

private lemma shifted_displacement (d : PacketNormal) (w z : Site) (p q : ℕ) :
    (step d p + w) - refl d (step d q + z) = step d ((p+q:ℕ):ℤ)+w-refl d z := by
  ext i
  cases d <;> fin_cases i <;> simp [step,NormalDifference.refl] <;> ring

private lemma kernel_symm {g : Site → ℝ} (hcub : Packet.CubicKernel g) (d : PacketNormal) (w z : Site) (m : ℕ) :
    kernel d g w z m = kernel d g z w m := by
  cases d with
  | axis =>
    let S := signedPerm (Equiv.refl _) (fun i => decide (i≠0))
    have hs : S (step .axis m + w - refl .axis z) = step .axis m + z - refl .axis w := by
      have hh (v : Site) : S v = ![v 0,-v 1,-v 2] := by ext i; fin_cases i <;> rfl
      rw [hh]; ext i; fin_cases i <;> (simp [step,NormalDifference.refl,Matrix.vecHead,Matrix.vecTail]; try ring)
    exact (hcub _ _ _).symm.trans (congrArg g hs)
  | faceDiagonal =>
    let S := signedPerm (Equiv.swap 0 1) (fun _ => true)
    have hs : S (step .faceDiagonal m + w - refl .faceDiagonal z) =
        step .faceDiagonal m + z - refl .faceDiagonal w := by
      have hh (v : Site) : S v = ![-v 1,-v 0,-v 2] := by ext i; fin_cases i <;> rfl
      rw [hh]; ext i; fin_cases i <;> (simp [step,NormalDifference.refl,Matrix.vecHead,Matrix.vecTail]; try ring)
    exact (hcub _ _ _).symm.trans (congrArg g hs)

/-- Complete monotonicity of every signed stencil of finitely many closed-half-space sites. -/
theorem packet_positive {g : Site → ℝ} (hbound : ∀ x, |g x| ≤ 1)
    (d : PacketNormal) (form : Packet.SiteReflectedPositive g (tip d) (refl d)) {ι : Type} [Fintype ι] (Z : ι → Site) (hZ : ∀ i, 0≤tip d (Z i))
    (c : ι → ℝ) (j n : ℕ) :
    0 ≤ (Packet.diff^[j]) (evenPacket c (fun m i k => kernel d g (Z i) (Z k) m)) n := by
  apply Packet.completeMonotone_of_site_reflection hbound (tip d) (refl d) form
    (fun n i => step d n + Z i) (fun n i => shifted_tip d (hZ i) n)
  intro p q i k
  rw [shifted_displacement]
  rfl

/-- Polarization of the actual complete-monotone packets, including noncoplanar
end labels. These offsets contain both parity choices of the normal layer. -/
theorem polarized_decay_of_site_form {g : Site → ℝ} (hbound : ∀ x, |g x| ≤ 1)
    (hcub : Packet.CubicKernel g)
    (d : PacketNormal) (form : Packet.SiteReflectedPositive g (tip d) (refl d))
    (w z : Site) (hw : 0≤tip d w) (hz : 0≤tip d z)
    (j k n : ℕ) (hn : (j+1)*k≤n) :
    2*((k+1:ℕ):ℝ)^j * |(Packet.diff^[j]) (fun n => kernel d g w z (2*n)) n| ≤
      kernel d g w w (2*k)+kernel d g z z (2*k) := by
  let A (m : ℕ) := kernel d g w w (2*m)
  let B (m : ℕ) := kernel d g z z (2*m)
  let F (m : ℕ) := kernel d g w z (2*m)
  let Z : Fin 2 → Site := ![w,z]
  have hp (v : ℝ) (i m : ℕ) : 0 ≤ (Packet.diff^[i])
      (fun l => (1:ℝ)*A l + (v*v)*B l + (2*v)*F l) m := by
    let C : Fin 2 → ℝ := ![1,v]
    have hpos := packet_positive hbound d form Z (fun a => by fin_cases a; exact hw; exact hz) C i m
    have hid : evenPacket C (fun m a b => kernel d g (Z a) (Z b) m) =
        fun l => (1:ℝ)*A l + (v*v)*B l + (2*v)*F l := by
      funext l
      simp only [evenPacket,Fin.sum_univ_two,Z,C,Matrix.cons_val_zero,Matrix.cons_val_one,A,B,F]
      rw [kernel_symm hcub d z w (2*l)]; ring
    rwa [hid] at hpos
  have ha : ∀ i m, 0≤(Packet.diff^[i]) A m := by
    intro i m
    have hh := hp 0 i m
    simpa only [zero_mul,mul_zero,zero_add,add_zero,one_mul] using hh
  have hb : ∀ i m, 0≤(Packet.diff^[i]) B m := by
    intro i m
    have hh := packet_positive hbound d form (fun _ : Unit => z) (fun _ => hz) (fun _ => 1) i m
    have he : evenPacket (fun _: Unit => (1:ℝ)) (fun m _ _ => kernel d g z z m) = B := by
      funext l; simp [evenPacket,B]
    rwa [he] at hh
  have hu := hp 1 j n
  have hl := hp (-1) j n
  rw [linear_three] at hu hl
  have hbound : 2*|(Packet.diff^[j]) F n| ≤ (Packet.diff^[j]) A n + (Packet.diff^[j]) B n := by
    rcases le_total 0 ((Packet.diff^[j]) F n) with h | h
    · rw [abs_of_nonneg h]; linarith
    · rw [abs_of_nonpos h]; linarith
  have ht := mul_le_mul_of_nonneg_left hbound (show 0≤((k+1:ℕ):ℝ)^j by positivity)
  have ha' := Packet.decay_complete ha j k n hn
  have hb' := Packet.decay_complete hb j k n hn
  change 2*((k+1:ℕ):ℝ)^j * |(Packet.diff^[j]) F n| ≤ A k+B k
  nlinarith only [ht,ha',hb']

private theorem self_le_tail {g : Site → ℝ} (hbound : ∀ x, |g x| ≤ 1)
    (d : PacketNormal) (z : Site) (hz : 0 ≤ tip d z) (k : ℕ) :
    kernel d g z z (2*k) ≤ SpatialEnvelope.tail g (2*k) := by
  let v : Site := step d (2*k:ℕ) + z - refl d z
  have hv : ((2*k:ℕ):ℤ) ≤ v 0 := by
    cases d <;> simp [v,step,NormalDifference.refl,tip,Matrix.vecHead,Matrix.vecTail] at * <;> omega
  exact SpatialEnvelope.le_tail (fun x => (le_abs_self _).trans (hbound x))
    (x:=v) ⟨0, by omega⟩

/-- Relative to the actual lattice tail at radius 2k, for all orders and
all half-space source offsets, including either parity of the chart. -/
theorem tail_difference_of_site_form {g : Site → ℝ} (hbound : ∀ x, |g x| ≤ 1)
    (hcub : Packet.CubicKernel g) (d : PacketNormal)
    (form : Packet.SiteReflectedPositive g (tip d) (refl d)) (w z : Site)
    (hw : 0 ≤ tip d w) (hz : 0 ≤ tip d z)
    (j k n : ℕ) (hn : (j+1)*k ≤ n) :
    ((k+1:ℕ):ℝ)^j *
      |(Packet.diff^[j]) (fun m => kernel d g w z (2*m)) n| ≤ SpatialEnvelope.tail g (2*k) := by
  have H := polarized_decay_of_site_form hbound hcub d form w z hw hz j k n hn
  have W := self_le_tail hbound d w hw k
  have Z := self_le_tail hbound d z hz k
  linarith only [H,W,Z]



/-- Difference through `ℓ` even-layer time indices. -/
def strideDifference (ℓ : ℕ) (f : ℕ → ℝ) (n : ℕ) := f n - f (n+ℓ)

private lemma stride_commute (ℓ : ℕ) : Function.Commute Packet.diff (strideDifference ℓ) := by
  intro f
  ext n
  simp only [Packet.diff, strideDifference]
  rw [show (n+1)+ℓ = (n+ℓ)+1 by omega]
  ring

private theorem telescope_absolute (f : ℕ → ℝ) (N : ℕ) (C : ℝ)
    (h : ∀ n, N ≤ n → |Packet.diff f n| ≤ C) (ℓ n : ℕ) (hn : N ≤ n) :
    |f n-f (n+ℓ)| ≤ (ℓ:ℝ)*C := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    have T := abs_sub_le (f n) (f (n+ℓ)) (f (n+(ℓ+1)))
    have H := h (n+ℓ) (by omega)
    simp only [Packet.diff, Nat.add_assoc] at H
    rw [Nat.cast_succ]
    linarith only [T, H, ih]

private theorem stride_power_bound (f : ℕ → ℝ) (N : ℕ) (C : ℝ) (j ℓ n : ℕ)
    (h : ∀ b, N ≤ b → |(Packet.diff^[j]) f b| ≤ C) (hn : N ≤ n) :
    |((strideDifference ℓ)^[j]) f n| ≤ (ℓ:ℝ)^j*C := by
  induction j generalizing f n with
  | zero => simpa using h n hn
  | succ j ih =>
    have hj (b : ℕ) (hb : N ≤ b) : |Packet.diff (((strideDifference ℓ)^[j]) f) b| ≤ (ℓ:ℝ)^j*C := by
      rw [(stride_commute ℓ).iterate_right j f]
      exact ih (Packet.diff f) b (fun t ht => by simpa only [Function.iterate_succ_apply] using h t ht) hb
    rw [Function.iterate_succ_apply', strideDifference]
    exact (telescope_absolute _ N _ hj ℓ n hn).trans_eq (by rw [pow_succ]; ring)

 /-- A displacement of 2ℓ physical layers, at every order j, on the
actual kernel. The constant is uniform in both ℓ and all half-space offsets. -/
theorem strided_tail_difference_of_site_form {g : Site → ℝ} (hbound : ∀ x, |g x| ≤ 1)
    (hcub : Packet.CubicKernel g) (d : PacketNormal)
    (form : Packet.SiteReflectedPositive g (tip d) (NormalDifference.refl d)) (w z : Site)
    (hw : 0 ≤ tip d w) (hz : 0 ≤ tip d z) (j ℓ k n : ℕ) (hn : (j+1)*k ≤ n) :
    ((k+1:ℕ):ℝ)^j * |((strideDifference ℓ)^[j]) (fun m => kernel d g w z (2*m)) n|
      ≤ (ℓ:ℝ)^j * SpatialEnvelope.tail g (2*k) := by
  let W : ℝ := ((k+1:ℕ):ℝ)^j
  have hW : 0 < W := by dsimp [W]; positivity
  have ub (b : ℕ) (hb : (j+1)*k ≤ b) :
      |(Packet.diff^[j]) (fun m => kernel d g w z (2*m)) b| ≤ SpatialEnvelope.tail g (2*k) / W := by
    apply (le_div_iff₀ hW).mpr
    rw [mul_comm]
    exact tail_difference_of_site_form hbound hcub d form w z hw hz j k b hb
  have H := stride_power_bound _ _ _ j ℓ n ub hn
  calc
    _ ≤ W * ((ℓ:ℝ)^j * (SpatialEnvelope.tail g (2*k) / W)) :=
      mul_le_mul_of_nonneg_left H hW.le
    _ = _ := by field_simp [hW.ne']

section CoordinateBounds
variable {g : Site → ℝ} (hbound : ∀ x, |g x| ≤ 1) (hcub : Packet.CubicKernel g)
  (forms : ∀ d : PacketNormal, Packet.SiteReflectedPositive g (tip d) (NormalDifference.refl d))

include hbound hcub forms

/-- An axial two-step at any transverse offset, relative to the tail. -/
theorem axial_two (k : ℕ) (a b c : ℤ) (ha : 4*(k:ℤ) ≤ a) :
    ((k+1:ℕ):ℝ) * |g ![a,b,c] - g ![a+2,b,c]| ≤ SpatialEnvelope.tail g (2*k) := by
  let w : Site := ![a-4*(k:ℤ),b,c]
  have hu := tail_difference_of_site_form hbound hcub .axis (forms .axis) w 0
    (by simp [tip,w]; omega) (by simp [tip]) 1 k (2*k) (by omega)
  have he (m : ℕ) : kernel .axis g w 0 (2*m) = g ![2*(m:ℤ)+(a-4*k),b,c] := by
    apply congrArg g; ext i; fin_cases i <;> simp [w,step,NormalDifference.refl]
  simpa only [Function.iterate_one,Packet.diff,he,Nat.cast_add,Nat.cast_mul,Nat.cast_one,
    Nat.cast_ofNat,pow_one,show 2*(2*(k:ℤ))+(a-4*k)=a by ring,
    show 2*(2*(k:ℤ)+1)+(a-4*k)=a+2 by ring] using hu

/-- A face-diagonal two-step, with both coordinate cosets included. -/
theorem diagonal_two (k : ℕ) (a b c : ℤ) (hab : 8*(k:ℤ) ≤ a-b) :
    ((k+1:ℕ):ℝ) * |g ![a,b,c] - g ![a+2,b-2,c]| ≤ SpatialEnvelope.tail g (2*k) := by
  let w : Site := ![a-4*(k:ℤ),b+4*k,c]
  have hu := tail_difference_of_site_form hbound hcub .faceDiagonal (forms .faceDiagonal) w 0
    (by simp [tip,w]; omega) (by simp [tip]) 1 k (2*k) (by omega)
  have he (m : ℕ) : kernel .faceDiagonal g w 0 (2*m) =
      g ![2*(m:ℤ)+(a-4*k),-(2*(m:ℤ))+(b+4*k),c] := by
    apply congrArg g; ext i; fin_cases i <;> simp [w,step,NormalDifference.refl]
  simpa only [Function.iterate_one,Packet.diff,he,Nat.cast_add,Nat.cast_mul,Nat.cast_one,
    Nat.cast_ofNat,pow_one,show 2*(2*(k:ℤ))+(a-4*k)=a by ring,
    show 2*(2*(k:ℤ)+1)+(a-4*k)=a+2 by ring,
    show -(2*(2*(k:ℤ)))+(b+4*k)=b by ring,
    show -(2*(2*(k:ℤ)+1))+(b+4*k)=b-2 by ring] using hu

omit hbound forms

private lemma swap01 (a b c : ℤ) : g ![a,b,c]=g ![b,a,c] := by
  have hv : signedPerm (Equiv.swap 0 1) (fun _=>false) ![a,b,c]=![b,a,c] := by
    ext i; fin_cases i <;> rfl
  exact (hcub _ _ _).symm.trans (congrArg g hv)
private lemma swap02 (a b c : ℤ) : g ![a,b,c]=g ![c,b,a] := by
  have hv : signedPerm (Equiv.swap 0 2) (fun _=>false) ![a,b,c]=![c,b,a] := by
    ext i; fin_cases i <;> rfl
  exact (hcub _ _ _).symm.trans (congrArg g hv)
private lemma signX (a b c : ℤ) : g ![-a,b,c]=g ![a,b,c] := by
  have hv : signedPerm (Equiv.refl _) (fun i=>decide (i=0)) ![a,b,c]=![-a,b,c] := by
    ext i; fin_cases i <;> rfl
  exact (congrArg g hv).symm.trans (hcub _ _ _)
private lemma signY (a b c : ℤ) : g ![a,-b,c]=g ![a,b,c] := by
  have hv : signedPerm (Equiv.refl _) (fun i=>decide (i=1)) ![a,b,c]=![a,-b,c] := by
    ext i; fin_cases i <;> rfl
  exact (congrArg g hv).symm.trans (hcub _ _ _)

include hbound forms

/-- Turning one oblique and one longitudinal even increment gives a
transverse even increment, also when the transverse coordinate changes sign. -/
private theorem transverse_pos (k : ℕ) (a b c : ℤ) (ha : 8*(k:ℤ)+2 ≤ a) :
    ((k+1:ℕ):ℝ) * |g ![a,b,c]-g ![a,b+2,c]| ≤ 2*SpatialEnvelope.tail g (2*k) := by
  have multri (u v w : ℝ) : ((k+1:ℕ):ℝ)*|u-v| ≤
      ((k+1:ℕ):ℝ)*|u-w| + ((k+1:ℕ):ℝ)*|v-w| := by
    rw [← mul_add, abs_sub_comm v w]
    exact mul_le_mul_of_nonneg_left (abs_sub_le u w v) (by positivity)
  by_cases hb : 8*(k:ℤ) ≤ a-(b+2)
  · have d := diagonal_two hbound hcub forms k a (b+2) c hb
    have l := axial_two hbound hcub forms k a b c (by omega)
    rw [show b+2-2=b by omega] at d
    linarith only [multri (g ![a,b,c]) (g ![a,b+2,c]) (g ![a+2,b,c]), d, l]
  · have d := diagonal_two hbound hcub forms k a (-b) c (by omega)
    rw [show -b-2 = -(b+2) by omega, signY hcub, signY hcub] at d
    have l := axial_two hbound hcub forms k a (b+2) c (by omega)
    linarith only [multri (g ![a,b,c]) (g ![a,b+2,c]) (g ![a+2,b+2,c]), d, l]

private theorem transverse_two (k : ℕ) (a b c : ℤ) (ha : 8*k+2 ≤ a.natAbs) :
    ((k+1:ℕ):ℝ) * |g ![a,b,c]-g ![a,b+2,c]| ≤ 2*SpatialEnvelope.tail g (2*k) := by
  by_cases h : 8*(k:ℤ)+2 ≤ a
  · exact transverse_pos hbound hcub forms k a b c h
  · have t := transverse_pos hbound hcub forms k (-a) b c (by omega)
    rwa [signX hcub, signX hcub] at t

private theorem first_coordinate (k : ℕ) (a b c : ℤ)
    (hfar : 8*k+2 ≤ max a.natAbs (max b.natAbs c.natAbs)) :
    ((k+1:ℕ):ℝ) * |g ![a,b,c]-g ![a+2,b,c]| ≤ 2*SpatialEnvelope.tail g (2*k) := by
  by_cases ha : 8*k+2 ≤ a.natAbs
  · have hT := SpatialEnvelope.tail_nonneg (fun x => (le_abs_self _).trans (hbound x)) (2*k)
    by_cases hp : 4*(k:ℤ) ≤ a
    · linarith only [axial_two hbound hcub forms k a b c hp,hT]
    · have l := axial_two hbound hcub forms k (-(a+2)) b c (by omega)
      rw [show -(a+2)+2 = -a by omega, signX hcub, signX hcub, abs_sub_comm] at l
      linarith only [l,hT]
  · by_cases hb : 8*k+2 ≤ b.natAbs
    · rw [swap01 hcub a b c,swap01 hcub (a+2) b c]
      exact transverse_two hbound hcub forms k b a c hb
    · have ht := transverse_two hbound hcub forms k c a b (by omega)
      rw [swap01 hcub a b c, swap01 hcub (a+2) b c,swap02 hcub b a c,swap02 hcub b (a+2) c]
      exact ht

/-- Every physical coordinate, both parities, with no bond-reflection
monotonicity.  The two-site buffer accommodates reversal across a sign plane. -/
theorem coordinate_two_of_site_forms (k : ℕ) (x : Site) (i : Fin 3)
    (hfar : SpatialEnvelope.outside (8*k+2) x) :
    ((k+1:ℕ):ℝ) * |g x-g (x+Pi.single i (2:ℤ))| ≤ 2*SpatialEnvelope.tail g (2*k) := by
  let p := Equiv.swap (0:Fin 3) i
  let S := signedPerm p (fun _ => false)
  have Sx (v : Site) : S v = ![v (p 0),v (p 1),v (p 2)] := by ext j; fin_cases j <;> rfl
  have Sy : S (x + Pi.single i (2:ℤ)) =
      ![x (p 0)+2,x (p 1),x (p 2)] := by
    fin_cases i <;> ext j <;> fin_cases j <;> simp [Sx,p,Pi.single_apply] <;> decide
  obtain ⟨j,hj⟩ := hfar
  obtain ⟨j,rfl⟩ := p.surjective j
  have hm : 8*k+2 ≤ max (x (p 0)).natAbs (max (x (p 1)).natAbs (x (p 2)).natAbs) := by
    fin_cases j
    · exact hj.trans (le_max_left _ _)
    · exact hj.trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact hj.trans ((le_max_right _ _).trans (le_max_right _ _))
  have H := first_coordinate hbound hcub forms k (x (p 0)) (x (p 1)) (x (p 2)) hm
  calc
    _ = ((k+1:ℕ):ℝ) * |g (S x)-g (S (x+Pi.single i (2:ℤ)))| := by
      rw [show g (S x) = g x from hcub p _ x,
        show g (S (x+Pi.single i (2:ℤ))) = g (x+Pi.single i (2:ℤ)) from hcub p _ _]
    _ ≤ _ := by simpa only [Sy, Sx x] using H

end CoordinateBounds






end IsingScaling.GeneralizedNormalDifference
end
end

/-! Source 23 · MathlibProbe.ModelPacketSmoothedOscillation. -/
section
/-! # Spatial oscillation of the averaged physical lattice pair

At distance at least r, a coordinate two-step difference in the original
kernel is bounded by twice the tail at 2m divided by m+1, with m=floor(r/16).
The four-site collar required by the binomial stencil remains in that
region throughout a path of coordinate size at most r/40. The signed
coordinate walk uses at most three times its largest coordinate many
unit steps. The positive central stencil term compares the original tail
with 64 times the smoothed tail at the smaller radius m. This proves the
oscillation hypothesis with a numerical constant from physical site forms.
-/

noncomputable section
open Finset
namespace IsingScaling.Packet.ParitySmoothing

private theorem interval_walk (F : ℤ → ℝ) (k : ℕ) (b : ℝ) (hb : 0 ≤ b)
    (h : ∀ t : ℤ, -(k:ℤ) ≤ t → t < k → |F (t+1)-F t| ≤ b)
    (t : ℤ) (ht : -(k:ℤ) ≤ t ∧ t ≤ k) : |F t-F 0| ≤ (k:ℝ)*b := by
  cases t with
  | ofNat n =>
    change -(k:ℤ) ≤ (n:ℤ) ∧ (n:ℤ) ≤ k at ht
    have H := dist_le_range_sum_of_dist_le (f := fun j : ℕ => F j) n (d := fun _ => b)
      (fun {j} hj => by
        rw [Real.dist_eq, abs_sub_comm]
        exact h j (by omega) (by omega))
    rw [Real.dist_eq, abs_sub_comm] at H
    have hnk : n ≤ k := by omega
    exact (by simpa only [Nat.cast_zero,Finset.sum_const,Finset.card_range,nsmul_eq_mul] using H :
      |F (n:ℤ)-F 0| ≤ (n:ℝ)*b).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hnk) hb)
  | negSucc n =>
    have H := dist_le_range_sum_of_dist_le (f := fun j : ℕ => F (-(j:ℤ))) (n+1) (d := fun _ => b)
      (fun {j} hj => by
        rw [Real.dist_eq]
        have hh := h (-(j:ℤ)-1) (by omega) (by omega)
        rw [show -(j:ℤ)-1+1 = -(j:ℤ) by omega,
          show -(j:ℤ)-1 = -((j+1:ℕ):ℤ) by omega] at hh
        exact hh)
    rw [Real.dist_eq, abs_sub_comm] at H
    have hnk : n+1 ≤ k := by omega
    have he : -((n+1:ℕ):ℤ) = Int.negSucc n := by omega
    exact (by simpa only [he,Nat.cast_zero,neg_zero,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      using H : |F (Int.negSucc n)-F 0| ≤ ((n+1:ℕ):ℝ)*b).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hnk) hb)

theorem cube_walk (F : Site → ℝ) (k : ℕ) (b : ℝ) (hb : 0 ≤ b)
    (h : ∀ y ∈ cube k, ∀ i : Fin 3, |F (y + Pi.single i (1:ℤ))-F y| ≤ b)
    (z : Site) (hz : z ∈ cube k) : |F z-F 0| ≤ 3*(k:ℝ)*b := by
  have hzc (i : Fin 3) : -(k:ℤ) ≤ z i ∧ z i ≤ k := by
    have hh : ∀ j, -(k:ℤ) ≤ z j ∧ z j ≤ k := by
      simpa only [cube,Fintype.mem_piFinset,Finset.mem_Icc] using hz
    exact hh i
  have walk (u : ℤ → Site) (i : Fin 3)
      (hu : ∀ t : ℤ, -(k:ℤ) ≤ t → t < k → u t ∈ cube k)
      (hs : ∀ t : ℤ, u t + Pi.single i (1:ℤ) = u (t+1))
      (t : ℤ) (ht : -(k:ℤ) ≤ t ∧ t ≤ k) : |F (u t)-F (u 0)| ≤ (k:ℝ)*b := by
    apply interval_walk (fun v => F (u v)) k b hb _ t ht
    intro v hv hv'
    change |F (u (v+1))-F (u v)| ≤ b
    rw [← hs v]
    exact h _ (hu v hv hv') i
  have memc (i j l : ℤ) (hi : -(k:ℤ) ≤ i ∧ i ≤ k) (hj : -(k:ℤ) ≤ j ∧ j ≤ k)
      (hl : -(k:ℤ) ≤ l ∧ l ≤ k) : (![i,j,l] : Site) ∈ cube k := by
    simp only [cube,Fintype.mem_piFinset,Finset.mem_Icc]
    intro a; fin_cases a <;> first | exact hi | exact hj | exact hl
  have h0 : -(k:ℤ) ≤ 0 ∧ (0:ℤ) ≤ k := by omega
  have A := walk (fun t => ![t,0,0]) 0 (fun t ht hs => memc _ _ _ ⟨ht,hs.le⟩ h0 h0)
    (by intro t; funext i; fin_cases i <;> simp) (z 0) (hzc 0)
  have B := walk (fun t => ![z 0,t,0]) 1 (fun t ht hs => memc _ _ _ (hzc 0) ⟨ht,hs.le⟩ h0)
    (by intro t; funext i; fin_cases i <;> simp) (z 1) (hzc 1)
  have C := walk (fun t => ![z 0,z 1,t]) 2
    (fun t ht hs => memc _ _ _ (hzc 0) (hzc 1) ⟨ht,hs.le⟩)
    (by intro t; funext i; fin_cases i <;> simp) (z 2) (hzc 2)
  have hZ : (![z 0,z 1,z 2] : Site) = z := by funext i; fin_cases i <;> rfl
  have ho : (![0,0,0] : Site) = 0 := by funext i; fin_cases i <;> rfl
  dsimp only at A B C
  rw [hZ] at C
  rw [ho] at A
  have H₁ := abs_sub_le (F z) (F ![z 0,z 1,0]) (F ![z 0,0,0])
  have H₂ := abs_sub_le (F z) (F ![z 0,0,0]) (F 0)
  linarith only [H₁,H₂,A,B,C]

theorem near_outside {r k : ℕ} (hr : 40 ≤ r) (hk : 40*k ≤ r)
    {x u : Site} (hx : SpatialEnvelope.outside r x) (hu : u ∈ cube k) {y : Site}
    (hy : ∀ j, (x+u) j-4 ≤ y j ∧ y j ≤ (x+u) j+4) :
    SpatialEnvelope.outside (8*(r/16)+2) y := by
  obtain ⟨i,hi⟩ := hx
  refine ⟨i,?_⟩
  have hbox : ∀ j, -(k:ℤ) ≤ u j ∧ u j ≤ k := by
    simpa only [cube,Fintype.mem_piFinset,Finset.mem_Icc] using hu
  have h₁ := hbox i
  have h₂ := hy i
  change x i+u i-4 ≤ y i ∧ y i ≤ x i+u i+4 at h₂
  omega

/-- Site mirrors of the original kernel give the oscillation of the
actual smoothed mark with no bound on ordinary one-step differences of g. -/
theorem localOscillation_of_site_forms {g : Site → ℝ} (hb : ∀ z, |g z| ≤ 1)
    (hn : ∀ z, 0 ≤ g z) (hc : Packet.CubicKernel g)
    (forms : ∀ d : PacketNormal, Packet.SiteReflectedPositive g
      (NormalDifference.tip d) (NormalDifference.refl d)) :
    SpatialEnvelope.LocalOscillation (smooth g) 3072 16 40 := by
  intro r hr hrpos x hx k hk z hz
  let m := r/16
  have hb' : ∀ z, g z ≤ 1 := fun z => (le_abs_self _).trans (hb z)
  let T := SpatialEnvelope.tail g (2*m)
  let T' := SpatialEnvelope.tail (smooth g) m
  have hT : 0 ≤ T := SpatialEnvelope.tail_nonneg hb' _
  have hT' : 0 ≤ T' := SpatialEnvelope.tail_nonneg (smooth_le_one hb') _
  have hcT : T ≤ 64 * T' := by
    apply SpatialEnvelope.tail_le (by positivity)
    intro a ha
    have ha' : SpatialEnvelope.outside m a := by
      rcases ha with ⟨j,hj⟩; exact ⟨j, by omega⟩
    exact (original_le_smooth hn a).trans (mul_le_mul_of_nonneg_left
      (SpatialEnvelope.le_tail (smooth_le_one hb') ha') (by norm_num))
  have hmpos : (0:ℝ) < ((m+1:ℕ):ℝ) := by positivity
  have hR : (0:ℝ) < r := by exact_mod_cast hrpos
  let B := T / ((m+1:ℕ):ℝ)
  have hB : 0 ≤ B := div_nonneg hT hmpos.le
  have hstep (u : Site) (hu : u ∈ cube k) (i : Fin 3) :
      |smooth g (x+(u+Pi.single i (1:ℤ))) - smooth g (x+u)| ≤ B := by
    rw [← add_assoc]
    have hs := smooth_step_le (g := g) (x+u) i (2*B) (by
      intro y hy
      have hy' := near_outside hr hk hx hu hy
      have hh := GeneralizedNormalDifference.coordinate_two_of_site_forms hb hc forms m y i hy'
      rw [abs_sub_comm] at hh
      rw [show 2*B = 2*T/((m+1:ℕ):ℝ) by dsimp only [B]; ring, le_div_iff₀ hmpos]
      simpa only [T,mul_comm ((m+1:ℕ):ℝ)] using hh)
    linarith only [hs]
  have walk := cube_walk (fun u => smooth g (x+u)) k B hB hstep z hz
  simp only [add_zero] at walk
  apply walk.trans
  have hrm : (r:ℝ) ≤ 16*((m+1:ℕ):ℝ) := by
    have h₁ : r ≤ 16*(m+1) := by dsimp only [m]; omega
    exact_mod_cast h₁
  have hfinal : B ≤ 1024*T'/r := by
    rw [le_div_iff₀ hR]
    change (T/((m+1:ℕ):ℝ))*r ≤ _
    rw [div_mul_eq_mul_div,div_le_iff₀ hmpos]
    calc
      T * r ≤ (64*T') * (16*((m+1:ℕ):ℝ)) := mul_le_mul hcT hrm hR.le (by positivity)
      _ = _ := by ring
  calc
    _ ≤ 3*(k:ℝ)*(1024*T'/r) := mul_le_mul_of_nonneg_left hfinal (by positivity)
    _ = 3072 * (k:ℝ) / r * SpatialEnvelope.tail (smooth g) (r/16) := by
      dsimp only [T',m]
      ring


end IsingScaling.Packet.ParitySmoothing
end
end

/-! Source 24 · MathlibProbe.RawLatticeOscillation. -/
section
/-! # Unaveraged one-step smoothing from physical site and bond mirrors

The positive axis bond mirror is at coordinate 1/2. For the diagonal the
second mirror through x₀−x₁=1 is already a translate of the ordinary site
mirror. These give both parities of every reflected-packet Hankel shift.
All entries in the resulting bounds refer to the original lattice kernel.
-/

noncomputable section
open Finset
open scoped BigOperators
namespace IsingScaling.RawLatticeOscillation
open NormalDifference

/-- The physical right-half-lattice form at the axial bond plane 1/2. -/
def AxialBondForm (g : Site → ℝ) : Prop :=
  Packet.SiteReflectedPositive g (fun x => x 0-1) (fun x => ![1-x 0,x 1,x 2])

private def unitPacket {ι : Type} [Fintype ι] (c : ι → ℝ) (K : ℕ → ι → ι → ℝ) (n : ℕ) :=
  ∑ i, ∑ j, c i*c j*K n i j

private theorem extra_form {g : Site → ℝ}
    (forms : ∀ d, Packet.SiteReflectedPositive g (tip d) (NormalDifference.refl d))
    (bond : AxialBondForm g) (d : PacketNormal) :
    Packet.SiteReflectedPositive g (tip d) (fun x => NormalDifference.refl d x - step d 1) := by
  intro ι _ X hx c
  let E : Site := ![1,0,0]
  let Y (i : ι) : Site := X i+E
  cases d with
  | axis =>
    have hY (i) : 0 ≤ Y i 0 - 1 := by
      have hu := hx i
      change 0 ≤ X i 0 at hu
      change 0 ≤ X i 0 + 1 - 1
      omega
    have H := bond Y hY c
    have he (i j) : Y i - (![1 - (Y j) 0, (Y j) 1, (Y j) 2] : Site) =
        X i - (NormalDifference.refl .axis (X j) - step .axis 1) := by
      funext a; fin_cases a <;> simp [Y,E,NormalDifference.refl,step,Matrix.vecHead,Matrix.vecTail]
      ring
    simpa only [he] using H
  | faceDiagonal =>
    have hY (i) : 0 ≤ tip .faceDiagonal (Y i) := by
      have hu := hx i
      change 0 ≤ X i 0-X i 1 at hu
      change 0 ≤ X i 0 + 1 - (X i 1 + 0)
      omega
    have H := forms .faceDiagonal Y hY c
    have he (i j) : Y i - NormalDifference.refl .faceDiagonal (Y j) =
        X i - (NormalDifference.refl .faceDiagonal (X j) - step .faceDiagonal 1) := by
      funext a; fin_cases a <;> simp [Y,E,NormalDifference.refl,step,Matrix.vecHead,Matrix.vecTail]
      ring
    simpa only [he] using H

private theorem hankel_shift {g : Site → ℝ} (d : PacketNormal) (e : ℕ)
    (hpos : Packet.SiteReflectedPositive g (tip d)
      (fun x => NormalDifference.refl d x - step d e))
    {ι : Type} [Fintype ι] (Z : ι → Site) (hz : ∀ i, 0 ≤ tip d (Z i)) (c : ι → ℝ)
    {J : Type} [Fintype J] (v : J → ℕ) (γ : J → ℝ) (s : ℕ) :
    0 ≤ ∑ i, ∑ j, γ i * γ j *
      unitPacket c (fun m a b => kernel d g (Z a) (Z b) m) (2*s+e+v i+v j) := by
  classical
  let T (j : J × ι) : Site := step d (s+v j.1:ℕ) + Z j.2
  let b (j : J × ι) := γ j.1 * c j.2
  have hT (j : J × ι) : 0 ≤ tip d (T j) := by
    have H := hz j.2
    cases d <;> simp [T,tip,step,Matrix.vecHead,Matrix.vecTail] at * <;> omega
  have he (i j : J × ι) : g (T i - (NormalDifference.refl d (T j) - step d e)) =
      kernel d g (Z i.2) (Z j.2) (2*s+e+v i.1+v j.1) := by
    apply congrArg g
    funext a
    cases d <;> fin_cases a <;> simp [T,NormalDifference.refl,step,Matrix.vecHead,Matrix.vecTail] <;> ring
  have H := hpos T hT b
  simp only [Fintype.sum_prod_type,he,b] at H
  refine H.trans_eq ?_
  simp only [unitPacket,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  ring

/-- Ordinary integer times, including odd Hankel shifts, for every signed
finite stencil of actual half-lattice marks. -/
theorem packet_complete {g : Site → ℝ} (hb : ∀ x, |g x| ≤ 1)
    (forms : ∀ d, Packet.SiteReflectedPositive g (tip d) (NormalDifference.refl d))
    (bond : AxialBondForm g) (d : PacketNormal) {ι : Type} [Fintype ι]
    (Z : ι → Site) (hz : ∀ i, 0 ≤ tip d (Z i)) (c : ι → ℝ) (j n : ℕ) :
    0 ≤ (Packet.diff^[j]) (fun m => ∑ a, ∑ b, c a*c b*kernel d g (Z a) (Z b) m) n := by
  classical
  apply Packet.completeMonotone_of_hankel
  · intro J hJ v γ q
    let e := q%2
    have hs : 2*(q/2)+e=q := by dsimp [e]; omega
    have H : Packet.SiteReflectedPositive g (tip d) (fun x => NormalDifference.refl d x-step d e) := by
      by_cases h : e = 0
      · have he : step d e = 0 := by rw [h]; cases d <;> funext a <;> fin_cases a <;> rfl
        simpa only [he,sub_zero] using forms d
      · have he : e=1 := by dsimp [e] at *; omega
        simpa only [he,Nat.cast_one] using extra_form forms bond d
    simpa only [hs,unitPacket] using hankel_shift d e H Z hz c v γ (q/2)
  · refine ⟨∑ a, ∑ b, |c a| * |c b|, ?_⟩
    intro m
    apply (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    intro i _
    apply (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    intro j _
    rw [abs_mul, abs_mul]
    exact mul_le_of_le_one_right (by positivity) (hb _)

private lemma kernel_symm {g : Site → ℝ} (hcub : Packet.CubicKernel g) (d : PacketNormal) (w z : Site) (m : ℕ) :
    kernel d g w z m = kernel d g z w m := by
  cases d with
  | axis =>
    let S := signedPerm (Equiv.refl _) (fun i => decide (i≠0))
    have hs : S (step .axis m + w - refl .axis z) = step .axis m + z - refl .axis w := by
      have hh (v : Site) : S v = ![v 0,-v 1,-v 2] := by ext i; fin_cases i <;> rfl
      rw [hh]; ext i; fin_cases i <;> (simp [step,NormalDifference.refl,Matrix.vecHead,Matrix.vecTail]; try ring)
    exact (hcub _ _ _).symm.trans (congrArg g hs)
  | faceDiagonal =>
    let S := signedPerm (Equiv.swap 0 1) (fun _ => true)
    have hs : S (step .faceDiagonal m + w - refl .faceDiagonal z) =
        step .faceDiagonal m + z - refl .faceDiagonal w := by
      have hh (v : Site) : S v = ![-v 1,-v 0,-v 2] := by ext i; fin_cases i <;> rfl
      rw [hh]; ext i; fin_cases i <;> (simp [step,NormalDifference.refl,Matrix.vecHead,Matrix.vecTail]; try ring)
    exact (hcub _ _ _).symm.trans (congrArg g hs)


private theorem self_bound {g : Site → ℝ} (hb : ∀ x, |g x| ≤ 1)
    (d : PacketNormal) (z : Site) (hz : 0 ≤ tip d z) (k : ℕ) :
    kernel d g z z k ≤ SpatialEnvelope.tail g k := by
  let v : Site := step d k + z - NormalDifference.refl d z
  have hv : (k:ℤ) ≤ v 0 := by
    cases d <;> simp [v,step,NormalDifference.refl,tip,Matrix.vecHead,Matrix.vecTail] at * <;> omega
  exact SpatialEnvelope.le_tail (fun x => (le_abs_self _).trans (hb x))
    (x:=v) ⟨0,by omega⟩

/-- A normal step of one actual lattice layer at arbitrary transverse offsets. -/
theorem normal_one {g : Site → ℝ} (hb : ∀ x, |g x| ≤ 1) (hcub : Packet.CubicKernel g)
    (forms : ∀ d, Packet.SiteReflectedPositive g (tip d) (NormalDifference.refl d))
    (bond : AxialBondForm g) (d : PacketNormal) (w z : Site)
    (hw : 0 ≤ tip d w) (hz : 0 ≤ tip d z) (k n : ℕ) (hn : 2*k ≤ n) :
    ((k+1:ℕ):ℝ) * |kernel d g w z n-kernel d g w z (n+1)| ≤ SpatialEnvelope.tail g k := by
  let A (m : ℕ) := kernel d g w w m
  let B (m : ℕ) := kernel d g z z m
  let F (m : ℕ) := kernel d g w z m
  let Z : Fin 2 → Site := ![w,z]
  let Q (v : ℝ) (m : ℕ) := A m + v*v*B m + (2*v)*F m
  have cm (v : ℝ) (j t : ℕ) : 0 ≤ (Packet.diff^[j]) (Q v) t := by
    let c : Fin 2 → ℝ := ![1,v]
    have H := packet_complete hb forms bond d Z (fun a => by fin_cases a; exact hw; exact hz) c j t
    have he : (fun m => ∑ a, ∑ b, c a*c b*kernel d g (Z a) (Z b) m) = Q v := by
      funext m
      simp only [Q,Fin.sum_univ_two,Z,c,Matrix.cons_val_zero,Matrix.cons_val_one,A,B,F]
      rw [kernel_symm hcub d z w m]
      ring
    rwa [he] at H
  have hp := cm 1 1 n
  have hm := cm (-1) 1 n
  have hp' := Packet.decay_complete (cm 1) 1 k n hn
  have hm' := Packet.decay_complete (cm (-1)) 1 k n hn
  simp only [Function.iterate_one,Packet.diff,Q,pow_one] at hp hm hp' hm'
  let W : ℝ := ((k+1:ℕ):ℝ)
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hh : 2*|F n-F (n+1)| ≤ A n-A (n+1)+(B n-B (n+1)) := by
    rcases le_total (F (n+1)) (F n) with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]; linarith only [hm]
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]; linarith only [hp]
  have ht := mul_le_mul_of_nonneg_left hh hW
  have hu := self_bound hb d w hw k
  have hv := self_bound hb d z hz k
  change A k ≤ _ at hu
  change B k ≤ _ at hv
  change W * _ ≤ _
  dsimp only [W] at ht ⊢
  change ((k+1:ℕ):ℝ)*|F n-F (n+1)| ≤ _
  nlinarith only [ht,hp',hm',hu,hv]



section CoordinateBounds
variable {g : Site → ℝ} (hbound : ∀ x, |g x| ≤ 1) (hcub : Packet.CubicKernel g)
  (forms : ∀ d : PacketNormal, Packet.SiteReflectedPositive g (tip d) (NormalDifference.refl d))
  (bond : AxialBondForm g)
include hbound hcub forms bond

private theorem axial_one (k : ℕ) (a b c : ℤ) (ha : 4*(k:ℤ) ≤ a) :
    ((k+1:ℕ):ℝ) * |g ![a,b,c] - g ![a+1,b,c]| ≤ SpatialEnvelope.tail g k := by
  let w : Site := ![a-4*(k:ℤ),b,c]
  have H := normal_one hbound hcub forms bond .axis w 0
    (by simp [tip,w]; omega) (by simp [tip]) k (4*k) (by omega)
  have he (m : ℕ) : kernel .axis g w 0 m = g ![(m:ℤ)+(a-4*k),b,c] := by
    apply congrArg g; ext i; fin_cases i <;> simp [w,step,NormalDifference.refl]
  simpa only [he,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,
    show 4*(k:ℤ)+(a-4*k)=a by ring,
    show 4*(k:ℤ)+1+(a-4*k)=a+1 by ring] using H

private theorem diagonal_one (k : ℕ) (a b c : ℤ) (hab : 8*(k:ℤ) ≤ a-b) :
    ((k+1:ℕ):ℝ) * |g ![a,b,c] - g ![a+1,b-1,c]| ≤ SpatialEnvelope.tail g k := by
  let w : Site := ![a-4*(k:ℤ),b+4*k,c]
  have H := normal_one hbound hcub forms bond .faceDiagonal w 0
    (by simp [tip,w]; omega) (by simp [tip]) k (4*k) (by omega)
  have he (m : ℕ) : kernel .faceDiagonal g w 0 m =
      g ![(m:ℤ)+(a-4*k),-(m:ℤ)+(b+4*k),c] := by
    apply congrArg g; ext i; fin_cases i <;> simp [w,step,NormalDifference.refl]
  simpa only [he,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,
    show 4*(k:ℤ)+(a-4*k)=a by ring,
    show 4*(k:ℤ)+1+(a-4*k)=a+1 by ring,
    show -(4*(k:ℤ))+(b+4*k)=b by ring,
    show -(4*(k:ℤ)+1)+(b+4*k)=b-1 by ring] using H
omit hbound forms bond

private lemma swap01 (a b c : ℤ) : g ![a,b,c]=g ![b,a,c] := by
  have hv : signedPerm (Equiv.swap 0 1) (fun _=>false) ![a,b,c]=![b,a,c] := by
    ext i; fin_cases i <;> rfl
  exact (hcub _ _ _).symm.trans (congrArg g hv)
private lemma swap02 (a b c : ℤ) : g ![a,b,c]=g ![c,b,a] := by
  have hv : signedPerm (Equiv.swap 0 2) (fun _=>false) ![a,b,c]=![c,b,a] := by
    ext i; fin_cases i <;> rfl
  exact (hcub _ _ _).symm.trans (congrArg g hv)
private lemma signX (a b c : ℤ) : g ![-a,b,c]=g ![a,b,c] := by
  have hv : signedPerm (Equiv.refl _) (fun i=>decide (i=0)) ![a,b,c]=![-a,b,c] := by
    ext i; fin_cases i <;> rfl
  exact (congrArg g hv).symm.trans (hcub _ _ _)
private lemma signY (a b c : ℤ) : g ![a,-b,c]=g ![a,b,c] := by
  have hv : signedPerm (Equiv.refl _) (fun i=>decide (i=1)) ![a,b,c]=![a,-b,c] := by
    ext i; fin_cases i <;> rfl
  exact (congrArg g hv).symm.trans (hcub _ _ _)

include hbound forms bond

/-- Turning one oblique and one longitudinal unit increment gives a
transverse unit increment, also when the transverse coordinate changes sign. -/
private theorem transverse_pos (k : ℕ) (a b c : ℤ) (ha : 8*(k:ℤ)+2 ≤ a) :
    ((k+1:ℕ):ℝ) * |g ![a,b,c]-g ![a,b+1,c]| ≤ 2*SpatialEnvelope.tail g k := by
  have multri (u v w : ℝ) : ((k+1:ℕ):ℝ)*|u-v| ≤
      ((k+1:ℕ):ℝ)*|u-w| + ((k+1:ℕ):ℝ)*|v-w| := by
    rw [← mul_add, abs_sub_comm v w]
    exact mul_le_mul_of_nonneg_left (abs_sub_le u w v) (by positivity)
  by_cases hb : 8*(k:ℤ) ≤ a-(b+1)
  · have d := diagonal_one hbound hcub forms bond k a (b+1) c hb
    have l := axial_one hbound hcub forms bond k a b c (by omega)
    rw [show b+1-1=b by omega] at d
    linarith only [multri (g ![a,b,c]) (g ![a,b+1,c]) (g ![a+1,b,c]), d, l]
  · have d := diagonal_one hbound hcub forms bond k a (-b) c (by omega)
    rw [show -b-1 = -(b+1) by omega, signY hcub, signY hcub] at d
    have l := axial_one hbound hcub forms bond k a (b+1) c (by omega)
    linarith only [multri (g ![a,b,c]) (g ![a,b+1,c]) (g ![a+1,b+1,c]), d, l]

private theorem transverse_one (k : ℕ) (a b c : ℤ) (ha : 8*k+2 ≤ a.natAbs) :
    ((k+1:ℕ):ℝ) * |g ![a,b,c]-g ![a,b+1,c]| ≤ 2*SpatialEnvelope.tail g k := by
  by_cases h : 8*(k:ℤ)+2 ≤ a
  · exact transverse_pos hbound hcub forms bond k a b c h
  · have t := transverse_pos hbound hcub forms bond k (-a) b c (by omega)
    rwa [signX hcub, signX hcub] at t

private theorem first_coordinate (k : ℕ) (a b c : ℤ)
    (hfar : 8*k+2 ≤ max a.natAbs (max b.natAbs c.natAbs)) :
    ((k+1:ℕ):ℝ) * |g ![a,b,c]-g ![a+1,b,c]| ≤ 2*SpatialEnvelope.tail g k := by
  by_cases ha : 8*k+2 ≤ a.natAbs
  · have hT := SpatialEnvelope.tail_nonneg (fun x => (le_abs_self _).trans (hbound x)) k
    by_cases hp : 4*(k:ℤ) ≤ a
    · linarith only [axial_one hbound hcub forms bond k a b c hp,hT]
    · have l := axial_one hbound hcub forms bond k (-(a+1)) b c (by omega)
      rw [show -(a+1)+1 = -a by omega, signX hcub, signX hcub, abs_sub_comm] at l
      linarith only [l,hT]
  · by_cases hb : 8*k+2 ≤ b.natAbs
    · rw [swap01 hcub a b c,swap01 hcub (a+1) b c]
      exact transverse_one hbound hcub forms bond k b a c hb
    · have ht := transverse_one hbound hcub forms bond k c a b (by omega)
      rw [swap01 hcub a b c, swap01 hcub (a+1) b c,swap02 hcub b a c,swap02 hcub b (a+1) c]
      exact ht

/-- Every actual coordinate step, in either orientation of the far coordinate. -/
theorem coordinate_one (k : ℕ) (x : Site) (i : Fin 3)
    (hfar : SpatialEnvelope.outside (8*k+2) x) :
    ((k+1:ℕ):ℝ) * |g x-g (x+Pi.single i (1:ℤ))| ≤ 2*SpatialEnvelope.tail g k := by
  let p := Equiv.swap (0:Fin 3) i
  let S := signedPerm p (fun _ => false)
  have Sx (v : Site) : S v = ![v (p 0),v (p 1),v (p 2)] := by ext j; fin_cases j <;> rfl
  have Sy : S (x + Pi.single i (1:ℤ)) =
      ![x (p 0)+1,x (p 1),x (p 2)] := by
    fin_cases i <;> ext j <;> fin_cases j <;> simp [Sx,p,Pi.single_apply] <;> decide
  obtain ⟨j,hj⟩ := hfar
  obtain ⟨j,rfl⟩ := p.surjective j
  have hm : 8*k+2 ≤ max (x (p 0)).natAbs (max (x (p 1)).natAbs (x (p 2)).natAbs) := by
    fin_cases j
    · exact hj.trans (le_max_left _ _)
    · exact hj.trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact hj.trans ((le_max_right _ _).trans (le_max_right _ _))
  have H := first_coordinate hbound hcub forms bond k (x (p 0)) (x (p 1)) (x (p 2)) hm
  calc
    _ = ((k+1:ℕ):ℝ) * |g (S x)-g (S (x+Pi.single i (1:ℤ)))| := by
      rw [show g (S x) = g x from hcub p _ x,
        show g (S (x+Pi.single i (1:ℤ))) = g (x+Pi.single i (1:ℤ)) from hcub p _ _]
    _ ≤ _ := by simpa only [Sy, Sx x] using H

end CoordinateBounds



/-- The original unsmoothed kernel satisfies the integer-radius spatial
inequality (4.2) from the physical site and axial bond forms. -/
theorem localOscillation_of_site_bond {g : Site → ℝ} (hb : ∀ x, |g x| ≤ 1)
    (hcub : Packet.CubicKernel g)
    (forms : ∀ d, Packet.SiteReflectedPositive g (tip d) (NormalDifference.refl d))
    (bond : AxialBondForm g) : SpatialEnvelope.LocalOscillation g 96 16 40 := by
  intro r hr hrpos x hx k hk z hz
  let m := r/16
  let T := SpatialEnvelope.tail g m
  have hT : 0 ≤ T := SpatialEnvelope.tail_nonneg (fun x => (le_abs_self _).trans (hb x)) _
  have hm : (0:ℝ) < ((m+1:ℕ):ℝ) := by positivity
  have hR : (0:ℝ) < r := by exact_mod_cast hrpos
  let B := 2*T / ((m+1:ℕ):ℝ)
  have hB : 0 ≤ B := div_nonneg (mul_nonneg (by norm_num) hT) hm.le
  have hstep (u : Site) (hu : u ∈ cube k) (i : Fin 3) :
      |g (x+(u+Pi.single i (1:ℤ))) - g (x+u)| ≤ B := by
    have hfar : SpatialEnvelope.outside (8*m+2) (x+u) :=
      Packet.ParitySmoothing.near_outside hr hk hx hu (fun j => by omega)
    rw [← add_assoc, abs_sub_comm]
    apply (le_div_iff₀ hm).mpr
    rw [mul_comm]
    exact coordinate_one hb hcub forms bond m (x+u) i hfar
  have walk := Packet.ParitySmoothing.cube_walk (fun u => g (x+u)) k B hB hstep z hz
  simp only [add_zero] at walk
  have hrm : (r:ℝ) ≤ 16*((m+1:ℕ):ℝ) := by
    have h : r ≤ 16*(m+1) := by dsimp only [m]; omega
    exact_mod_cast h
  have hfinal : B ≤ 32*T/r := by
    rw [le_div_iff₀ hR]
    change (2*T/((m+1:ℕ):ℝ))*r ≤ _
    rw [div_mul_eq_mul_div,div_le_iff₀ hm]
    linarith only [mul_le_mul_of_nonneg_left hrm hT]
  calc
    _ ≤ 3*(k:ℝ)*(32*T/r) := walk.trans (mul_le_mul_of_nonneg_left hfinal (by positivity))
    _ = _ := by dsimp only [T,m]; ring

/-- The nonnegative parity obstruction to passing from even-layer
spectra to unaveraged points already violates the axial two-site bond test. -/
theorem checkerboard_fails_bond : ¬ AxialBondForm
    (fun x => if (x 0 + x 1 + x 2)%2=0 then 1 else 0) := by
  intro H
  let X : Fin 2 → Site := ![![1,0,0], ![2,0,0]]
  have h := H X (fun i => by fin_cases i <;> norm_num [X]) ![(1:ℝ),-1]
  simp only [Fin.sum_univ_two] at h
  change (0:ℝ) ≤ (1*1*0+1*(-1)*1)+((-1)*1*1+(-1)*(-1)*0) at h
  norm_num at h






end IsingScaling.RawLatticeOscillation
end
end

/-! Source 25 · MathlibProbe.IsingTangentCells. -/
section
/-! The actual nearest-grid cell normalization for susceptibility-scaled
two-point measures. Cells are half-open to avoid boundary ambiguities. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace IsingScaling.Packet
open IsingRotation

def gridIndex (r : ℕ) (v : Space) : Site := fun i => ⌊(r:ℝ)*v i⌋

theorem measurable_gridIndex (r : ℕ) : Measurable (gridIndex r) := by
  apply measurable_pi_iff.2
  intro i
  exact ((measurable_const.mul ((EuclideanSpace.proj i).continuous.measurable))).floor

theorem gridIndex_scaled_tendsto {R : ℕ → ℕ} (hR : Tendsto R atTop atTop)
    {v : ℕ → Space} {a : Space} (hv : Tendsto v atTop (𝓝 a)) :
    Tendsto (fun n => scaledSite (R n) (gridIndex (R n) (v n))) atTop (𝓝 a) := by
  have h₀ : Tendsto (fun n => (R n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hR)
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).continuousAt.tendsto.comp
  apply tendsto_pi_nhds.mpr
  intro i
  have h := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousAt.tendsto.comp hv
  have he : Tendsto (fun n => (v n) i-(R n:ℝ)⁻¹) atTop (𝓝 (a i-0)) := h.sub h₀
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using he) h
  · filter_upwards [hR.eventually_ge_atTop 1] with n hn
    have hr : 0 < (R n:ℝ) := by exact_mod_cast (show 0 < R n by omega)
    change (v n) i-(R n:ℝ)⁻¹ ≤ (⌊(R n:ℝ)*(v n) i⌋:ℝ)/(R n:ℝ)
    rw [le_div_iff₀ hr, sub_mul, inv_mul_cancel₀ hr.ne']
    linarith [Int.lt_floor_add_one ((R n:ℝ)*(v n) i), mul_comm ((v n) i) (R n:ℝ)]
  · filter_upwards [hR.eventually_ge_atTop 1] with n hn
    have hr : 0 < (R n:ℝ) := by exact_mod_cast (show 0 < R n by omega)
    change (⌊(R n:ℝ)*(v n) i⌋:ℝ)/(R n:ℝ) ≤ (v n) i
    rw [div_le_iff₀ hr, mul_comm]
    exact Int.floor_le _

/-- Every grid index has the same Lebesgue mass r⁻³. -/
theorem gridIndex_volume (r : ℕ) (hr : 0<r) :
    MeasurePreserving (gridIndex r) volume (ENNReal.ofReal ((r:ℝ)⁻¹^3) • Measure.count) := by
  refine ⟨measurable_gridIndex r, Measure.ext_of_singleton (fun k => ?_)⟩
  have rpos : 0<(r:ℝ) := by exact_mod_cast hr
  let I (i : Fin 3) := Ico ((k i:ℝ)/(r:ℝ)) (((k i:ℝ)+1)/(r:ℝ))
  have heq : gridIndex r ⁻¹' {k} = (@WithLp.ofLp 2 (Fin 3→ℝ)) ⁻¹' pi univ I := by
    ext v
    simp only [mem_preimage, mem_singleton_iff, funext_iff, gridIndex, Set.mem_pi, mem_univ,
      forall_const, I, mem_Ico, Int.floor_eq_iff, div_le_iff₀ rpos, lt_div_iff₀ rpos]
    simp [mul_comm]
  have hI (i : Fin 3) : volume (I i) = ENNReal.ofReal (r:ℝ)⁻¹ := by
    dsimp only [I]
    rw [Real.volume_Ico]
    congr 1
    ring
  rw [Measure.map_apply (measurable_gridIndex r) (measurableSet_singleton k), heq,
    (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage (MeasurableSet.pi countable_univ
      (fun _ _ => measurableSet_Ico) |>.nullMeasurableSet), volume_pi_pi]
  calc
    _ = ∏ _i : Fin 3, ENNReal.ofReal (r:ℝ)⁻¹ := Finset.prod_congr rfl (fun i _ => hI i)
    _ = _ := by
      simp
      rw [← ENNReal.ofReal_pow (inv_nonneg.mpr rpos.le),inv_pow]

private def cubeStep (g : Site → ℝ) (r : ℕ) (v : Space) : ℝ :=
  (↑(cube r) : Set Site).indicator (fun k => normalization g r*g k) (gridIndex r v)

private theorem cubeStep_mass {g : Site → ℝ} (hg : ∀ k, 0 ≤ g k)
    {r : ℕ} (hr : 0<r) (hχ : 0<susceptibility g r) :
    (∫⁻ v, ‖cubeStep g r v‖ₑ) = 1 := by
  let a (k : Site) := (↑(cube r) : Set Site).indicator (fun k => normalization g r*g k) k
  have hn : 0 ≤ normalization g r := div_nonneg (by positivity) hχ.le
  have ha (k) (hk : k ∈ cube r) : 0≤normalization g r*g k := mul_nonneg hn (hg k)
  change (∫⁻ v, ‖a (gridIndex r v)‖ₑ) = _
  rw [(gridIndex_volume r hr).lintegral_comp (measurable_of_countable (f := fun k => ‖a k‖ₑ)),
    lintegral_smul_measure, smul_eq_mul, lintegral_count,
    tsum_eq_sum (s := cube r) (fun k hk => by simp [a,hk])]
  have hd : (∑ i ∈ cube r, ‖a i‖ₑ) = ENNReal.ofReal (normalization g r * susceptibility g r) := by
    rw [susceptibility,Finset.mul_sum,ENNReal.ofReal_sum_of_nonneg ha]
    exact Finset.sum_congr rfl fun k hk => by simp [a,hk,Real.enorm_of_nonneg (ha k hk)]
  rw [hd, ← ENNReal.ofReal_mul (by positivity)]
  rw [normalization, div_mul_cancel₀ _ hχ.ne', inv_pow, inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]

private theorem index_in_cube {v : Space} (hv : v ∈ Metric.ball 0 1) (r : ℕ) :
    gridIndex r v ∈ cube r := by
  have h : ‖v‖ < 1 := by simpa [Metric.mem_ball,dist_zero_right] using hv
  apply Fintype.mem_piFinset.2
  intro i
  have hb := (PiLp.norm_apply_le v i).trans_lt h
  have ha := abs_lt.mp (show |v i| < 1 from hb)
  apply Finset.mem_Icc.2
  constructor
  · apply Int.le_floor.mpr
    simp only [Int.cast_neg, Int.cast_natCast]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) r) (show 0 ≤ v i+1 by linarith [ha.1])]
  · have hh : (r:ℝ)*v i ≤ r := by
      nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) r) (show 0 ≤ 1-v i by linarith [ha.2])]
    simpa [gridIndex] using Int.floor_le_floor hh

/-- Fatou on the unit ball controls the actual density at the contact
point using just the original susceptibility normalization. -/
theorem offOrigin_integrableOn_ball {g : Site → ℝ} (hg : ∀ k, 0 ≤ g k)
    {R : ℕ → ℕ} (hR : Tendsto R atTop atTop) (hχ : ∀ n, 0<susceptibility g (R n))
    {f : Space → ℝ} (hsp : OffOriginLimit g R f) :
    IntegrableOn f (Metric.ball 0 1) := by
  let μ := (volume : Measure Space).restrict (Metric.ball 0 1)
  let F (n : ℕ) := cubeStep g (R n)
  have hF (n : ℕ) : Measurable (F n) :=
    (measurable_of_countable (f := (↑(cube (R n)) : Set Site).indicator
      (fun k => normalization g (R n)*g k))).comp (measurable_gridIndex _)
  have ht : ∀ᵐ v ∂μ, Tendsto (fun n => F n v) atTop (𝓝 (f v)) := by
    have hne : ∀ᵐ v : Space ∂volume, v ≠ 0 := by simp [ae_iff]
    filter_upwards [ae_restrict_mem measurableSet_ball,
      ae_restrict_of_ae hne] with v hv hn
    have hh := hsp v hn (fun n => gridIndex (R n) v) (gridIndex_scaled_tendsto hR tendsto_const_nhds)
    simpa only [F,cubeStep,indicator_of_mem (index_in_cube hv _)] using hh
  refine ⟨aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hF n).aestronglyMeasurable) ht, ?_⟩
  change (∫⁻ v, ‖f v‖ₑ ∂μ) < ∞
  have heq : (fun v => ‖f v‖ₑ) =ᵐ[μ] fun v => liminf (fun n => ‖F n v‖ₑ) atTop :=
    ht.mono fun v hv => hv.enorm.liminf_eq.symm
  rw [lintegral_congr_ae heq]
  apply (lintegral_liminf_le (fun n => (hF n).enorm)).trans_lt
  apply lt_of_le_of_lt (b := (1:ℝ≥0∞)) _ ENNReal.one_lt_top
  apply liminf_le_of_frequently_le'
  apply Eventually.frequently
  filter_upwards [hR.eventually_ge_atTop 1] with n hn
  exact (lintegral_mono' Measure.restrict_le_self (fun _ => le_rfl)).trans
    (cubeStep_mass hg (by omega) (hχ n)).le

theorem offOrigin_locallyIntegrable {g : Site → ℝ} (hg : ∀ k, 0 ≤ g k)
    {R : ℕ → ℕ} (hR : Tendsto R atTop atTop) (hχ : ∀ n, 0<susceptibility g (R n))
    {f : Space → ℝ} (hf : ContinuousOn f {0}ᶜ) (hsp : OffOriginLimit g R f) :
    LocallyIntegrable f := by
  intro x
  by_cases hx : x=0
  · subst x
    exact ⟨_,Metric.ball_mem_nhds _ zero_lt_one, offOrigin_integrableOn_ball hg hR hχ hsp⟩
  · have hi := hf.integrableAt_nhdsWithin (μ := (volume : Measure Space))
      isOpen_compl_singleton.measurableSet hx
    rwa [isOpen_compl_singleton.nhdsWithin_eq hx] at hi

end IsingScaling.Packet
end
end

/-! Source 26 · MathlibProbe.IsingAnnularCompactness. -/
section
/-! Extraction of a common moving-site profile from compact annular
control of the lattice correlations. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace IsingScaling.Packet
open IsingRotation

private theorem all_bound_of_eventual {W : ℕ → ℝ} (h : ∃ B, ∀ᶠ n in atTop, ‖W n‖≤B) :
    ∃ B, ∀ n, ‖W n‖ ≤ B := by
  obtain ⟨B,N,hN⟩ := h.imp (fun _ => eventually_atTop.1)
  refine ⟨max B 0+∑ i ∈ Finset.range N, ‖W i‖,fun n => ?_⟩
  by_cases hn : n<N
  · have hb := Finset.single_le_sum (s := Finset.range N) (f := fun i => ‖W i‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr hn)
    linarith [le_max_right B 0]
  · have hs : 0≤∑ i ∈ Finset.range N, ‖W i‖ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    linarith [hN n (le_of_not_gt hn),le_max_left B 0]

/-- A single subsequence works at all nonzero real points, including
arbitrary varying lattice sites tending to each point. -/
theorem extract_of_site_oscillation {g : Site → ℝ} {R : ℕ → ℕ} (hR : Tendsto R atTop atTop)
    (hval : ∀ x : Space, x ≠ 0 → ∃ B : ℝ, ∀ᶠ n in atTop,
      ‖normalization g (R n)*g (gridIndex (R n) x)‖ ≤ B)
    (hosc : ∀ x : Space, x ≠ 0 → ∀ ε : ℝ, 0<ε → ∃ δ : ℝ, 0<δ ∧ ∀ᶠ n in atTop,
      ∀ k l : Site, dist (scaledSite (R n) k) x < δ → dist (scaledSite (R n) l) x < δ →
      dist (normalization g (R n)*g k) (normalization g (R n)*g l)<ε) :
    ∃ (u : ℕ → ℕ) (f : Space → ℝ), StrictMono u ∧ OffOriginLimit g (R ∘ u) f := by
  let X := ({0}ᶜ : Set Space)
  let : Nonempty X := ⟨⟨xyz 1 0 0,by
    intro hh
    have e := congrArg (fun s : Space => s 0) (mem_singleton_iff.mp hh)
    norm_num [xyz] at e⟩⟩
  obtain ⟨d,hd⟩ := TopologicalSpace.exists_dense_seq X
  let L (n : ℕ) (x : Space) := normalization g (R n)*g (gridIndex (R n) x)
  choose B hB using fun i : ℕ => all_bound_of_eventual (W := fun n => L n (d i).val)
    (hval _ (d i).2)
  have hK := isCompact_univ_pi (fun i => isCompact_Icc (a := -B i) (b := B i))
  obtain ⟨l,_,u,hu,hlim⟩ := hK.tendsto_subseq (x := fun n i => L n (d i).val) (by
    intro n i _
    exact abs_le.mp (hB i n))
  have hcoord (i) : Tendsto (fun j => L (u j) (d i).val) atTop (𝓝 (l i)) :=
    (tendsto_pi_nhds.1 hlim) i
  have hnear (x : Space) (hx : x≠0) {ε : ℝ} (hε : 0<ε) :
      ∃ i : ℕ, ∀ᶠ j in atTop, dist (L (u j) x) (l i) < ε := by
    obtain ⟨δ,hδ,h⟩ := hosc x hx (ε/2) (half_pos hε)
    obtain ⟨i,hdi⟩ := Metric.denseRange_iff.1 hd (⟨x,hx⟩ : X) (δ/2) (half_pos hδ)
    refine ⟨i,?_⟩
    have hr := hR.comp hu.tendsto_atTop
    have hx' := Metric.tendsto_nhds.1 (gridIndex_scaled_tendsto (v := fun _ => x) hr tendsto_const_nhds) δ hδ
    have hd' := Metric.tendsto_nhds.1 (gridIndex_scaled_tendsto (v := fun _ => (d i).val)
      hr tendsto_const_nhds) (δ/2) (half_pos hδ)
    filter_upwards [hu.tendsto_atTop.eventually h,hx',hd',Metric.tendsto_nhds.1 (hcoord i) (ε/2)
      (half_pos hε)] with j hj hxj hdj hlj
    change dist x (d i).val < δ/2 at hdi
    have hdiag : dist (d i).val x < δ/2 := (dist_comm x (d i).val) ▸ hdi
    change dist (scaledSite (R (u j)) (gridIndex (R (u j)) (d i).val)) (d i).val < δ/2 at hdj
    have hk : dist (scaledSite (R (u j)) (gridIndex (R (u j)) (d i).val)) x < δ := by
      exact (dist_triangle _ (d i).val _).trans_lt (by linarith)
    have hdist : dist (L (u j) x) (L (u j) (d i).val) < ε/2 := hj _ _ hxj hk
    exact (dist_triangle _ (L (u j) (d i).val) _).trans_lt (by linarith)
  let f x := limUnder atTop fun j => L (u j) x
  refine ⟨u,f,hu,?_⟩
  intro x hx q hq
  have hcs : CauchySeq (fun j => L (u j) x) := Metric.cauchySeq_iff.2 (by
    intro ε he
    obtain ⟨i,hi⟩ := hnear x hx (half_pos he)
    obtain ⟨M,hM⟩ := eventually_atTop.1 hi
    refine ⟨M,fun m hm n hn => ?_⟩
    exact (dist_triangle _ (l i) _).trans_lt (by linarith [hM m hm, hM n hn, dist_comm (l i) (L (u n) x)]))
  apply hcs.tendsto_limUnder.congr_dist
  apply Metric.tendsto_nhds.2
  intro ε he
  obtain ⟨δ,hδ,ho⟩ := hosc x hx ε he
  have hq₀ := gridIndex_scaled_tendsto (v:= fun _ => x) (hR.comp hu.tendsto_atTop) tendsto_const_nhds
  filter_upwards [hu.tendsto_atTop.eventually ho,Metric.tendsto_nhds.1 hq₀ δ hδ,
    Metric.tendsto_nhds.1 hq δ hδ] with j hj hj₀ hj₁
  simpa [Real.dist_eq,abs_of_nonneg (dist_nonneg (α:=ℝ))] using hj _ _ hj₀ hj₁

end IsingScaling.Packet
end
end

/-! Source 27 · MathlibProbe.IsingLatticePathCompactness. -/
section
/-! Coordinate telescoping on the actual lattice mesh. -/
noncomputable section
open Set Filter
open scoped Topology
namespace IsingScaling.Packet

private lemma int_line_bound (F : ℤ → ℝ) (a b : ℤ) (C : ℝ)
    (h : ∀ j ∈ Icc (min a b) (max a b), dist (F j) (F (j+1)) ≤ C) :
    dist (F a) (F b) ≤ |(a:ℝ)-(b:ℝ)| * C := by
  have aux (l u : ℤ) (hlu : l≤u)
      (hs : ∀ j ∈ Icc l u, dist (F j) (F (j+1)) ≤ C) : dist (F l) (F u) ≤ ((u:ℝ)-l)*C := by
    have H (m : ℕ) : l+(m:ℤ)≤u → dist (F l) (F (l+(m:ℤ))) ≤ (m:ℝ)*C := by
      induction m with
      | zero => simp
      | succ m ih =>
        intro hm
        have h₀ : l+(m:ℤ)≤u := by omega
        have h₁ := hs (l+(m:ℤ)) ⟨by omega,h₀⟩
        have ht := dist_triangle (F l) (F (l+(m:ℤ))) (F (l+(m:ℤ)+1))
        rw [Nat.cast_succ, Nat.cast_succ, ←add_assoc]
        nlinarith [ih h₀]
    have he : (((u-l).toNat:ℕ):ℤ)=u-l := Int.toNat_of_nonneg (sub_nonneg.mpr hlu)
    have hev : (((u-l).toNat:ℕ):ℝ)=(u:ℝ)-l := by exact_mod_cast he
    simpa only [he,hev,add_sub_cancel] using H (u-l).toNat (by omega)
  rcases le_total a b with hab|hab
  · have H := aux a b hab (by simpa [min_eq_left hab,max_eq_right hab] using h)
    have hh : (a:ℝ)≤b := by exact_mod_cast hab
    simpa [abs_of_nonpos (sub_nonpos.mpr hh)] using H
  · have H := aux b a hab (by simpa [min_eq_right hab,max_eq_left hab] using h)
    have hh : (b:ℝ)≤a := by exact_mod_cast hab
    simpa [abs_of_nonneg (sub_nonneg.mpr hh),dist_comm (F a)] using H

private def boxWord (k l : Site) (i : Fin 3) (z : ℤ) : Site := fun j =>
  if j < i then l j else if j = i then z else k j

/-- The monotone coordinate path never leaves the smallest axis-aligned
box joining the two integer sites. -/
theorem grid_box_telescoping (F : Site → ℝ) (k l : Site) (C : ℝ)
    (hs : ∀ z : Site, (∀ j, z j ∈ Icc (min (k j) (l j)) (max (k j) (l j))) →
      ∀ i, dist (F z) (F (Function.update z i (z i+1))) ≤ C) :
    dist (F k) (F l) ≤ (∑ i, |(k i:ℝ)-(l i:ℝ)|)*C := by
  let p := boxWord k l
  have hh (i : Fin 3) :
      dist (F (p i (k i))) (F (p i (l i))) ≤ |(k i:ℝ)-(l i:ℝ)| * C := by
    apply int_line_bound (fun z => F (p i z)) (k i) (l i) C
    intro u hu
    have hb (j : Fin 3) : p i u j ∈ Icc (min (k j) (l j)) (max (k j) (l j)) := by
      dsimp only [p,boxWord]
      split_ifs with h hi
      · exact ⟨min_le_right ..,le_max_right ..⟩
      · exact hi ▸ hu
      · exact ⟨min_le_left ..,le_max_left ..⟩
    have he : Function.update (p i u) i (p i u i+1) = p i (u+1) := by
      funext j
      by_cases hij : j=i
      · subst j; simp [p,boxWord]
      · simp [p,boxWord,hij]
    exact he ▸ hs _ hb i
  have h0 : p 0 (k 0) = k := by ext j; fin_cases j <;> rfl
  have h1 : p 1 (k 1) = p 0 (l 0) := by ext j; fin_cases j <;> rfl
  have h2 : p 2 (k 2) = p 1 (l 1) := by ext j; fin_cases j <;> rfl
  have h3 : p 2 (l 2) = l := by ext j; fin_cases j <;> rfl
  have hA := hh 0; have hB := hh 1; have hC := hh 2
  rw [h0] at hA
  rw [h1] at hB
  rw [h2,h3] at hC
  rw [Fin.sum_univ_three]
  linarith [dist_triangle (F k) (F (p 0 (l 0))) (F (p 1 (l 1))),
    dist_triangle (F k) (F (p 1 (l 1))) (F l)]

private theorem grid_between {a b z : ℤ} {q r δ : ℝ} (hr : 0<r)
    (hz : z ∈ Icc (min a b) (max a b))
    (ha : |(a:ℝ)/r-q| < δ) (hb : |(b:ℝ)/r-q| < δ) : |(z:ℝ)/r-q| < δ := by
  have A := abs_lt.mp ha
  have B := abs_lt.mp hb
  refine abs_lt.mpr ?_
  rcases le_total a b with hab|hab
  · have H : a ≤ z ∧ z ≤ b := by simpa [min_eq_left hab,max_eq_right hab] using hz
    have hl : (a:ℝ)/r ≤ (z:ℝ)/r := by gcongr; exact_mod_cast H.1
    have hu : (z:ℝ)/r ≤ (b:ℝ)/r := by gcongr; exact_mod_cast H.2
    constructor <;> linarith
  · have H : b ≤ z ∧ z ≤ a := by simpa [min_eq_right hab,max_eq_left hab] using hz
    have hl : (b:ℝ)/r ≤ (z:ℝ)/r := by gcongr; exact_mod_cast H.1
    have hu : (z:ℝ)/r ≤ (a:ℝ)/r := by gcongr; exact_mod_cast H.2
    constructor <;> linarith

/-- Macroscopic compactness from bounds on physical primitive lattice
edges. Coordinatewise control of the neighborhood ensures the
telescoping path remains inside the region where that bound holds. -/
theorem extract_of_coordinate_bounds {g : Site → ℝ} {R : ℕ → ℕ} (hR : Tendsto R atTop atTop)
    (hval : ∀ x : Space, x ≠ 0 → ∃ B : ℝ, ∀ᶠ n in atTop,
      ‖normalization g (R n)*g (gridIndex (R n) x)‖ ≤ B)
    (hgrad : ∀ x : Space, x ≠ 0 → ∃ r C : ℝ, 0<r ∧ 0≤C ∧ ∀ᶠ n in atTop,
      ∀ z : Site, (∀ j, |(scaledSite (R n) z) j-x j| < r) → ∀ i : Fin 3,
        dist (normalization g (R n)*g z) (normalization g (R n)*g (Function.update z i (z i+1)))
          ≤ C/(R n:ℝ)) :
    ∃ (u : ℕ → ℕ) (f : Space → ℝ), StrictMono u ∧ OffOriginLimit g (R ∘ u) f := by
  apply extract_of_site_oscillation hR hval
  intro x hx ε he
  obtain ⟨r,C,hr,hC,hgrad'⟩ := hgrad x hx
  let δ := min r (ε/(8*(C+1)))
  have hδ : 0<δ := lt_min hr (by positivity)
  have hδr : δ≤r := min_le_left ..
  have hδε := (le_div_iff₀ (show 0<8*(C+1) by positivity)).mp (min_le_right r (ε/(8*(C+1))))
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hR.eventually_ge_atTop 1,hgrad'] with n hn hG
  intro k l hk hl
  let t : ℝ := R n
  have ht : 0<t := by dsimp [t]; exact_mod_cast (show 0<R n by omega)
  have hc (a : Site) (ha : dist (scaledSite (R n) a) x < δ) (i : Fin 3) :
      |(a i:ℝ)/t-x i| < δ := (PiLp.norm_apply_le (scaledSite (R n) a-x) i).trans_lt (by
        simpa only [dist_eq_norm] using ha)
  have hlength (i : Fin 3) : |(k i:ℝ)-(l i:ℝ)| ≤ 2*δ*t := by
    apply (div_le_iff₀ ht).mp
    rw [←abs_of_pos ht,←abs_div,sub_div]
    have hl' := hc l hl i
    rw [abs_sub_comm] at hl'
    exact (abs_sub_le _ (x i) _).trans (by linarith [hc k hk i])
  have hs := grid_box_telescoping (fun z => normalization g (R n)*g z) k l (C/t)
    (fun z hz => hG z (fun j => (grid_between ht (hz j) (hc k hk j) (hc l hl j)).trans_le hδr))
  calc
    _ ≤ _ := hs
    _ ≤ (6*δ*t)*(C/t) := by
      apply mul_le_mul_of_nonneg_right _ (div_nonneg hC ht.le)
      rw [Fin.sum_univ_three]
      linarith [hlength 0,hlength 1,hlength 2]
    _ = 6*δ*C := by field_simp
    _ < ε := by
      change δ*(8*(C+1)) ≤ ε at hδε
      nlinarith [mul_nonneg hδ.le hC]


end IsingScaling.Packet
end
end

/-! Source 28 · MathlibProbe.IsingPacketCoordinates. -/
section
/-! Exact change of variables for physical axial and oblique packets. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Matrix ENNReal
namespace IsingScaling.Packet
open IsingRotation

/-- Coordinates are ordered as (normal time, transverse x, transverse y). -/
def packetChart (d : Bool) : (ℝ × ℝ × ℝ) ≃L[ℝ] Space :=
  LinearEquiv.toContinuousLinearEquiv
  { toFun := fun v => packetVector d v.1 v.2.1 v.2.2
    invFun := fun w => if d then ((w 0-w 1)/4,(w 0+w 1)/2,w 2) else
      ((w 0)/2,w 1,w 2)
    map_add' := by
      intro u v
      cases d <;> ext i <;> fin_cases i <;> simp [packetVector,xyz] <;> ring
    map_smul' := by
      intro r v
      cases d <;> ext i <;> fin_cases i <;> simp [packetVector,xyz] <;> ring
    left_inv := by
      intro v
      cases d <;> ext <;> simp [packetVector,xyz]
      ring
    right_inv := by
      intro v
      cases d <;> ext i <;> fin_cases i <;> simp [packetVector,xyz] <;> ring }

@[simp] theorem packetChart_apply (d : Bool) (v : ℝ×ℝ×ℝ) :
    packetChart d v = packetVector d v.1 v.2.1 v.2.2 := rfl

private theorem coordVolume : MeasurePreserving (fun a : ℝ×ℝ×ℝ => ![a.1,a.2.1,a.2.2]) := by
  let e₃ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  let e₂ := MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)
  let e := e₃.trans ((MeasurableEquiv.refl ℝ).prodCongr e₂)
  have h₃ : MeasurePreserving e₃ := volume_preserving_piFinSuccAbove _ _
  have h₂ : MeasurePreserving e₂ := volume_preserving_piFinTwo _
  have he : MeasurePreserving e :=
    ((MeasurePreserving.id volume).prod h₂).comp h₃
  have eq : (fun a : ℝ×ℝ×ℝ => ![a.1,a.2.1,a.2.2]) = e.symm := by
    funext a
    apply e.injective
    rw [e.apply_symm_apply]
    rfl
  rw [eq]
  exact he.symm

private def coordsM (d : Bool) : Matrix (Fin 3) (Fin 3) ℝ :=
  if d then !![2,1,0;-2,1,0;0,0,1] else !![2,0,0;0,1,0;0,0,1]

/-- Pushforward factors of Lebesgue volume are 1/4 in the face-diagonal
chart and 1/2 in the axial chart. -/
theorem packetChart_volume (d : Bool) : MeasurePreserving (packetChart d) volume
    ((if d then (4:ℝ≥0∞)⁻¹ else (2:ℝ≥0∞)⁻¹) • volume) := by
  let F := Matrix.toLin' (coordsM d)
  let c := if d then (4:ℝ≥0∞)⁻¹ else (2:ℝ≥0∞)⁻¹
  have hd : LinearMap.det F = if d then 4 else 2 := by
    rw [show LinearMap.det F = Matrix.det (coordsM d) from LinearMap.det_toLin' _, Matrix.det_fin_three]
    cases d
    · change (2:ℝ)*1*1-2*0*0-0*0*1+0*0*0+0*0*0-0*1*0 = 2
      norm_num
    · change (2:ℝ)*1*1-2*0*0-1*(-2)*1+1*0*0+0*(-2)*0-0*1*0 = 4
      norm_num
  have hf : MeasurePreserving F volume (c • volume) := by
    refine ⟨F.continuous_of_finiteDimensional.measurable, ?_⟩
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume (f := F) (by rw [hd]; cases d <;> norm_num)]
    rw [hd]
    cases d <;> norm_num [c, ENNReal.ofReal_div_of_pos, ENNReal.ofReal_inv_of_pos]
  have hs := PiLp.volume_preserving_toLp (Fin 3)
  have hq : MeasurePreserving (@WithLp.toLp 2 (Fin 3 → ℝ)) (c • volume) (c • volume) :=
    ⟨hs.measurable, by rw [Measure.map_smul, hs.map_eq]⟩
  have heq : (fun a : ℝ×ℝ×ℝ => WithLp.toLp 2 (F ![a.1,a.2.1,a.2.2])) = packetChart d := by
    funext a
    cases d <;> ext i <;> fin_cases i <;>
      simp [F,coordsM,Matrix.toLin'_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_three,
        packetVector,xyz] <;> ring
  rw [← heq]
  exact hq.comp (hf.comp coordVolume)

theorem locallyIntegrable_packetChart {f : Space → ℝ} (hf : LocallyIntegrable f)
    (d : Bool) : LocallyIntegrable (f ∘ packetChart d) := by
  rw [locallyIntegrable_iff]
  intro K hK
  let S := packetChart d '' K
  have hS : IsCompact S := hK.image (packetChart d).continuous
  have hi : Integrable (S.indicator f) :=
    (integrable_indicator_iff hS.measurableSet).2 (hf.integrableOn_isCompact hS)
  have hj := (packetChart_volume d).integrable_comp_of_integrable
    (hi.smul_measure (c := if d then (4:ℝ≥0∞)⁻¹ else (2:ℝ≥0∞)⁻¹) (by cases d <;> norm_num))
  apply hj.integrableOn.congr_fun _ hK.measurableSet
  intro v hv
  exact indicator_of_mem (mem_image_of_mem (packetChart d) hv) f


end IsingScaling.Packet
end
end

/-! Source 29 · MathlibProbe.PacketQuadrature. -/
section
/-! Finite point packets approximate every continuous two-point kernel on
a common compact transverse support, with signed quadrature coefficients
independent of the positive separation used by the kernel. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology NNReal

namespace IsingRotation.Quadrature

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

omit [MetricSpace X] [CompactSpace X] [BorelSpace X] in
private theorem integrate_cells (q : SimpleFunc X X) (μ : Measure X) (f g : X → ℝ)
    (hf : Integrable f μ) :
    (∫ x, f x * g (q x) ∂μ) = ∑ i ∈ q.range, (∫ x in q ⁻¹' {i}, f x ∂μ) * g i := by
  classical
  let F (i : X) := (q ⁻¹' {i}).indicator fun x => f x * g i
  have hrep (x : X) : f x * g (q x) = ∑ i ∈ q.range, F i x := by
    rw [Finset.sum_eq_single (q x)]
    · simp [F]
    · intro i _ hi
      simp [F, hi.symm]
    · intro hx
      exact (hx (q.mem_range_self x)).elim
  simp_rw [hrep]
  rw [integral_finset_sum _ (fun i _ => (hf.mul_const (g i)).indicator (q.measurableSet_fiber i))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_indicator (q.measurableSet_fiber i), integral_mul_const]

theorem exists_signed_packet_quadrature [Nonempty X] (μ : Measure X) [SFinite μ]
    (f : X → ℝ) (hf : Integrable f μ) (hfm : Measurable f) :
    ∃ (S : ℕ → Finset X) (c : ℕ → X → ℝ), ∀ K : C(X × X, ℝ),
      Tendsto (fun n => ∑ i ∈ S n, ∑ j ∈ S n, c n i * c n j * K (i,j)) atTop
        (𝓝 (∫ p : X × X, f p.1 * f p.2 * K p ∂μ.prod μ)) := by
  classical
  let x₀ := Classical.arbitrary X
  let q (n : ℕ) : SimpleFunc X X := SimpleFunc.approxOn id measurable_id univ x₀ (mem_univ _) n
  have hq (x : X) : Tendsto (fun n => q n x) atTop (𝓝 x) :=
    SimpleFunc.tendsto_approxOn measurable_id (mem_univ _) (by simp)
  let c (n : ℕ) (i : X) := ∫ x in q n ⁻¹' {i}, f x ∂μ
  refine ⟨fun n => (q n).range, c, ?_⟩
  intro K
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn K.continuous.continuousOn
  have hb (p : X×X) := hB p (mem_univ _)
  let G (n : ℕ) (p : X × X) := f p.1 * f p.2 * K (q n p.1,q n p.2)
  let bnd (p : X × X) := ‖f p.1‖ * ‖f p.2‖ * B
  have hi : Integrable bnd (μ.prod μ) := (hf.norm.mul_prod hf.norm).mul_const _
  have hm (n : ℕ) : Measurable (G n) :=
    (hfm.comp measurable_fst).mul (hfm.comp measurable_snd) |>.mul
      (K.continuous.measurable.comp (((q n).measurable.comp measurable_fst).prodMk
        ((q n).measurable.comp measurable_snd)))
  have hbound (n : ℕ) : ∀ p, ‖G n p‖ ≤ bnd p := by
    intro p
    simp only [G,bnd,norm_mul]
    exact mul_le_mul_of_nonneg_left (hb _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have heq (n : ℕ) : (∫ p, G n p ∂μ.prod μ) =
      ∑ i ∈ (q n).range, ∑ j ∈ (q n).range, c n i*c n j*K (i,j) := by
    rw [integral_prod _ (hi.mono' (hm n).aestronglyMeasurable (ae_of_all _ (hbound n)))]
    have hin (x : X) : (∫ y, G n (x,y) ∂μ) =
        f x * ∑ j ∈ (q n).range, c n j * K (q n x,j) := by
      change (∫ y, f x * f y * K (q n x,q n y) ∂μ) = _
      simp_rw [mul_assoc, integral_const_mul, integrate_cells (q n) μ f
        (fun j => K (q n x,j)) hf]
      rfl
    simp_rw [hin, integrate_cells (q n) μ f
      (fun i => ∑ j ∈ (q n).range, c n j * K (i,j)) hf]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Finset.mul_sum, c, mul_assoc]
  simp_rw [← heq]
  apply tendsto_integral_of_dominated_convergence bnd (fun n => (hm n).aestronglyMeasurable)
    hi (fun n => ae_of_all _ (hbound n))
  apply ae_of_all
  intro p
  exact (K.continuous.continuousAt.tendsto.comp ((hq p.1).prodMk_nhds (hq p.2))).const_mul _

/-- A positive energy spectrum for all finite signed point packets gives
a positive energy spectrum for their compactly smeared autocorrelation. -/
theorem exists_smooth_packet_laplace [Nonempty X] (μ : Measure X) [SFinite μ]
    (f : X → ℝ) (hf : Integrable f μ) (hfm : Measurable f)
    (K : Laplace.Time → C(X × X, ℝ))
    (hfinite : ∀ (S : Finset X) (c : X → ℝ), ∃ ρ : Measure ℝ≥0, ∀ t : Laplace.Time,
      Integrable (fun E : ℝ≥0 => Real.exp (-t.val*E)) ρ ∧
      (∫ E : ℝ≥0, Real.exp (-t.val*E) ∂ρ) =
        ∑ i ∈ S, ∑ j ∈ S, c i*c j*K t (i,j)) :
    ∃ ρ : Measure ℝ≥0, ∀ t : Laplace.Time,
      Integrable (fun E : ℝ≥0 => Real.exp (-t.val*E)) ρ ∧
      (∫ E : ℝ≥0, Real.exp (-t.val*E) ∂ρ) =
        ∫ p : X×X, f p.1*f p.2*K t p ∂μ.prod μ := by
  obtain ⟨S,c,h⟩ := exists_signed_packet_quadrature μ f hf hfm
  choose σ hσ using fun n : ℕ => hfinite (S n) (c n)
  apply Laplace.exists_laplace_measure_of_laplace_limits σ _
    (fun n t => (hσ n t).1)
  intro t
  simpa only [fun n => (hσ n t).2] using h (K t)

end IsingRotation.Quadrature
end
end

/-! Source 30 · MathlibProbe.IsingSmoothPackets. -/
section
/-! Compact transverse smearing of the original lattice packet spectrum
on a coordinate normal and on a face-diagonal normal. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology NNReal
namespace IsingScaling.Packet
open IsingRotation

/-- The packet autocorrelation obtained by integration over two copies of
a compact transverse support has a positive Laplace spectrum on t>0.
The signed test function and transverse coordinates may vary arbitrarily
within their stated integrability and continuity classes. -/
theorem compactTimePacket_laplace_of_source {g : Site → ℝ} {R : ℕ → ℕ} {delay : ℕ} (src : NormalizedPacketSource g R delay) (hR : Tendsto R atTop atTop)
    {f : Space → ℝ} (hf : ContinuousOn f {0}ᶜ) (hsp : OffOriginLimit g R f) (d : Bool)
    {X : Type} [MetricSpace X] [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [SFinite μ] (φ : X → ℝ) (hφ : Integrable φ μ) (hm : Measurable φ)
    (x y : X → ℝ) (hx : Continuous x) (hy : Continuous y) :
    ∃ ρ : Measure ℝ≥0, ∀ t : ℝ, 0 < t →
      Integrable (fun E : ℝ≥0 => Real.exp (-t*E)) ρ ∧
      (∫ E : ℝ≥0, Real.exp (-t*E) ∂ρ) = ∫ p : X×X,
        φ p.1 * φ p.2 * f (packetVector d t (x p.1-x p.2) (y p.1-y p.2)) ∂μ.prod μ := by
  let K (t : Laplace.Time) : C(X×X,ℝ) :=
    ⟨fun p => f (packetVector d t (x p.1-x p.2) (y p.1-y p.2)), by
      apply hf.comp_continuous _ (fun p => packetVector_ne d t.2 _ _)
      cases d <;> apply continuous_xyz <;> fun_prop⟩
  obtain ⟨ρ,hρ⟩ := Quadrature.exists_smooth_packet_laplace μ φ hφ hm K (by
    intro S c
    obtain ⟨σ,hσ⟩ := finiteTimePacket_laplace_of_moments src.moments src.cube_pos hR hf hsp d (ι := ↥S)
      (fun i => c i) (fun i => x i) (fun i => y i)
    refine ⟨σ, fun t => ⟨(hσ t t.2).1, (hσ t t.2).2.trans ?_⟩⟩
    calc
      _ = ∑ i : ↥S, ∑ j ∈ S, c i*c j*K t (i,j) := by
        apply Finset.sum_congr rfl
        intro i _
        exact Finset.sum_coe_sort S (fun j => c i*c j*K t (i,j))
      _ = _ := Finset.sum_coe_sort S (fun i => ∑ j ∈ S, c i*c j*K t (i,j)))
  exact ⟨ρ, fun t ht => hρ ⟨t,ht⟩⟩

/-- Specialization to the free Ising two-point kernel. -/
theorem compactTimePacket_laplace {β : ℝ} {g : Site → ℝ} (hβ : 0 ≤ β)
    (hg : IsFreeTwoPoint β g) {R : ℕ → ℕ} (hR : Tendsto R atTop atTop)
    {f : Space → ℝ} (hf : ContinuousOn f {0}ᶜ) (hsp : OffOriginLimit g R f) (d : Bool)
    {X : Type} [MetricSpace X] [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [SFinite μ] (φ : X → ℝ) (hφ : Integrable φ μ) (hm : Measurable φ)
    (x y : X → ℝ) (hx : Continuous x) (hy : Continuous y) :
    ∃ ρ : Measure ℝ≥0, ∀ t : ℝ, 0 < t →
      Integrable (fun E : ℝ≥0 => Real.exp (-t*E)) ρ ∧
      (∫ E : ℝ≥0, Real.exp (-t*E) ∂ρ) = ∫ p : X×X,
        φ p.1 * φ p.2 * f (packetVector d t (x p.1-x p.2) (y p.1-y p.2)) ∂μ.prod μ :=
  compactTimePacket_laplace_of_source (normalizedPacketSource_of_free hβ hg R) hR hf hsp d μ φ hφ hm x y hx hy



/-- In particular, the physical packet may be specified directly by a
compactly supported real test on the entire transverse coordinate plane. -/
theorem planeTimePacket_laplace_of_source {g : Site → ℝ} {R : ℕ → ℕ} {delay : ℕ} (src : NormalizedPacketSource g R delay) (hR : Tendsto R atTop atTop)
    {f : Space → ℝ} (hf : ContinuousOn f {0}ᶜ) (hsp : OffOriginLimit g R f) (d : Bool)
    (φ : ℝ×ℝ → ℝ) (hφ : Continuous φ) (hsupp : HasCompactSupport φ) :
    ∃ ρ : Measure ℝ≥0, ∀ t : ℝ, 0 < t →
      Integrable (fun E : ℝ≥0 => Real.exp (-t*E)) ρ ∧
      (∫ E : ℝ≥0, Real.exp (-t*E) ∂ρ) =
      ∫ p : (ℝ×ℝ)×(ℝ×ℝ), φ p.1 * φ p.2 *
        f (packetVector d t (p.1.1-p.2.1) (p.1.2-p.2.2)) := by
  let K : Set (ℝ×ℝ) := tsupport φ ∪ {0}
  have hK : IsCompact K := (show IsCompact (tsupport φ) from hsupp).union isCompact_singleton
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let : Nonempty K := ⟨⟨0,Or.inr (mem_singleton _)⟩⟩
  let μ := (volume : Measure (ℝ×ℝ)).comap ((↑) : K → ℝ×ℝ)
  have emb := MeasurableEmbedding.subtype_coe hK.measurableSet
  let : IsFiniteMeasureOnCompacts μ :=
    IsFiniteMeasureOnCompacts.comap' volume continuous_subtype_val emb
  have hpres : MeasurePreserving ((↑) : K → ℝ×ℝ) μ (volume.restrict K) :=
    ⟨measurable_subtype_coe, map_comap_subtype_coe hK.measurableSet volume⟩
  have htest := hφ.comp (continuous_subtype_val (p := (· ∈ K)))
  obtain ⟨ρ,hρ⟩ := compactTimePacket_laplace_of_source src hR hf hsp d μ _
    (htest.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) htest.measurable
    (fun v => v.val.1) (fun v => v.val.2)
    (continuous_fst.comp continuous_subtype_val) (continuous_snd.comp continuous_subtype_val)
  refine ⟨ρ, fun t ht => ⟨(hρ t ht).1, (hρ t ht).2.trans ?_⟩⟩
  let F (p : (ℝ×ℝ)×(ℝ×ℝ)) := φ p.1 * φ p.2 *
        f (packetVector d t (p.1.1-p.2.1) (p.1.2-p.2.2))
  calc
    _ = ∫ p, F p ∂(volume.restrict K).prod (volume.restrict K) :=
      (hpres.prod hpres).integral_comp (emb.prodMap emb) F
    _ = ∫ p, F p := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro p hp
      by_cases hx : p.1 ∈ K
      · have hy : p.2 ∉ tsupport φ := fun h => hp ⟨hx,Or.inl h⟩
        simp [F, image_eq_zero_of_notMem_tsupport hy]
      · have hh : p.1 ∉ tsupport φ := fun h => hx (Or.inl h)
        simp [F, image_eq_zero_of_notMem_tsupport hh]

/-- Specialization to the free Ising two-point kernel. -/
theorem planeTimePacket_laplace {β : ℝ} {g : Site → ℝ} (hβ : 0 ≤ β)
    (hg : IsFreeTwoPoint β g) {R : ℕ → ℕ} (hR : Tendsto R atTop atTop)
    {f : Space → ℝ} (hf : ContinuousOn f {0}ᶜ) (hsp : OffOriginLimit g R f) (d : Bool)
    (φ : ℝ×ℝ → ℝ) (hφ : Continuous φ) (hsupp : HasCompactSupport φ) :
    ∃ ρ : Measure ℝ≥0, ∀ t : ℝ, 0 < t →
      Integrable (fun E : ℝ≥0 => Real.exp (-t*E)) ρ ∧
      (∫ E : ℝ≥0, Real.exp (-t*E) ∂ρ) =
      ∫ p : (ℝ×ℝ)×(ℝ×ℝ), φ p.1 * φ p.2 *
        f (packetVector d t (p.1.1-p.2.1) (p.1.2-p.2.2)) :=
  planeTimePacket_laplace_of_source (normalizedPacketSource_of_free hβ hg R) hR hf hsp d φ hφ hsupp



/-- Reflection of both transverse coordinates preserves a fixed normal
displacement. For an oblique normal this is the signed permutation
(a,b,c) ↦ (-b,-a,-c) of the original spins. -/
theorem packet_transverse_swap_of_cubic {g : Site → ℝ} (hcub : CubicKernel g)
    {R : ℕ → ℕ} (hR : Tendsto R atTop atTop) {f : Space → ℝ}
    (hsp : OffOriginLimit g R f) (d : Bool) {t : ℝ} (ht : 0<t)
    (x₁ x₂ y₁ y₂ : ℝ) :
    f (packetVector d t (x₁-x₂) (y₁-y₂)) =
      f (packetVector d t (x₂-x₁) (y₂-y₁)) := by
  have swap (k : ℕ) (a b u v : ℤ) :
      g (packetSite d k (b-a) (v-u)) = g (packetSite d k (a-b) (u-v)) := by
    cases d
    · let T := signedPerm (Equiv.refl _) (fun i => decide (i ≠ 0))
      have he : T (packetSite false k (a-b) (u-v)) = packetSite false k (b-a) (v-u) := by
        funext i
        fin_cases i
        · rfl
        · change -(a-b) = b-a
          ring
        · change -(u-v) = v-u
          ring
      rw [← he]
      exact hcub _ _ _
    · let T := signedPerm (Equiv.swap 0 1) (fun _ => true)
      have he : T (packetSite true k (a-b) (u-v)) = packetSite true k (b-a) (v-u) := by
        funext i
        fin_cases i
        · change -(a-b-(2*k:ℕ)) = b-a+(2*k:ℕ)
          ring
        · change -(a-b+(2*k:ℕ)) = b-a-(2*k:ℕ)
          ring
        · change -(u-v) = v-u
          ring
      rw [← he]
      exact hcub _ _ _
  have h₁ := hsp _ (packetVector_ne d ht _ _) _ (packetSite_tendsto hR d ht x₁ x₂ y₁ y₂)
  have h₂ := hsp _ (packetVector_ne d ht _ _) _ (packetSite_tendsto hR d ht x₂ x₁ y₂ y₁)
  apply tendsto_nhds_unique h₁
  exact h₂.congr' (Eventually.of_forall fun n => congrArg ((normalization g (R n)) * ·)
    (swap _ _ _ _ _))

/-- Specialization to the free Ising two-point kernel. -/
theorem packet_transverse_swap {β : ℝ} {g : Site → ℝ} (hg : IsFreeTwoPoint β g)
    {R : ℕ → ℕ} (hR : Tendsto R atTop atTop) {f : Space → ℝ}
    (hsp : OffOriginLimit g R f) (d : Bool) {t : ℝ} (ht : 0<t)
    (x₁ x₂ y₁ y₂ : ℝ) :
    f (packetVector d t (x₁-x₂) (y₁-y₂)) =
      f (packetVector d t (x₂-x₁) (y₂-y₁)) :=
  packet_transverse_swap_of_cubic (freeLimit_signedPerm hg) hR hsp d ht x₁ x₂ y₁ y₂

end IsingScaling.Packet
end
end

/-! Source 31 · MathlibProbe.IsingComplexPackets. -/
section
/-! Hermitian transverse packets from the real Ising packet spectrum. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology NNReal ComplexConjugate
namespace IsingScaling.Packet
open IsingRotation

private abbrev Plane := ℝ × ℝ

/-- Equality under the original cubic normal reflection also identifies
negative normal times, with both transverse coordinates fixed. -/
theorem packet_normal_reflect_of_cubic {g : Site → ℝ} (hcub : CubicKernel g)
    {R : ℕ → ℕ} (hR : Tendsto R atTop atTop) {f : Space → ℝ}
    (hsp : OffOriginLimit g R f) (d : Bool) {t : ℝ} (ht : 0<t) (x y : ℝ) :
    f (packetVector d (-t) x y) = f (packetVector d t x y) := by
  let p : Equiv.Perm (Fin 3) := if d then Equiv.swap 0 1 else Equiv.refl _
  let s (i : Fin 3) := !d && decide (i=0)
  let T := cubicMotion p s
  have hT : T (packetVector d t x y) = packetVector d (-t) x y := by
    cases d
    · ext i
      fin_cases i
      · change -(2*t) = 2*(-t)
        ring
      · rfl
      · rfl
    · ext i
      fin_cases i
      · change x-2*t = x+2*(-t)
        ring
      · change x+2*t = x-2*(-t)
        ring
      · rfl
  let q (n : ℕ) := packetSite d ⌊t*R n⌋₊
    (roundPoint (R n) x-roundPoint (R n) 0) (roundPoint (R n) y-roundPoint (R n) 0)
  have hq : Tendsto (fun n => scaledSite (R n) (q n)) atTop (𝓝 (packetVector d t x y)) := by
    simpa only [sub_zero] using packetSite_tendsto hR d ht x 0 y 0
  have hq' := T.continuous.continuousAt.tendsto.comp hq
  have hs' : Tendsto (fun n => scaledSite (R n) (signedPerm p s (q n))) atTop
        (𝓝 (T (packetVector d t x y))) := by
    simpa only [Function.comp_def, T, cubicMotion_scaledSite] using hq'
  have hn : T (packetVector d t x y) ≠ 0 := by
    intro hz
    apply packetVector_ne d ht x y
    apply T.injective
    simpa using hz
  rw [←hT]
  apply tendsto_nhds_unique (hsp _ hn _ hs')
  simpa only [hcub p s] using hsp _ (packetVector_ne d ht x y) q hq

/-- Specialization to the free Ising two-point kernel. -/
theorem packet_normal_reflect {β : ℝ} {g : Site → ℝ} (hg : IsFreeTwoPoint β g)
    {R : ℕ → ℕ} (hR : Tendsto R atTop atTop) {f : Space → ℝ}
    (hsp : OffOriginLimit g R f) (d : Bool) {t : ℝ} (ht : 0<t) (x y : ℝ) :
    f (packetVector d (-t) x y) = f (packetVector d t x y) :=
  packet_normal_reflect_of_cubic (freeLimit_signedPerm hg) hR hsp d ht x y

/-- A modulated complex transverse test produces an actual positive-time
Laplace measure. Transverse exchange follows from a signed permutation
of the physical lattice spins in both permitted normal geometries. -/
theorem complexPlaneTimePacket_laplace_of_source {g : Site → ℝ} {R : ℕ → ℕ} {delay : ℕ} (src : NormalizedPacketSource g R delay) (hR : Tendsto R atTop atTop)
    {f : Space → ℝ} (hf : ContinuousOn f {0}ᶜ) (hsp : OffOriginLimit g R f) (d : Bool)
    (φ : ℝ×ℝ → ℂ) (hφ : Continuous φ) (hsupp : HasCompactSupport φ) :
    ∃ ρ : Measure ℝ≥0, ∀ t : ℝ, 0 < t →
      Integrable (fun E : ℝ≥0 => Real.exp (-t*E)) ρ ∧
      ((∫ E : ℝ≥0, Real.exp (-t*E) ∂ρ : ℝ) : ℂ) =
      ∫ p : (ℝ×ℝ)×(ℝ×ℝ), conj (φ p.1) * φ p.2 *
        (f (packetVector d t (p.1.1-p.2.1) (p.1.2-p.2.2)) : ℂ) := by
  let U : Plane → ℝ := fun p => (φ p).re
  let V : Plane → ℝ := fun p => (φ p).im
  have hU : HasCompactSupport U := hsupp.comp_left (g := Complex.re) rfl
  have hV : HasCompactSupport V := hsupp.comp_left (g := Complex.im) rfl
  obtain ⟨ρ,hρ⟩ := planeTimePacket_laplace_of_source src hR hf hsp d U (Complex.continuous_re.comp hφ) hU
  obtain ⟨σ,hσ⟩ := planeTimePacket_laplace_of_source src hR hf hsp d V (Complex.continuous_im.comp hφ) hV
  refine ⟨ρ+σ,?_⟩
  intro t ht
  refine ⟨(hρ t ht).1.add_measure (hσ t ht).1, ?_⟩
  let K (p : Plane×Plane) := f (packetVector d t (p.1.1-p.2.1) (p.1.2-p.2.2))
  have hK : Continuous K := by
    apply hf.comp_continuous _ (fun p => packetVector_ne d ht _ _)
    cases d <;> apply continuous_xyz <;> fun_prop
  let J (p : Plane×Plane) := conj (φ p.1) * φ p.2 * (K p : ℂ)
  have hJs (p : Plane×Plane) : conj (J p) = J p.swap := by
    have hsym : K p = K p.swap := packet_transverse_swap_of_cubic src.cubic hR hsp d ht _ _ _ _
    simp [J, hsym, mul_comm]
  have hreal : ((∫ p, J p).re : ℂ) = ∫ p, J p := by
    apply Complex.conj_eq_iff_re.mp
    refine (integral_conj (f := J) (μ := volume)).symm.trans ?_
    simp_rw [hJs]
    exact integral_prod_swap J
  let JI (H : Plane → ℝ) (p : Plane×Plane) := H p.1 * H p.2 * K p
  have hJI (H : Plane → ℝ) (hH : Continuous H) (hHS : HasCompactSupport H) :
      Integrable (JI H) := by
    apply ((hH.comp continuous_fst).mul (hH.comp continuous_snd) |>.mul hK).integrable_of_hasCompactSupport
    apply HasCompactSupport.intro (IsCompact.prod hHS hHS)
    intro p hn
    by_cases h : p.1 ∈ tsupport H
    · have hh : p.2 ∉ tsupport H := fun hh => hn ⟨h,hh⟩
      simp [image_eq_zero_of_notMem_tsupport hh]
    · simp [image_eq_zero_of_notMem_tsupport h]
  have hJ : Integrable J := by
    have hc : Continuous J := by unfold J; fun_prop
    apply hc.integrable_of_hasCompactSupport
    apply HasCompactSupport.intro (IsCompact.prod hsupp hsupp)
    intro p hn
    by_cases h : p.1 ∈ tsupport φ
    · have hh : p.2 ∉ tsupport φ := fun hh => hn ⟨h,hh⟩
      simp [J, image_eq_zero_of_notMem_tsupport hh]
    · simp [J, image_eq_zero_of_notMem_tsupport h]
  have hre (p : Plane×Plane) : (J p).re = JI U p + JI V p := by
    simp [J, JI, U, V, Complex.mul_re]
    ring
  refine Eq.trans ?_ hreal
  apply congrArg Complex.ofReal
  rw [integral_add_measure (hρ t ht).1 (hσ t ht).1, (hρ t ht).2, (hσ t ht).2]
  change (∫ p, JI U p) + (∫ p, JI V p) = (∫ p, J p).re
  rw [← integral_add (hJI U (Complex.continuous_re.comp hφ) hU)
      (hJI V (Complex.continuous_im.comp hφ) hV)]
  calc
    _ = ∫ p, (J p).re := integral_congr_ae (ae_of_all _ fun p => (hre p).symm)
    _ = _ := integral_re hJ

/-- Specialization to the free Ising two-point kernel. -/
theorem complexPlaneTimePacket_laplace {β : ℝ} {g : Site → ℝ} (hβ : 0 ≤ β)
    (hg : IsFreeTwoPoint β g) {R : ℕ → ℕ} (hR : Tendsto R atTop atTop)
    {f : Space → ℝ} (hf : ContinuousOn f {0}ᶜ) (hsp : OffOriginLimit g R f) (d : Bool)
    (φ : ℝ×ℝ → ℂ) (hφ : Continuous φ) (hsupp : HasCompactSupport φ) :
    ∃ ρ : Measure ℝ≥0, ∀ t : ℝ, 0 < t →
      Integrable (fun E : ℝ≥0 => Real.exp (-t*E)) ρ ∧
      ((∫ E : ℝ≥0, Real.exp (-t*E) ∂ρ : ℝ) : ℂ) =
      ∫ p : (ℝ×ℝ)×(ℝ×ℝ), conj (φ p.1) * φ p.2 *
        (f (packetVector d t (p.1.1-p.2.1) (p.1.2-p.2.2)) : ℂ) :=
  complexPlaneTimePacket_laplace_of_source (normalizedPacketSource_of_free hβ hg R) hR hf hsp d φ hφ hsupp



/-- The Fourier time pairing can therefore use the same physical complex
packet almost everywhere on the entire real line. -/
theorem complexPlaneTimePacket_abs_laplace_of_source {g : Site → ℝ} {R : ℕ → ℕ} {delay : ℕ} (src : NormalizedPacketSource g R delay) (hR : Tendsto R atTop atTop)
    {f : Space → ℝ} (hf : ContinuousOn f {0}ᶜ) (hsp : OffOriginLimit g R f) (d : Bool)
    (φ : ℝ×ℝ → ℂ) (hφ : Continuous φ) (hsupp : HasCompactSupport φ) :
    ∃ ρ : Measure ℝ≥0, ∀ t : ℝ, t ≠ 0 →
      Integrable (fun E : ℝ≥0 => Real.exp (-|t| * E)) ρ ∧
      ((∫ E : ℝ≥0, Real.exp (-|t| * E) ∂ρ : ℝ) : ℂ) =
      ∫ p : (ℝ×ℝ)×(ℝ×ℝ), conj (φ p.1) * φ p.2 *
        (f (packetVector d t (p.1.1-p.2.1) (p.1.2-p.2.2)) : ℂ) := by
  obtain ⟨ρ,hρ⟩ := complexPlaneTimePacket_laplace_of_source src hR hf hsp d φ hφ hsupp
  refine ⟨ρ,fun t ht => ⟨(hρ |t| (abs_pos.mpr ht)).1, (hρ |t| (abs_pos.mpr ht)).2.trans ?_⟩⟩
  rcases lt_or_gt_of_ne ht with hn | hp
  · apply integral_congr_ae
    apply ae_of_all
    intro p
    have hh := packet_normal_reflect_of_cubic src.cubic hR hsp d (neg_pos.mpr hn)
      (p.1.1-p.2.1) (p.1.2-p.2.2)
    rw [neg_neg] at hh
    simpa only [abs_of_neg hn] using congrArg
      (fun a : ℝ => conj (φ p.1) * φ p.2 * (a:ℂ)) hh.symm
  · rw [abs_of_pos hp]

/-- Specialization to the free Ising two-point kernel. -/
theorem complexPlaneTimePacket_abs_laplace {β : ℝ} {g : Site → ℝ} (hβ : 0 ≤ β)
    (hg : IsFreeTwoPoint β g) {R : ℕ → ℕ} (hR : Tendsto R atTop atTop)
    {f : Space → ℝ} (hf : ContinuousOn f {0}ᶜ) (hsp : OffOriginLimit g R f) (d : Bool)
    (φ : ℝ×ℝ → ℂ) (hφ : Continuous φ) (hsupp : HasCompactSupport φ) :
    ∃ ρ : Measure ℝ≥0, ∀ t : ℝ, t ≠ 0 →
      Integrable (fun E : ℝ≥0 => Real.exp (-|t| * E)) ρ ∧
      ((∫ E : ℝ≥0, Real.exp (-|t| * E) ∂ρ : ℝ) : ℂ) =
      ∫ p : (ℝ×ℝ)×(ℝ×ℝ), conj (φ p.1) * φ p.2 *
        (f (packetVector d t (p.1.1-p.2.1) (p.1.2-p.2.2)) : ℂ) :=
  complexPlaneTimePacket_abs_laplace_of_source (normalizedPacketSource_of_free hβ hg R) hR hf hsp d φ hφ hsupp



end IsingScaling.Packet
end
end

/-! Source 32 · MathlibProbe.IsingPacketTimeIntegrability. -/
section
/-! A three-dimensional locally integrable physical density gives the
energy-weighted integrability required by the one-dimensional normal
Fourier theorem, including packets adjacent to time zero. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ComplexConjugate NNReal
namespace IsingScaling.Packet
open IsingRotation

private abbrev P₂ := ℝ × ℝ
private abbrev T₃ := ℝ × P₂

private theorem packet_pullback_locallyIntegrable (F : T₃ → ℝ) (hF : LocallyIntegrable F) :
    LocallyIntegrable (fun p : ℝ × P₂ × P₂ => F (p.1,p.2.1-p.2.2)) := by
  let T (p : ℝ × P₂ × P₂) : T₃ × P₂ := ((p.1,p.2.1-p.2.2),p.2.2)
  have hT : Continuous T := by unfold T; fun_prop
  have hP : MeasurePreserving T :=
    (volume_preserving_prodAssoc.symm).comp
      ((MeasurePreserving.id (volume : Measure ℝ)).prod
        (measurePreserving_sub_prod (volume : Measure P₂) volume))
  rw [locallyIntegrable_iff]
  intro K hK
  let S := (fun p => (T p).1) '' K
  let U := (fun p => (T p).2) '' K
  have hS : IsCompact S := hK.image (continuous_fst.comp hT)
  have hU : IsCompact U := hK.image (continuous_snd.comp hT)
  have h₁ : Integrable (S.indicator F) :=
    (integrable_indicator_iff hS.measurableSet).2 (hF.integrableOn_isCompact hS)
  have h₂ : Integrable (U.indicator (fun _ => (1:ℝ))) :=
    (integrable_indicator_iff hU.measurableSet).2 (integrableOn_const hU.measure_lt_top.ne)
  have hi := hP.integrable_comp_of_integrable (h₁.mul_prod h₂)
  apply hi.integrableOn.congr_fun _ hK.measurableSet
  intro p hp
  change S.indicator F (T p).1 * U.indicator (fun _ => (1:ℝ)) (T p).2 = _
  rw [indicator_of_mem (mem_image_of_mem _ hp), indicator_of_mem (mem_image_of_mem _ hp), mul_one]

private def timeCut (t : ℝ) := max 0 (min 1 (2-|t|))

private theorem timeCut_one {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) : timeCut t = 1 := by
  simp [timeCut,abs_of_pos ht.1,min_eq_left (show 1 ≤ 2-t by linarith [ht.2])]

private theorem timeCut_out {t : ℝ} (ht : t ∉ Icc (-2:ℝ) 2) : timeCut t = 0 := by
  have hh : 2 < |t| := by
    by_contra! hb
    exact ht (abs_le.mp hb)
  simp [timeCut,min_eq_right (show 2-|t| ≤ 1 by linarith),
    max_eq_left (show 2-|t| ≤ 0 by linarith)]

/-- Local L¹ in three-dimensional space passes to local time L¹ for the
actual Hermitian autocorrelation, through the volume-preserving
transverse difference map and a compact continuous cutoff in time. -/
theorem physical_packet_integrableOn_unit {f : Space → ℝ} (hloc : LocallyIntegrable f)
    (d : Bool) (φ : P₂ → ℂ) (hφ : Continuous φ) (hs : HasCompactSupport φ) :
    IntegrableOn (fun t : ℝ => ∫ p : P₂ × P₂, conj (φ p.1) * φ p.2 *
      (f (packetVector d t (p.1.1-p.2.1) (p.1.2-p.2.2)) : ℂ)) (Ioc 0 1) := by
  let L (w : ℝ × P₂ × P₂) := f (packetChart d (w.1,w.2.1-w.2.2))
  have hL : LocallyIntegrable L :=
    packet_pullback_locallyIntegrable _ (locallyIntegrable_packetChart hloc d)
  let χ (w : ℝ × P₂ × P₂) : ℂ := (timeCut w.1 : ℂ) * conj (φ w.2.1) * φ w.2.2
  have hc : Continuous χ := by unfold χ timeCut; fun_prop
  have hsχ : HasCompactSupport χ := by
    apply HasCompactSupport.intro ((isCompact_Icc (a := (-2:ℝ)) (b := 2)).prod (IsCompact.prod hs hs))
    intro w hw
    by_cases ht : w.1 ∈ Icc (-2:ℝ) 2
    · by_cases hx : w.2.1 ∈ tsupport φ
      · have hy : w.2.2 ∉ tsupport φ := fun hy => hw ⟨ht,hx,hy⟩
        simp [χ,image_eq_zero_of_notMem_tsupport hy]
      · simp [χ,image_eq_zero_of_notMem_tsupport hx]
    · simp [χ,timeCut_out ht]
  have hi := (hL.integrable_smul_right_of_hasCompactSupport hc hsχ).integral_prod_left
  apply hi.integrableOn.congr_fun _ measurableSet_Ioc
  intro t ht
  apply integral_congr_ae
  apply ae_of_all
  intro p
  simp [L,χ,timeCut_one ht,mul_comm]
  exact Complex.real_smul

/-- Positive energy spectrum of the lattice limit, with finite inverse
linear energy weight and the complete two-sided physical packet. -/
theorem complexPlaneTimePacket_weighted_of_source {g : Site → ℝ} {R : ℕ → ℕ} {delay : ℕ} (src : NormalizedPacketSource g R delay) (hR : Tendsto R atTop atTop)
    {f : Space → ℝ} (hf : ContinuousOn f {0}ᶜ) (hsp : OffOriginLimit g R f)
    (hloc : LocallyIntegrable f) (d : Bool) (φ : P₂ → ℂ)
    (hφ : Continuous φ) (hs : HasCompactSupport φ) :
    ∃ ρ : Measure ℝ≥0, Integrable PacketFourier.weight ρ ∧ ∀ t : ℝ, t ≠ 0 →
      PacketFourier.packet ρ t =
        ∫ p : P₂ × P₂, conj (φ p.1) * φ p.2 *
          (f (packetVector d t (p.1.1-p.2.1) (p.1.2-p.2.2)) : ℂ) := by
  obtain ⟨ρ,hρ⟩ := complexPlaneTimePacket_abs_laplace_of_source src hR hf hsp d φ hφ hs
  let J (t : ℝ) := ∫ p : P₂ × P₂, conj (φ p.1) * φ p.2 *
        (f (packetVector d t (p.1.1-p.2.1) (p.1.2-p.2.2)) : ℂ)
  have hJ : IntegrableOn J (Ioc (0:ℝ) 1) := physical_packet_integrableOn_unit hloc d φ hφ hs
  refine ⟨ρ, PacketFourier.integrable_weight_of_time_correlation (fun t => (J t).re) hJ.re ?_, ?_⟩
  · intro t ht
    have h := hρ t ht.ne'
    have he := congrArg Complex.re h.2
    exact ⟨by simpa [abs_of_pos ht] using h.1, by simpa [abs_of_pos ht,J] using he⟩
  · intro t ht
    simpa only [PacketFourier.packet,integral_complex_ofReal,neg_mul,mul_comm (|t|)] using
      (hρ t ht).2

/-- Specialization to the free Ising two-point kernel. -/
theorem complexPlaneTimePacket_weighted {β : ℝ} {g : Site → ℝ} (hβ : 0 ≤ β)
    (hg : IsFreeTwoPoint β g) {R : ℕ → ℕ} (hR : Tendsto R atTop atTop)
    {f : Space → ℝ} (hf : ContinuousOn f {0}ᶜ) (hsp : OffOriginLimit g R f)
    (hloc : LocallyIntegrable f) (d : Bool) (φ : P₂ → ℂ)
    (hφ : Continuous φ) (hs : HasCompactSupport φ) :
    ∃ ρ : Measure ℝ≥0, Integrable PacketFourier.weight ρ ∧ ∀ t : ℝ, t ≠ 0 →
      PacketFourier.packet ρ t =
        ∫ p : P₂ × P₂, conj (φ p.1) * φ p.2 *
          (f (packetVector d t (p.1.1-p.2.1) (p.1.2-p.2.2)) : ℂ) :=
  complexPlaneTimePacket_weighted_of_source (normalizedPacketSource_of_free hβ hg R) hR hf hsp hloc d φ hφ hs


end IsingScaling.Packet
end
end

/-! Source 33 · MathlibProbe.TransversePacketLocalization. -/
section
/-! Real transverse packet localization at positive normal frequency.
The fixed packet shape can have unbounded Fourier support. -/
open MeasureTheory Filter
open scoped Topology
noncomputable section
namespace IsingRotation

def planeFrequency (α ω t z : ℝ) : Space3 :=
  xyz (ω * Real.cos α - t * Real.sin α) (ω * Real.sin α + t * Real.cos α) z

theorem norm_planeFrequency_sq (α ω t z : ℝ) :
    ‖planeFrequency α ω t z‖^2 = ω^2 + t^2 + z^2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  change (ω * Real.cos α - t * Real.sin α)^2 +
    (ω * Real.sin α + t * Real.cos α)^2 + z^2 = _
  linear_combination (ω^2+t^2) * Real.sin_sq_add_cos_sq α

theorem le_norm_planeFrequency (α ω t z : ℝ) :
    ω ≤ ‖planeFrequency α ω t z‖ := by
  nlinarith [norm_nonneg (planeFrequency α ω t z), norm_planeFrequency_sq α ω t z,
    sq_nonneg t, sq_nonneg z]

def BoundedAwayFromOrigin (C : Space3 → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ p : Space3, ε ≤ ‖p‖ → ‖C p‖ ≤ B

def packetAverage (κ : Measure (ℝ × ℝ)) (C : Space3 → ℝ)
    (α ω t z : ℝ) (n : ℕ) : ℝ :=
  ∫ v, C (planeFrequency α ω (t + (1/((n:ℝ)+1))*v.1) (z + (1/((n:ℝ)+1))*v.2)) ∂κ

theorem packetAverage_tendsto (κ : Measure (ℝ × ℝ)) [IsProbabilityMeasure κ]
    (C : Space3 → ℝ) (hc : ContinuousOn C {0}ᶜ) (hB : BoundedAwayFromOrigin C)
    (α ω t z : ℝ) (hω : 0 < ω) :
    Tendsto (packetAverage κ C α ω t z) atTop (𝓝 (C (planeFrequency α ω t z))) := by
  obtain ⟨B, hB'⟩ := hB ω hω
  let f (u : ℝ × ℝ) := C (planeFrequency α ω u.1 u.2)
  have hf : Continuous f := by
    apply hc.comp_continuous (continuous_xyz
      (continuous_const.sub (continuous_fst.mul continuous_const))
      (continuous_const.add (continuous_fst.mul continuous_const)) continuous_snd)
    intro v
    exact norm_pos_iff.mp (hω.trans_le (le_norm_planeFrequency α ω v.1 v.2))
  let τ (n : ℕ) := 1/((n:ℝ)+1)
  have hτ : Tendsto τ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hh := tendsto_integral_of_dominated_convergence (μ := κ)
    (F := fun n (v : ℝ × ℝ) => f (t+τ n*v.1, z+τ n*v.2))
    (f := fun _ => f (t,z)) (fun _ => B)
    (fun n => (hf.comp (by fun_prop)).aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ fun v =>
      hB' _ (le_norm_planeFrequency _ _ _ _)) (by
      apply ae_of_all
      intro v
      apply hf.continuousAt.tendsto.comp
      rw [nhds_prod_eq]
      apply Filter.Tendsto.prodMk
      · simpa using (hτ.mul_const v.1).const_add t
      · simpa using (hτ.mul_const v.2).const_add z)
  change Tendsto (fun n : ℕ => ∫ v : ℝ × ℝ, f (t + τ n*v.1, z + τ n*v.2) ∂κ)
    atTop (𝓝 (f (t,z)))
  simpa only [integral_const, probReal_univ, one_smul] using hh

end IsingRotation
end
end

/-! Source 34 · MathlibProbe.AngularRealProfiles. -/
section
/-! The real change of variables from the log-radius average AS-5 to the
transverse Stieltjes profile in AS-6. Angles are measured from the chart's
normal; the real overlap uses the open first quadrant. -/

open MeasureTheory ProbabilityTheory
open scoped Real NNReal
noncomputable section
namespace IsingRotation

def smoothingWidth (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
def smoothingVariance (n : ℕ) : ℝ≥0 := ⟨(smoothingWidth n)^2, sq_nonneg _⟩
def gaussianRate (n : ℕ) : ℝ := (2 * (smoothingVariance n : ℝ))⁻¹
def gaussianFactor (n : ℕ) : ℝ := (Real.sqrt (2 * π * (smoothingVariance n : ℝ)))⁻¹

theorem gaussianRate_pos (n : ℕ) : 0 < gaussianRate n := by
  change 0 < (2 * (1 / ((n:ℝ)+1))^2)⁻¹
  positivity

/-- Coordinates for transverse length exp(w) and positive normal length
exp(w) q in the coordinate frame rotated through α. -/
def transverseValue (C : Space3 → ℝ) (z α w q : ℝ) : ℝ :=
  C (xyz (Real.exp w * (q * Real.cos α - Real.sin α))
         (Real.exp w * (q * Real.sin α + Real.cos α)) z)

theorem continuous_transverseValue {C : Space3 → ℝ} (hc : ContinuousOn C {0}ᶜ)
    {z : ℝ} (hz : z ≠ 0) (α q : ℝ) :
    Continuous (fun w => transverseValue C z α w q) := by
  apply hc.comp_continuous (continuous_xyz (Real.continuous_exp.mul continuous_const)
      (Real.continuous_exp.mul continuous_const) continuous_const)
  exact fun _ => xyz_nonzero hz

theorem transverseValue_log_sin (C : Space3 → ℝ) (z α u v : ℝ)
    (hs : 0 < Real.sin u) :
    transverseValue C z α (v + Real.log (Real.sin u)) (Real.cos u / Real.sin u) =
    circleValue C z (Real.exp v) (α + u) := by
  unfold transverseValue circleValue
  rw [Real.exp_add, Real.exp_log hs, Real.cos_add, Real.sin_add]
  congr 2 <;> field_simp [hs.ne']

private theorem gaussian_affine_map (n : ℕ) (m : ℝ) :
    (gaussianReal 0 1).map (fun u : ℝ => m + smoothingWidth n * u) =
      gaussianReal m (smoothingVariance n) := by
  rw [show (fun u : ℝ => m + smoothingWidth n * u) =
      (m + ·) ∘ (smoothingWidth n * ·) by rfl,
    ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
    gaussianReal_map_const_add]
  simp [smoothingVariance]


/-- Exact normalized Gaussian integral with the original covariance values.
The pointwise spectral representation enters only after this equality. -/
theorem logAverage_gaussian_chart {C : Space3 → ℝ} (hc : ContinuousOn C {0}ᶜ)
    {z : ℝ} (hz : z ≠ 0) (a α u : ℝ) (n : ℕ) (hs : 0 < Real.sin u) :
    logAverage (gaussianReal 0 1) C z a (α+u) n =
      gaussianFactor n * ∫ w : ℝ,
        Real.exp (-(gaussianRate n)*(w-(a+Real.log (Real.sin u)))^2) *
        transverseValue C z α w (Real.cos u / Real.sin u) := by
  let m := a + Real.log (Real.sin u)
  let F := fun w => transverseValue C z α w (Real.cos u / Real.sin u)
  have hF : Continuous F := continuous_transverseValue hc hz _ _
  have hv : smoothingVariance n ≠ 0 := by
    apply ne_of_gt
    change 0 < (⟨(smoothingWidth n)^2, sq_nonneg _⟩ : ℝ≥0)
    change (0 : ℝ) < (smoothingWidth n)^2
    dsimp [smoothingWidth]
    positivity
  calc logAverage (gaussianReal 0 1) C z a (α+u) n =
      ∫ v : ℝ, F (m + smoothingWidth n * v) ∂gaussianReal 0 1 := by
        apply integral_congr_ae
        apply ae_of_all
        intro v
        dsimp only [F, m]
        rw [show a + Real.log (Real.sin u) + smoothingWidth n * v =
          (a + smoothingWidth n * v) + Real.log (Real.sin u) by ring,
          transverseValue_log_sin C z α u _ hs]
        rfl
    _ = ∫ w : ℝ, F w ∂gaussianReal m (smoothingVariance n) := by
      rw [← gaussian_affine_map n m, integral_map (by fun_prop) hF.aestronglyMeasurable]
    _ = _ := by
      rw [integral_gaussianReal_eq_integral_smul hv, ← integral_const_mul]
      apply integral_congr_ae
      apply ae_of_all
      intro w
      dsimp only [F, m, gaussianPDFReal, gaussianFactor, gaussianRate, smul_eq_mul]
      rw [mul_assoc]
      congr 2
      congr 1
      ring

end IsingRotation
end
end

/-! Source 35 · MathlibProbe.SchwartzMeasureRotation. -/
section
/-! Uniqueness for locally finite covariance measures from Schwartz tests.
No finite total mass or exclusion of a contact atom is required. -/

noncomputable section
open MeasureTheory
open scoped ENNReal SchwartzMap CompactlySupported ContDiff

namespace IsingScaling

abbrev CovSpace := EuclideanSpace ℝ (Fin 3)

theorem measure_eq_of_schwartz_integrals {μ ν : Measure CovSpace}
    [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure ν]
    (h : ∀ φ : 𝓢(CovSpace, ℂ), ∫ x, φ x ∂μ = ∫ x, φ x ∂ν) : μ = ν := by
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  by_contra hn
  let a := ∫ x, f x ∂μ
  let b := ∫ x, f x ∂ν
  let ε := |a - b| / 4
  have hε : 0 < ε := div_pos (abs_pos.mpr (sub_ne_zero.mpr hn)) (by norm_num)
  have : IsFiniteMeasureOnCompacts (μ + ν) :=
    ⟨fun _ hK => ENNReal.add_lt_top.mpr ⟨hK.measure_lt_top, hK.measure_lt_top⟩⟩
  obtain ⟨g, hgc, hgd, hL⟩ := f.hasCompactSupport.exist_eLpNorm_sub_le_of_continuous
    (μ + ν) (p := 1) (by simp) hε f.continuous
  have hcast : HasCompactSupport (fun x => (g x : ℂ)) := by
    simpa [HasCompactSupport, tsupport, Function.support] using hgc
  have hdiff : ContDiff ℝ ∞ (fun x => (g x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hgd
  have he := h (hcast.toSchwartzMap hdiff)
  change ∫ x, (g x : ℂ) ∂μ = ∫ x, (g x : ℂ) ∂ν at he
  rw [integral_complex_ofReal, integral_complex_ofReal, Complex.ofReal_inj] at he
  have estimate (ξ : Measure CovSpace) [IsLocallyFiniteMeasure ξ] (hle : ξ ≤ μ + ν) :
      |(∫ x, f x ∂ξ) - ∫ x, g x ∂ξ| ≤ ε := by
    have hi := (enorm_integral_le_lintegral_enorm (μ := ξ) ((f : CovSpace → ℝ) - g)).trans
      ((eLpNorm_one_eq_lintegral_enorm (μ := ξ)).symm.le.trans
        ((eLpNorm_mono_measure _ hle).trans hL))
    rw [show (∫ x, ((f : CovSpace → ℝ) - g) x ∂ξ) =
      (∫ x, f x ∂ξ) - ∫ x, g x ∂ξ from integral_sub
        (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport)
        (hgd.continuous.integrable_of_hasCompactSupport hgc)] at hi
    have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hi
    simpa [ENNReal.toReal_ofReal hε.le, Real.norm_eq_abs] using hr
  have ha := estimate μ (Measure.le_add_right le_rfl)
  have hb := estimate ν (Measure.le_add_left le_rfl)
  rw [← he] at hb
  have ht := abs_sub_le a (∫ x, g x ∂μ) b
  rw [abs_sub_comm (∫ x, g x ∂μ) b] at ht
  change |a - _| ≤ ε at ha
  change |b - _| ≤ ε at hb
  dsimp [ε] at ha hb hε
  linarith

theorem map_eq_of_rotated_schwartz {μ : Measure CovSpace} [IsLocallyFiniteMeasure μ]
    (O : CovSpace ≃ₗᵢ[ℝ] CovSpace)
    (h : ∀ φ : 𝓢(CovSpace, ℂ), ∫ x, φ (O x) ∂μ = ∫ x, φ x ∂μ) :
    μ.map O = μ := by
  have : IsFiniteMeasureOnCompacts (μ.map O) := Measure.IsFiniteMeasureOnCompacts.map μ O.toHomeomorph
  apply measure_eq_of_schwartz_integrals
  intro φ
  rw [integral_map O.continuous.measurable.aemeasurable φ.continuous.aestronglyMeasurable]
  exact h φ

end IsingScaling
end
end

/-! Source 36 · MathlibProbe.TwoPointAngularAssembly. -/
section
/-! The nine-direction argument from the analytic charts for the smoothed
fixed-spectator density through to the spatial Schwartz tests. -/
open MeasureTheory
open scoped Real Topology SchwartzMap

noncomputable section
namespace IsingRotation

/-- Data to be supplied by the Stieltjes normal-frequency representation
and the complex integral in AS-6 for each positive smoothing width. -/
def HasAngularCharts (ν : Measure ℝ) (C : Space3 → ℝ) : Prop :=
  ∀ z : ℝ, z ≠ 0 → ∀ a : ℝ, ∀ n : ℕ, ∃ H : ℤ → ℂ → ℂ,
    (∀ i, DifferentiableOn ℂ (H i) (angularStrip i)) ∧
    (∀ i (θ : ℝ), (θ : ℂ) ∈ angularStrip i → H i θ = (logAverage ν C z a θ n : ℂ)) ∧
    ∃ B : ℝ, 0 ≤ B ∧ ∀ w : ℂ, ∃ i, w ∈ angularStrip i ∧
                                            ‖H i w‖ ≤ B * Real.exp (2 * |w.im|)

theorem orthogonal_of_angularStrips (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (C : Space3 → ℝ) (hc : ContinuousOn C {0}ᶜ)
    (hbound : ∀ z : ℝ, z ≠ 0 → ∃ B : ℝ, ∀ x y, ‖C (xyz x y z)‖ ≤ B)
    (hcycle : ∀ x y z, C (xyz x y z) = C (xyz z x y))
    (hquarter : ∀ x y z, C (xyz (-y) x z) = C (xyz x y z))
    (hcharts : HasAngularCharts ν C)
    (O : Space3 ≃ₗᵢ[ℝ] Space3) (p : Space3) : C (O p) = C p := by
  apply orthogonal_of_radial C _ O p
  apply radial_of_circles C hc hcycle
  intro z hz r hr θ
  apply circleValue_eq_of_angularExtensions ν C hc hbound _ hz hr θ
  intro z hz a n
  obtain ⟨H, hd, hr, B, hB, hg⟩ := hcharts z hz a n
  let h (t : ℝ) : ℂ := logAverage ν C z a t n
  have hper : Function.Periodic h (π / 2) := by
    intro t
    unfold h logAverage
    simp only [circleValue, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two,
      mul_neg, hquarter]
  obtain ⟨F, hF, hp, hloc, hreal⟩ := glue_angularStrips H h hd hr hper
  refine ⟨F, hF, hp, ⟨B, hB, ?_⟩, hreal⟩
  intro w
  obtain ⟨i, hi, hb⟩ := hg w
  rwa [hloc i hi]


end IsingRotation
end
end

/-! Source 37 · MathlibProbe.TwoPointSpatialDensity. -/
section
/-! The final continuous-density conclusion in AS-7, including contact at zero. -/
open MeasureTheory
open scoped ENNReal Topology SchwartzMap FourierTransform ContDiff
namespace IsingRotation

/-- An invariant measure of the form cδ₀ + f dx has an invariant continuous
representative off the origin, for any finite contact coefficient. -/
theorem spatialDensity_invariant_of_map_eq
    (μ : Measure Space3) (c : ℝ≥0∞) (hc : c ≠ ⊤)
    (f : Space3 → ℝ≥0∞) (hf : Measurable f) (hfcont : ContinuousOn f {0}ᶜ)
    (hdecomp : μ = c • Measure.dirac 0 + volume.withDensity f)
    (O : Space3 ≃ₗᵢ[ℝ] Space3) (hinv : μ.map O = μ) :
    ∀ x : Space3, x ≠ 0 → f (O x) = f x := by
  classical
  have hv : (volume.withDensity f).map O = volume.withDensity f := by
    rw [hdecomp, Measure.map_add _ _ O.continuous.measurable, Measure.map_smul,
      Measure.map_dirac' O.continuous.measurable, O.map_zero] at hinv
    ext s hs
    have he := congrArg (fun m : Measure Space3 ↦ m s) hinv
    simp only [Measure.add_apply] at he
    apply (ENNReal.add_right_inj (a := (c • Measure.dirac (0 : Space3)) s) ?_).mp he
    simpa [Measure.smul_apply, Measure.dirac_apply' _ hs, Set.indicator_apply] using
      (show (if (0 : Space3) ∈ s then c else 0) ≠ ⊤ by split <;> simp_all)
  have hdensity : volume.withDensity (f ∘ O.symm) = volume.withDensity f := by
    rw [← hv]
    ext s hs
    rw [withDensity_apply _ hs, Measure.map_apply O.continuous.measurable hs,
      withDensity_apply _ (O.continuous.measurable hs)]
    have he := O.measurePreserving.setLIntegral_comp_preimage hs
      (hf.comp O.symm.continuous.measurable)
    simpa [Function.comp_def] using he.symm
  have hae := (withDensity_eq_iff_of_sigmaFinite
    (μ := (volume : Measure Space3)) (hf.comp O.symm.continuous.measurable).aemeasurable
    hf.aemeasurable).mp hdensity
  have hpt := Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae (s := ({0}ᶜ : Set Space3)) hae)
    isOpen_compl_singleton (hfcont.comp O.symm.continuous.continuousOn
      (fun x hx hzero ↦ hx (O.symm.injective (hzero.trans O.symm.map_zero.symm)))) hfcont
  intro x hx
  have hm : O x ≠ 0 := fun h ↦ hx (O.injective (h.trans O.map_zero.symm))
  simpa using (hpt hm).symm

/-- Spatial symmetry transfers to the continuous Fourier density.  The
local integrability is on the Fourier side; the value at zero is arbitrary. -/
theorem fourierDensity_invariant_of_map_eq {μ : Measure Space3} {C : Space3 → ℝ}
    (hF : HasTwoPointFourierDensity μ C) (hL : LocallyIntegrable C volume)
    (hC : ContinuousOn C {0}ᶜ) (O : Space3 ≃ₗᵢ[ℝ] Space3) (hO : μ.map O = μ)
    (p : Space3) : C (O p) = C p := by
  have hL' : LocallyIntegrable (C ∘ O.symm) volume := by
    apply locallyIntegrable_iff.mpr
    intro K hK
    exact (O.symm.measurePreserving.integrableOn_image O.symm.toHomeomorph.measurableEmbedding).mp
      (hL.integrableOn_isCompact (hK.image O.symm.continuous))
  have hvol (φ : 𝓢(Space3, ℂ)) :
      (∫ p, (C (O.symm p) : ℂ) * φ p) = ∫ p, (C p : ℂ) * φ p := by
    let ψ := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ O.toContinuousLinearEquiv φ
    have hcomp (x : Space3) : (𝓕 ψ) x = (𝓕 φ) (O x) :=
      Real.fourier_comp_linearIsometry O (φ : Space3 → ℂ) x
    calc
      _ = ∫ p, (C (O.symm (O p)) : ℂ) * φ (O p) :=
        (O.measurePreserving.integral_comp O.toHomeomorph.measurableEmbedding
          (fun v : Space3 ↦ (C (O.symm v) : ℂ) * φ v)).symm
      _ = ∫ p, (C p : ℂ) * ψ p := by simp [ψ]
      _ = ∫ x, (𝓕 ψ) x ∂μ := (hF ψ).symm
      _ = ∫ x, (𝓕 φ) x ∂μ.map O := by
        simp only [hcomp]
        exact (integral_map O.continuous.measurable.aemeasurable
          (𝓕 φ).continuous.aestronglyMeasurable).symm
      _ = _ := by rw [hO, hF φ]
  have hae : C ∘ O.symm =ᵐ[volume] C := by
    apply ae_eq_of_integral_contDiff_smul_eq hL' hL
    intro g hg hgc
    have hgcc : HasCompactSupport (Complex.ofRealCLM ∘ g) := hgc.comp_left rfl
    have hgd : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
    have he := hvol (hgcc.toSchwartzMap hgd)
    change (∫ p, (C (O.symm p) : ℂ) * (g p : ℂ)) = (∫ p, (C p : ℂ) * (g p : ℂ)) at he
    apply Complex.ofReal_injective
    simpa only [Function.comp_apply,
      smul_eq_mul, mul_comm (g _), ← Complex.ofReal_mul, integral_complex_ofReal] using he
  have hpt := Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae (s := ({0}ᶜ : Set Space3)) hae)
    isOpen_compl_singleton (hC.comp O.symm.continuous.continuousOn
      (fun x hx hzero ↦ hx (O.symm.injective (hzero.trans O.symm.map_zero.symm)))) hC
  by_cases hp : p = 0
  · simp [hp]
  · have hm : O p ≠ 0 := fun h ↦ hp (O.injective (h.trans O.map_zero.symm))
    simpa using (hpt hm).symm

end IsingRotation
end
