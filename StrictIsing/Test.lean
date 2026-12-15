import StrictIsing.Current

/-! A direct finite-sum version of the last contradiction in Spin §4.
The lattice reflection and sampled test estimates are explicit inputs. -/
open Filter Finset
open scoped Topology
noncomputable section
namespace StrictIsing

/-- All four quantities have already been divided by the appropriate powers
of h. The norm on the triple side only has to be bounded. -/
theorem reflected_zero {mixed single triple : ℕ → ℝ} {C : ℝ}
    (hs : Tendsto single atTop (𝓝 0))
    (htriple : ∀ᶠ n in atTop, triple n ≤ C)
    (hn : ∀ᶠ n in atTop, 0 ≤ single n)
    (hrp : ∀ᶠ n in atTop, mixed n ^ 2 ≤ single n * triple n) :
    Tendsto mixed atTop (𝓝 0) := by
  have hsq : Tendsto (fun n => mixed n ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds (show Tendsto (fun n => single n * C) atTop (𝓝 0) from
        by simpa using hs.mul_const C) (Eventually.of_forall (fun n => sq_nonneg _)) ?_
    filter_upwards [htriple, hn, hrp] with n ht ha hr
    exact hr.trans (mul_le_mul_of_nonneg_left ht ha)
  have ha : Tendsto (fun n => |mixed n|) atTop (𝓝 0) := by
    simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] using hsq.sqrt
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using ha.neg) ha
    (fun n => neg_abs_le _) (fun n => le_abs_self _)

/-- A patch of a test supported strictly on one side of a separating plane.
"pairings" denotes the sum of the three disconnected contributions. -/
structure Patch (deficit : ℕ → ℝ) where
  mixed : ℕ → ℝ
  single : ℕ → ℝ
  triple : ℕ → ℝ
  pairings : ℕ → ℝ
  C : ℝ
  split : ∀ᶠ n in atTop, deficit n = (pairings n - mixed n) / 2
  harmonic : Tendsto single atTop (𝓝 0)
  disconnected : Tendsto pairings atTop (𝓝 0)
  wick : ∀ᶠ n in atTop, triple n ≤ C
  nonneg : ∀ᶠ n in atTop, 0 ≤ single n
  reflected : ∀ᶠ n in atTop, mixed n ^ 2 ≤ single n * triple n

theorem Patch.vanish {d : ℕ → ℝ} (p : Patch d) : Tendsto d atTop (𝓝 0) := by
  have hm := reflected_zero p.harmonic p.wick p.nonneg p.reflected
  exact (show Tendsto (fun n => (p.pairings n - p.mixed n) / 2) atTop (𝓝 0) by
    simpa using (p.disconnected.sub hm).div_const 2).congr' (p.split.mono fun _ h => h.symm)

/-- The nonnegative part of the uncut test has mass at least A on the
core. Its negative tail contributes at most E, as does removal of the axis.
Weights include the mesh volume. Sites outside the finite support contribute zero. -/
structure TestData {V : Type*} (D : ℕ → V → ℝ) (core : ℕ → Finset V)
    (c : ℝ) where
  support : ℕ → Finset V
  pos : ℕ → V → ℝ
  tail : ℕ → V → ℝ
  error : ℕ → ℝ
  patch : Fin 4 → ℕ → ℝ
  A : ℝ
  E : ℝ
  gap : 2 * E < c * A
  patches : ∀ i, Patch (patch i)
  included : ∀ᶠ n in atTop, core n ⊆ support n
  weights : ∀ᶠ n in atTop, ∀ x ∈ support n, 0 ≤ pos n x
  mass : ∀ᶠ n in atTop, A ≤ ∑ x ∈ core n, pos n x
  distant : ∀ᶠ n in atTop, (∑ x ∈ support n, tail n x * D n x) ≤ E
  axis : ∀ᶠ n in atTop, -E ≤ error n
  split : ∀ᶠ n in atTop, (∑ i, patch i n) =
    (∑ x ∈ support n, pos n x * D n x) - (∑ x ∈ support n, tail n x * D n x) + error n

theorem TestData.impossible {V : Type*} {D : ℕ → V → ℝ} {core : ℕ → Finset V}
    {c : ℝ} (t : TestData D core c) (hc : 0 < c)
    (hn : ∀ᶠ n in atTop, ∀ x, 0 ≤ D n x)
    (hl : ∀ᶠ n in atTop, ∀ x ∈ core n, c ≤ D n x) : False := by
  have hv : Tendsto (fun n => ∑ i, t.patch i n) atTop (𝓝 0) := by
    simpa using tendsto_finset_sum (univ : Finset (Fin 4))
      (fun i _ => (t.patches i).vanish)
  have hev : ∀ᶠ n in atTop, t.A * c - 2 * t.E ≤ ∑ i, t.patch i n := by
    filter_upwards [t.included, t.weights, t.mass, t.distant, t.axis, t.split, hn, hl]
      with n hsub hw hm hd ha he hnn hll
    have low : t.A * c ≤ ∑ x ∈ t.support n, t.pos n x * D n x := by
      calc
        _ ≤ (∑ x ∈ core n, t.pos n x) * c := mul_le_mul_of_nonneg_right hm hc.le
        _ = ∑ x ∈ core n, t.pos n x * c := sum_mul ..
        _ ≤ ∑ x ∈ core n, t.pos n x * D n x :=
          sum_le_sum (fun x hx => mul_le_mul_of_nonneg_left (hll x hx) (hw x (hsub hx)))
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub
          (fun x hx _ => mul_nonneg (hw x hx) (hnn x))
    linarith
  have hle := ge_of_tendsto hv hev
  nlinarith [t.gap]

end StrictIsing
