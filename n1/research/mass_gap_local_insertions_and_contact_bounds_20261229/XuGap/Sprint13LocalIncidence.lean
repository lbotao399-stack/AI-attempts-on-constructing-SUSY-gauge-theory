import XuGap.Sprint13HistoryTV

/-! The one-hit term of the local two-label bilinear. The absolute value
is inside the site sum, before any gauge marginal. The incidence index k
selects one row of B, so the sum of its squares uses the operator norm.
No bound on the number of microscopic sites occurs in the conclusion. -/

noncomputable section
open MeasureTheory
namespace XuGap.Sprint13.Original

abbrev SiteColor (S : Type) := S × Fin 3

variable {S : Type} [DecidableEq S] {n m : ℕ} (o : Original S n m)

/-- A true coordinate with the requested spin. -/
def unitRow (q t : Bool) (i : SiteColor S) : Fine S := fun s a b =>
  if s = i.1 ∧ a = i.2 ∧ b = q then (if t then (0, 1) else (1, 0)) else 0

def localPair (q t : Bool) (i : SiteColor S) (j : Choice n) : ℝ :=
  (o.positiveRead j (signed q (unitRow q t i))).re

def slot (q t : Bool) (i : SiteColor S) (j : Choice n) : Ket m :=
  o.output j (ExteriorAlgebra.ι ℂ (unitRow q t i))

/-- Retained (1) for one additional coordinate, with all its assignments. -/
structure CoordinateSquare (q t : Bool) : Prop where
  pos : ∀ i j, 0 ≤ o.localPair q t i j
  identity : ∀ i, ∑ j, (‖o.slot q t i j‖ ^ 2 +
      ‖o.output j (ExteriorAlgebra.ι ℂ (conjugateRow (unitRow q t i)))‖ ^ 2) =
    ∑ j, (o.localPair q t i j * (o.history q).empty (opposite n j) +
      (o.history q).empty j * o.localPair q t i (opposite n j))

def lineMass (q t : Bool) (i : SiteColor S) : ℝ := ∑ j, o.localPair q t i j

theorem local_slot (q t : Bool) (hr : (o.history q).Retained)
    (hs : o.CoordinateSquare q t) (i : SiteColor S) (j : Choice n) (r : ℝ) :
    r * ‖o.slot q t i j‖ ≤ o.lineMass q t i + r ^ 2 * (o.history q).P₀ := by
  let H := o.history q
  let v := fun l => o.output l (ExteriorAlgebra.ι ℂ (conjugateRow (unitRow q t i)))
  have ha : ‖o.slot q t i j‖ ^ 2 ≤ 2 * o.lineMass q t i * H.P₀ := by
    calc
      _ ≤ ‖o.slot q t i j‖ ^ 2 + ‖v j‖ ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
      _ ≤ ∑ l, (‖o.slot q t i l‖ ^ 2 + ‖v l‖ ^ 2) :=
        Finset.single_le_sum (f := fun l => ‖o.slot q t i l‖ ^ 2 + ‖v l‖ ^ 2)
          (fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ j)
      _ = _ := hs.identity i
      _ ≤ o.lineMass q t i * H.P₀ + H.P₀ * o.lineMass q t i := by
        rw [Finset.sum_add_distrib]
        exact add_le_add (H.convolution _ _ (hs.pos i) hr.empty_nonneg)
          (H.convolution _ _ hr.empty_nonneg (hs.pos i))
      _ = _ := by ring
  have hb : 0 ≤ o.lineMass q t i := Finset.sum_nonneg fun l _ => hs.pos i l
  apply le_of_sq_le_sq _ (add_nonneg hb (mul_nonneg (sq_nonneg r) (H.P₀_nonneg hr)))
  rw [mul_pow]
  change _ ≤ (o.lineMass q t i + r ^ 2 * H.P₀) ^ 2
  nlinarith only [mul_le_mul_of_nonneg_left ha (sq_nonneg r),
    sq_nonneg (o.lineMass q t i), sq_nonneg (r ^ 2 * H.P₀)]

/-- The color column is real. The omitted spin sign and Kronecker symbols
of the raw incidence can only reduce this majorant. -/
def column (k : Fin m) (i : SiteColor S) : ℝ := |o.B k i.1 i.2|

variable [Fintype S]

def mass (q t : Bool) (b : S → ℂ) : ℝ :=
  ∑ i : SiteColor S, ‖b i.1‖ * o.lineMass q t i

def energy (k : Fin m) (M : ℝ) (b : S → ℂ) : ℝ :=
  ∑ i : SiteColor S, ‖b i.1‖ * (M * o.column k i) ^ 2

def single (q t : Bool) (j : Choice n) (k : Fin m) (b : S → ℂ) : ℝ :=
  ∑ i : SiteColor S, ‖b i.1‖ * (o.column k i * ‖o.slot q t i j‖)

def double (j : Choice n) (k l : Fin m) (b : S → ℂ) : ℝ :=
  ∑ i : SiteColor S, ‖b i.1‖ * (o.column k i * o.column l i * ‖o.output j 1‖)

omit [DecidableEq S] in
/-- A pointwise numerical estimate and the squared norm of one B row
suffice. The constants already include any subpower losses. -/
theorem energy_le (k : Fin m) (M : ℝ) (hM : 0 ≤ M) (b : S → ℂ) {D R : ℝ}
    (hD : 0 ≤ D) (hb : ∀ s, M * ‖b s‖ ≤ D)
    (hB : M * ∑ i : SiteColor S, (o.B k i.1 i.2) ^ 2 ≤ R) :
    o.energy k M b ≤ D * R := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hB hD)
  unfold energy column
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_pow, sq_abs]
  have h := mul_le_mul_of_nonneg_right (hb i.1)
    (mul_nonneg hM (sq_nonneg (o.B k i.1 i.2)))
  linarith only [h]

theorem single_le (q t : Bool) (hr : (o.history q).Retained) (hs : o.CoordinateSquare q t)
    (j : Choice n) (k : Fin m) (M : ℝ) (b : S → ℂ) :
    M * o.single q t j k b ≤ o.mass q t b + o.energy k M b * (o.history q).P₀ := by
  unfold single mass energy
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := mul_le_mul_of_nonneg_left (o.local_slot q t hr hs i j (M * o.column k i))
    (norm_nonneg (b i.1))
  linarith only [h]

theorem double_le (q : Bool) (hr : (o.history q).Retained) (j : Choice n)
    (k l : Fin m) (M : ℝ) (hM : 0 ≤ M) (b : S → ℂ) :
    M ^ 2 * o.double j k l b ≤ (o.energy k M b + o.energy l M b) * (o.history q).P₀ / 2 := by
  unfold double energy
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := mul_le_mul_of_nonneg_left ((o.history q).two_hits hr j
    (M * o.column k i) (M * o.column l i) (mul_nonneg hM (abs_nonneg _))
    (mul_nonneg hM (abs_nonneg _))) (norm_nonneg (b i.1))
  change _ * (_ * (_ * _ * ‖(o.history q).out j 1‖)) ≤ _
  linarith only [h]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {ωs : Ω → Original S n m} {q t : Bool} {j : Choice n} {k l : Fin m}
  {M Z D R U V : ℝ} {b : S → ℂ}

/-- Absolute one-hit cost, multiplied by M. The only integrated inputs
are the empty reading and the site-weighted one-line reading. -/
theorem single_tv (hZ : 0 < Z) (hM : 0 ≤ M) (hD : 0 ≤ D) (hR : 0 ≤ R)
    (hr : ∀ ω, ((ωs ω).history q).Retained) (hs : ∀ ω, (ωs ω).CoordinateSquare q t)
    (hb : ∀ s, M * ‖b s‖ ≤ D)
    (hB : ∀ ω, M * ∑ i : SiteColor S, ((ωs ω).B k i.1 i.2) ^ 2 ≤ R)
    (h0 : IntegralBound μ Z (fun ω => ((ωs ω).history q).P₀) U)
    (h1 : IntegralBound μ Z (fun ω => (ωs ω).mass q t b) V)
    (hm : AEStronglyMeasurable (fun ω => M * (ωs ω).single q t j k b) μ) :
    IntegralBound μ Z (fun ω => M * (ωs ω).single q t j k b) (V + D * R * U) := by
  apply (h1.add (h0.scale (mul_nonneg hD hR))).dominate hZ hm
  · intro ω
    unfold single column
    positivity
  · intro ω
    apply ((ωs ω).single_le q t (hr ω) (hs ω) j k M b).trans
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      ((ωs ω).energy_le k M hM b hD hb (hB ω)) (((ωs ω).history q).P₀_nonneg (hr ω)))

theorem double_tv (hZ : 0 < Z) (hM : 0 ≤ M) (hD : 0 ≤ D) (hR : 0 ≤ R)
    (hr : ∀ ω, ((ωs ω).history q).Retained) (hb : ∀ s, M * ‖b s‖ ≤ D)
    (hB : ∀ ω k, M * ∑ i : SiteColor S, ((ωs ω).B k i.1 i.2) ^ 2 ≤ R)
    (h0 : IntegralBound μ Z (fun ω => ((ωs ω).history q).P₀) U)
    (hm : AEStronglyMeasurable (fun ω => M ^ 2 * (ωs ω).double j k l b) μ) :
    IntegralBound μ Z (fun ω => M ^ 2 * (ωs ω).double j k l b) (D * R * U) := by
  apply (h0.scale (mul_nonneg hD hR)).dominate hZ hm
  · intro ω
    unfold double column
    positivity
  · intro ω
    apply ((ωs ω).double_le q (hr ω) j k l M hM b).trans
    have he (a : Fin m) := mul_le_mul_of_nonneg_right
      ((ωs ω).energy_le a M hM b hD hb (hB ω a)) (((ωs ω).history q).P₀_nonneg (hr ω))
    linarith only [he k, he l]

end XuGap.Sprint13.Original

#print axioms XuGap.Sprint13.Original.local_slot
#print axioms XuGap.Sprint13.Original.energy_le
#print axioms XuGap.Sprint13.Original.single_le
#print axioms XuGap.Sprint13.Original.double_le
#print axioms XuGap.Sprint13.Original.single_tv
#print axioms XuGap.Sprint13.Original.double_tv
