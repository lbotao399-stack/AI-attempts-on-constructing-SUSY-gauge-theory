import XuGap.Sprint13RawShift

/-! The skew two-spin local correction of a coincident chiral pair.
The primed exterior variables are on the left. The first coefficient is
a difference of vectors and the second uses the alternating minor. -/
noncomputable section
open MeasureTheory
namespace XuGap.Sprint13.Original

variable {S : Type} [DecidableEq S] [Fintype S] {n m : ℕ} (o : Original S n m)

def linearHit (q : Bool) (j : Choice n) (k : Index m) (b : S → ℂ) : Ket m :=
  o.singleWord q true j k b - o.singleWord q false j k b

def quadraticHit (q : Bool) (j : Choice n) (k l : Index m) (b : S → ℂ) : Ket m :=
  o.mixed q l b (fun i t => o.rawLeg q t k i) • o.output j 1

theorem diagonal_zero (q : Bool) (j : Choice n) (k : Index m) (b : S → ℂ) :
    o.quadraticHit q j k k b = 0 := by
  unfold quadraticHit mixed
  simp [mul_comm]

theorem quadraticHit_le (q : Bool) (j : Choice n) (k l : Index m) (b : S → ℂ) :
    ‖o.quadraticHit q j k l b‖ ≤ 2 * o.double j k.1 l.1 b := by
  unfold quadraticHit mixed double
  rw [norm_smul]
  apply (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (norm_nonneg _)).trans
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h (t u : Bool) : ‖o.rawLeg q t k i * o.rawLeg q u l i‖ ≤
      o.column k.1 i * o.column l.1 i := by
    rw [norm_mul]
    exact mul_le_mul (o.rawLeg_le ..) (o.rawLeg_le ..) (norm_nonneg _) (abs_nonneg _)
  rw [norm_mul]
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ((norm_sub_le ..).trans (add_le_add (h false true) (h true false)))
      (norm_nonneg _)) (norm_nonneg _)).trans
  exact le_of_eq (by ring)

def orderedCost (q : Bool) (j : Choice n) (k l : Index m) (b : S → ℂ) (M : ℝ) : ℝ :=
  M * ‖o.linearHit q j k b‖ + M ^ 2 * ‖o.quadraticHit q j k l b‖

/-- The actual signed coefficients use the two coordinate readings, one
empty reading and the counting-space bound on the original output rows.
There is no term proportional to the number of fine sites. -/
theorem ordered_contact_tv {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ωs : Ω → Original S n m} {q : Bool} {j : Choice n} {k l : Index m}
    {M Z D R U : ℝ} {V : Bool → ℝ} {b : S → ℂ}
    (hZ : 0 < Z) (hM : 0 ≤ M) (hD : 0 ≤ D) (hR : 0 ≤ R)
    (hr : ∀ ω, ((ωs ω).history q).Retained)
    (hs : ∀ ω t, (ωs ω).CoordinateSquare q t)
    (hb : ∀ s, M * ‖b s‖ ≤ D)
    (hB : ∀ ω a, M * ∑ i : SiteColor S, ((ωs ω).B a i.1 i.2) ^ 2 ≤ R)
    (h0 : IntegralBound μ Z (fun ω => ((ωs ω).history q).P₀) U)
    (h1 : ∀ t, IntegralBound μ Z (fun ω => (ωs ω).mass q t b) (V t))
    (hm : AEStronglyMeasurable (fun ω => (ωs ω).orderedCost q j k l b M) μ) :
    IntegralBound μ Z (fun ω => (ωs ω).orderedCost q j k l b M)
      (V true + V false + 4 * (D * R) * U) := by
  apply ((h1 true |>.add (h1 false)).add
    (h0.scale (show 0 ≤ 4 * (D * R) by positivity))).dominate hZ hm
  · intro ω
    unfold orderedCost
    positivity
  · intro ω
    let z := ωs ω
    have hO := (z.history q).P₀_nonneg (hr ω)
    have hE (a : Fin m) := mul_le_mul_of_nonneg_right
      (z.energy_le a M hM b hD hb (hB ω a)) hO
    have hS (t : Bool) := z.single_le q t (hr ω) (hs ω t) j k.1 M b
    have hL := mul_le_mul_of_nonneg_left
      ((norm_sub_le ..).trans (add_le_add (z.singleWord_le q true j k b)
        (z.singleWord_le q false j k b))) hM
    have hQ := mul_le_mul_of_nonneg_left (z.quadraticHit_le q j k l b) (sq_nonneg M)
    unfold orderedCost linearHit
    linarith only [hE k.1, hE l.1, hS true, hS false, hL, hQ,
      z.double_le q (hr ω) j k.1 l.1 M hM b]

end XuGap.Sprint13.Original

#print axioms XuGap.Sprint13.Original.diagonal_zero
#print axioms XuGap.Sprint13.Original.quadraticHit_le
#print axioms XuGap.Sprint13.Original.ordered_contact_tv
