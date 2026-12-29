import XuGap.Sprint13LocalIncidence

/-!
The ordered skew block b(e₁∧e₂) of the physical local bilinear.
Only the retained raw species shifts these slots. A fixed output monomial
is extracted before identifying the external copies.
-/

noncomputable section
open MeasureTheory
namespace XuGap.Sprint13.Original

variable {S : Type} {n m : ℕ} (o : Original S n m)

/-- Entry of C⁻¹ Bᵀ, in the source convention C⁻¹ = σ J. -/
def rawLeg (q t : Bool) (k : Index m) (i : SiteColor S) : ℂ :=
  if o.charge k.1 = q ∧ t ≠ k.2 then
    if t = q then -(o.B k.1 i.1 i.2 : ℂ) else (o.B k.1 i.1 i.2 : ℂ)
  else 0

theorem rawLeg_le (q t : Bool) (k : Index m) (i : SiteColor S) :
    ‖o.rawLeg q t k i‖ ≤ o.column k.1 i := by
  unfold rawLeg column
  split
  · split <;> simp
  · simp

variable [Fintype S]

/-- Coefficient of the equation-before-raw product. The equation column
has already been multiplied by C⁻¹. The two orders in the half form
contribute equally after the odd permutation. -/
def mixed (q : Bool) (k : Index m) (b : S → ℂ) (e : SiteColor S → Bool → ℂ) : ℂ :=
  ∑ i : SiteColor S, b i.1 *
    (e i false * o.rawLeg q true k i - e i true * o.rawLeg q false k i)

theorem mixed_le (q : Bool) (k : Index m) (b : S → ℂ) (e : SiteColor S → Bool → ℂ)
    {M D R V : ℝ} (hM : 0 < M) (hD : 0 ≤ D) (hb : ∀ s, M * ‖b s‖ ≤ D)
    (hB : M * ∑ i : SiteColor S, (o.B k.1 i.1 i.2) ^ 2 ≤ R)
    (he : ∀ t, ∑ i, ‖e i t‖ ^ 2 ≤ M * V) :
    M * ‖o.mixed q k b e‖ ≤ D * (V + R) := by
  have he' (t : Bool) : ∑ i : SiteColor S, ‖b i.1‖ * ‖e i t‖ ^ 2 ≤ D * V := by
    apply le_of_mul_le_mul_left _ hM
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ i : SiteColor S, D * ‖e i t‖ ^ 2 := by
        exact Finset.sum_le_sum fun i _ => by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hb i.1) (sq_nonneg _)
      _ ≤ _ := by
        rw [← Finset.mul_sum, mul_left_comm M D V]
        exact mul_le_mul_of_nonneg_left (he t) hD
  have hsingle (t u : Bool) (i : SiteColor S) :
      M * ‖e i t * o.rawLeg q u k i‖ ≤ (‖e i t‖ ^ 2 + (M * o.column k.1 i) ^ 2) / 2 := by
    rw [norm_mul]
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (o.rawLeg_le q u k i)
      (norm_nonneg _)) hM.le).trans
    nlinarith only [sq_nonneg (‖e i t‖ - M * o.column k.1 i)]
  unfold mixed
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hM.le).trans
  calc
    _ ≤ ∑ i : SiteColor S, (‖b i.1‖ * ‖e i false‖ ^ 2 / 2 +
        ‖b i.1‖ * ‖e i true‖ ^ 2 / 2 + ‖b i.1‖ * (M * o.column k.1 i) ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_mul, mul_left_comm]
      apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (norm_sub_le ..) hM.le) (norm_nonneg _)).trans
      linarith only [mul_le_mul_of_nonneg_left (hsingle false true i) (norm_nonneg (b i.1)),
        mul_le_mul_of_nonneg_left (hsingle true false i) (norm_nonneg (b i.1))]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div]
      have hE := o.energy_le k.1 M hM.le b hD hb hB
      unfold energy at hE
      linarith only [he' false, he' true, hE]

variable [DecidableEq S]

/-- One replacement, with the remaining spin t. The two choices enter
with opposite signs after moving the raw variable to the left. -/
def singleWord (q t : Bool) (j : Choice n) (k : Index m) (b : S → ℂ) : Ket m :=
  ∑ i : SiteColor S, (b i.1 * o.rawLeg q (!t) k i) • o.slot q t i j

theorem singleWord_le (q t : Bool) (j : Choice n) (k : Index m) (b : S → ℂ) :
    ‖o.singleWord q t j k b‖ ≤ o.single q t j k.1 b := by
  unfold singleWord single
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (o.rawLeg_le _ _ _ _) (norm_nonneg _)) (norm_nonneg _)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {ωs : Ω → Original S n m} {q : Bool} {x y : Row S} {j : Choice n} {k : Index m}
  {M Z D R V U W : ℝ} {b : S → ℂ} {e : Ω → SiteColor S → Bool → ℂ}

/-- The mixed hit on a local bilinear multiplies the untouched ordered
same-chiral pair on the very same history, with no separation hypothesis. -/
theorem mixed_tv {r : Bool} (hZ : 0 < Z) (hM : 0 < M) (hD : 0 ≤ D)
    (hR : 0 ≤ R) (hV : 0 ≤ V) (hr : ∀ ω, ((ωs ω).history q).Retained)
    (hb : ∀ s, M * ‖b s‖ ≤ D)
    (hB : ∀ ω, M * ∑ i : SiteColor S, ((ωs ω).B k.1 i.1 i.2) ^ 2 ≤ R)
    (he : ∀ ω t, ∑ i, ‖e ω i t‖ ^ 2 ≤ M * V)
    (hx : IntegralBound μ Z (fun ω => ((ωs ω).history q).P x) U)
    (hy : IntegralBound μ Z (fun ω => ((ωs ω).history q).P y) W)
    (hm : AEStronglyMeasurable (fun ω => M *
      ‖(ωs ω).mixed r k b (e ω) • (ωs ω).centered q j x y‖) μ) :
    IntegralBound μ Z (fun ω => M * ‖(ωs ω).mixed r k b (e ω) •
      (ωs ω).centered q j x y‖) (D * (V + R) * (U + W)) := by
  apply ((hx.add hy).scale (mul_nonneg hD (add_nonneg hV hR))).dominate hZ hm
  · intro ω
    positivity
  · intro ω
    rw [norm_smul, ← mul_assoc]
    exact mul_le_mul ((ωs ω).mixed_le r k b (e ω) hM hD hb (hB ω) (he ω))
      (((ωs ω).history q).ordered_norm (hr ω) j x y) (norm_nonneg _)
      (mul_nonneg hD (add_nonneg hV hR))

end XuGap.Sprint13.Original

#print axioms XuGap.Sprint13.Original.rawLeg_le
#print axioms XuGap.Sprint13.Original.mixed_le
#print axioms XuGap.Sprint13.Original.singleWord_le
#print axioms XuGap.Sprint13.Original.mixed_tv
