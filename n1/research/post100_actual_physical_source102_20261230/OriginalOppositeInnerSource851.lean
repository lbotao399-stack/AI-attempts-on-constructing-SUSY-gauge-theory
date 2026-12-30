import OriginalOppositeInnerLine851

/-! Same original physical positive paired sources for the one
opposite-Weyl inner line. The literal original spectral projector
receiver provides the pointwise endpoint bound; this file proves
its integrated critical price, all actual index sectors, no inverse
mass survives. -/
noncomputable section
open scoped BigOperators Matrix
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
namespace Overlap.SeaMass.GroupedCharge

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem sector_sqrt_of_pointwise (Q : Ω → ℤ) (P G Y : Ω → ℝ) (q : ℤ) (Z K : ℝ)
    (hZ : 0 < Z) (hK : 0 ≤ K)
    (hP : ∀ ω, 0 ≤ P ω) (hG : ∀ ω, 0 ≤ G ω)
    (hPI : Integrable (fun ω => if Q ω=q then P ω else 0) μ)
    (hGI : Integrable (fun ω => if Q ω=q then G ω else 0) μ)
    (hYI : Integrable (fun ω => if Q ω=q then Y ω else 0) μ)
    (hPoint : ∀ ω, Q ω=q → Y ω ≤ K*Real.sqrt (P ω*G ω)) :
    sectorSource μ Q Y Z q ≤ K*Real.sqrt (sectorSource μ Q P Z q *
      sectorSource μ Q G Z q) := by
  let f (ω : Ω) := if Q ω=q then P ω else 0
  let g (ω : Ω) := if Q ω=q then G ω else 0
  have hf : ∀ ω, 0 ≤ f ω := by intro ω; unfold f; split <;> simp_all
  have hg : ∀ ω, 0 ≤ g ω := by intro ω; unfold g; split <;> simp_all
  have hi := integrable_sqrt_mul hPI hGI hf hg
  have hbound : (∫ ω, if Q ω=q then Y ω else 0 ∂μ) ≤
      K * ∫ ω, Real.sqrt (f ω*g ω) ∂μ := by
    rw [← integral_const_mul]
    apply integral_mono hYI (hi.const_mul K)
    intro ω
    by_cases hq : Q ω=q
    · simpa [f,g,hq] using hPoint ω hq
    · simp [hq]
  have h := hbound.trans (mul_le_mul_of_nonneg_left
    (integral_sqrt_mul_le hPI hGI hf hg) hK)
  unfold sectorSource
  change (∫ ω, if Q ω=q then Y ω else 0 ∂μ)/Z ≤
    K*Real.sqrt (((∫ ω, f ω ∂μ)/Z)*((∫ ω, g ω ∂μ)/Z))
  rw [show ((∫ ω, f ω ∂μ)/Z)*((∫ ω, g ω ∂μ)/Z) =
    ((∫ ω, f ω ∂μ)*(∫ ω, g ω ∂μ))/(Z^2) by field_simp,
    Real.sqrt_div (mul_nonneg (integral_nonneg hf) (integral_nonneg hg)),
    Real.sqrt_sq hZ.le, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right h hZ.le

theorem opposite_two_source_cost (q t A B C D : ℝ)
    (_hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hp : A ≤ Real.exp (-t*|q-1|)*C) (hn : B ≤ Real.exp (-t*|q+1|)*D) :
    Real.sqrt (A*B) ≤ Real.sqrt (C*D)*Real.exp (-t*(|q-1|+|q+1|)/2) := by
  refine (Real.sqrt_le_sqrt (mul_le_mul hp hn hB (by positivity))).trans_eq ?_
  rw [show Real.exp (-t*|q-1|)*C*(Real.exp (-t*|q+1|)*D) =
       (C*D)*(Real.exp (-t*|q-1|)*Real.exp (-t*|q+1|)) by ring,
    ← Real.exp_add,Real.sqrt_mul (mul_nonneg hC hD),sqrt_exp_half]
  apply congrArg (fun x : ℝ => Real.sqrt (C*D)*Real.exp x)
  ring

theorem opposite_original_sector_sum (S : Finset ℤ) (Q : Ω → ℤ)
    (P G Y : Ω → ℝ) (Z t K C D : ℝ)
    (hZ : 0 < Z) (ht : 1 ≤ t) (hK : 0 ≤ K) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hP : ∀ ω, 0 ≤ P ω) (hG : ∀ ω, 0 ≤ G ω)
    (hPI : ∀ q, Integrable (fun ω => if Q ω=q then P ω else 0) μ)
    (hGI : ∀ q, Integrable (fun ω => if Q ω=q then G ω else 0) μ)
    (hYI : ∀ q, Integrable (fun ω => if Q ω=q then Y ω else 0) μ)
    (hPpos : Integrable (fun ω => P ω * Real.exp (t*((Q ω:ℝ)-1))) μ)
    (hPneg : Integrable (fun ω => P ω * Real.exp ((-t)*((Q ω:ℝ)-1))) μ)
    (hGpos : Integrable (fun ω => G ω * Real.exp (t*((Q ω:ℝ)-(-1)))) μ)
    (hGneg : Integrable (fun ω => G ω * Real.exp ((-t)*((Q ω:ℝ)-(-1)))) μ)
    (hPp : signedSource μ Q P Z 1 t ≤ C) (hPn : signedSource μ Q P Z 1 (-t) ≤ C)
    (hGp : signedSource μ Q G Z (-1) t ≤ D) (hGn : signedSource μ Q G Z (-1) (-t) ≤ D)
    (hPoint : ∀ ω, Y ω ≤ K*Real.sqrt (P ω*G ω)) :
    (∑ q ∈ S, sectorSource μ Q Y Z q) ≤
      K * Real.exp (-t) * Real.sqrt (C*D) *
        (Real.exp 1 * ∑' q : ℤ, Real.exp (-|(q:ℝ)|)) := by
  have hnP (q : ℤ) : 0 ≤ sectorSource μ Q P Z q := by
    apply div_nonneg _ hZ.le
    apply integral_nonneg
    intro ω
    change 0 ≤ (if Q ω=q then P ω else 0)
    split <;> simp_all
  have hnG (q : ℤ) : 0 ≤ sectorSource μ Q G Z q := by
    apply div_nonneg _ hZ.le
    apply integral_nonneg
    intro ω
    change 0 ≤ (if Q ω=q then G ω else 0)
    split <;> simp_all
  have hPq (q : ℤ) := sector_absolute_charge μ Q P Z q 1 t C
    hZ (by linarith) hP (hPI q) hPpos hPneg hPp hPn
  have hGq (q : ℤ) := sector_absolute_charge μ Q G Z q (-1) t D
    hZ (by linarith) hG (hGI q) hGpos hGneg hGp hGn
  calc
    _ ≤ ∑ q ∈ S, K*Real.exp (-t)*Real.sqrt (C*D)*
        Real.exp (t-t*(|(q:ℝ)-1|+|(q:ℝ)+1|)/2) := by
      apply Finset.sum_le_sum
      intro q _
      have hH := sector_sqrt_of_pointwise (μ:=μ) Q P G Y q Z K hZ hK hP hG
        (hPI q) (hGI q) (hYI q) (fun ω _ => hPoint ω)
      have hc := opposite_two_source_cost (q:ℝ) t _ _ C D (hnP q) (hnG q) hC hD
        (hPq q) (by simpa using hGq q)
      refine hH.trans ((mul_le_mul_of_nonneg_left hc hK).trans_eq ?_)
      rw [show K*Real.exp (-t)*Real.sqrt (C*D)*
          Real.exp (t-t*(|(q:ℝ)-1|+|(q:ℝ)+1|)/2) =
          K*Real.sqrt (C*D)*(Real.exp (-t)*Real.exp (t-t*(|(q:ℝ)-1|+|(q:ℝ)+1|)/2)) by ring,
        ← Real.exp_add]
      rw [← mul_assoc]
      apply congrArg (fun x : ℝ => K*Real.sqrt (C*D)*Real.exp x)
      ring
    _ = K*Real.exp (-t)*Real.sqrt (C*D)*
        ∑ q ∈ S, Real.exp (t-t*(|(q:ℝ)-1|+|(q:ℝ)+1|)/2) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (opposite_charge_sum S t ht)
      (by positivity)

section Physical
variable {n : ℕ} [NeZero n] {ι : Type*} [Fintype ι]

/-- The actual ordinary unscaled centered line on original whole
height projectors, with the literal one vacuum and bare gauge weight.
The physical spectral projector identity and bounds are supplied. -/
def originalInnerLineDensity (β m a κ : ℝ)
    (U : Config n) (f g : Slot n → ℂ) (h : ι → ℝ) (E : ι → Op n) : ℝ :=
  gaugeDensity β U * (vacuum U m).re *
    ∑ i : ι, if h i ≤ a*κ then
      ‖∑ x : Slot n, ∑ y : Slot n, f x * (E i * originalCenteredCov U m) x y * g y‖ else 0

def originalHistoryPlusLine (R : OriginalHistoryRoster Ω n) (β m : ℝ)
    (f : Ω → Slot n → ℂ) (ω : Ω) : ℝ :=
  originalPairedDensity (k:=1) β m 1 (fun _ _ => f ω) (R.gauge ω)

def originalHistoryMinusLine (R : OriginalHistoryRoster Ω n) (β m : ℝ)
    (g : Ω → Slot n → ℂ) (ω : Ω) : ℝ :=
  originalPairedDensity (k:=1) β m (-1) (fun _ _ => g ω) (R.gauge ω)

/-- Actual history, all original index sectors, true same-line
signed critical probe at t=log(M/m), pointwise inner endpoint
bound expressed via the TWO positive complete paired sources. -/
theorem original_history_inner_bound (R : OriginalHistoryRoster Ω n)
    (β m M a κ C D : ℝ) (f g : Ω → Slot n → ℂ)
    (h : Ω → ι → ℝ) (E : Ω → ι → Op n)
    (hm : 0 < m) (hM : 0 < M) (ha : 0 ≤ a) (hκ : 0 ≤ κ)
    (ht : 1 ≤ Real.log (M/m)) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hZ : 0 < (denominator (n:=n) β m).re)
    (hP : ∀ ω, 0 ≤ originalHistoryPlusLine R β m f ω)
    (hG : ∀ ω, 0 ≤ originalHistoryMinusLine R β m g ω)
    (hPI : ∀ q, Integrable (fun ω => if historyIndex R ω=q
       then originalHistoryPlusLine R β m f ω else 0) R.drawMeasure)
    (hGI : ∀ q, Integrable (fun ω => if historyIndex R ω=q
       then originalHistoryMinusLine R β m g ω else 0) R.drawMeasure)
    (hYI : ∀ q, Integrable (fun ω => if historyIndex R ω=q then
      originalInnerLineDensity β m a κ (R.gauge ω) (f ω) (g ω) (h ω) (E ω) else 0)
      R.drawMeasure)
    (hPpos : Integrable (fun ω => originalHistoryPlusLine R β m f ω *
      Real.exp (Real.log (M/m)*((historyIndex R ω:ℝ)-1))) R.drawMeasure)
    (hPneg : Integrable (fun ω => originalHistoryPlusLine R β m f ω *
      Real.exp ((-Real.log (M/m))*((historyIndex R ω:ℝ)-1))) R.drawMeasure)
    (hGpos : Integrable (fun ω => originalHistoryMinusLine R β m g ω *
      Real.exp (Real.log (M/m)*((historyIndex R ω:ℝ)-(-1)))) R.drawMeasure)
    (hGneg : Integrable (fun ω => originalHistoryMinusLine R β m g ω *
      Real.exp ((-Real.log (M/m))*((historyIndex R ω:ℝ)-(-1)))) R.drawMeasure)
    (hPp : signedSource R.drawMeasure (historyIndex R) (originalHistoryPlusLine R β m f)
      (denominator (n:=n) β m).re 1 (Real.log (M/m)) ≤ C)
    (hPn : signedSource R.drawMeasure (historyIndex R) (originalHistoryPlusLine R β m f)
      (denominator (n:=n) β m).re 1 (-Real.log (M/m)) ≤ C)
    (hGp : signedSource R.drawMeasure (historyIndex R) (originalHistoryMinusLine R β m g)
      (denominator (n:=n) β m).re (-1) (Real.log (M/m)) ≤ D)
    (hGn : signedSource R.drawMeasure (historyIndex R) (originalHistoryMinusLine R β m g)
      (denominator (n:=n) β m).re (-1) (-Real.log (M/m)) ≤ D)
    (hPoint : ∀ ω, originalInnerLineDensity β m a κ (R.gauge ω)
      (f ω) (g ω) (h ω) (E ω) ≤
      (2*a*κ/m)*Real.sqrt (originalHistoryPlusLine R β m f ω *
        originalHistoryMinusLine R β m g ω)) :
    (∫ ω, originalInnerLineDensity β m a κ (R.gauge ω) (f ω) (g ω) (h ω) (E ω)
       ∂R.drawMeasure)/(denominator (n:=n) β m).re ≤
      (2*a*κ/M)*Real.sqrt (C*D) * (Real.exp 1 * ∑' q : ℤ, Real.exp (-|(q:ℝ)|)) := by
  let Y (ω : Ω) := originalInnerLineDensity β m a κ (R.gauge ω) (f ω) (g ω) (h ω) (E ω)
  have hsum := sum_all_sectorSource R.drawMeasure (historyIndex R) Y
    (denominator (n:=n) β m).re (originalSectorRoster n)
    (fun ω => half_index_in_roster (R.gauge ω)) (fun q _ => hYI q)
  change (∫ ω, Y ω ∂R.drawMeasure)/(denominator (n:=n) β m).re ≤ _
  rw [← hsum]
  have hm' := opposite_original_sector_sum (μ:=R.drawMeasure) (originalSectorRoster n)
    (historyIndex R) (originalHistoryPlusLine R β m f) (originalHistoryMinusLine R β m g) Y
    (denominator (n:=n) β m).re (Real.log (M/m)) (2*a*κ/m) C D
    hZ ht (by positivity) hC hD hP hG hPI hGI hYI hPpos hPneg hGpos hGneg
    hPp hPn hGp hGn hPoint
  simpa only [opposite_physical_scale m M (2*a) κ hm hM] using hm'

#print axioms Overlap.SeaMass.GroupedCharge.sector_sqrt_of_pointwise
#print axioms Overlap.SeaMass.GroupedCharge.opposite_two_source_cost
#print axioms Overlap.SeaMass.GroupedCharge.opposite_original_sector_sum
#print axioms Overlap.SeaMass.GroupedCharge.originalInnerLineDensity
#print axioms Overlap.SeaMass.GroupedCharge.original_history_inner_bound
end Physical
end Overlap.SeaMass.GroupedCharge
