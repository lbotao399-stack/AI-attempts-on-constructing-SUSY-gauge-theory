import CrossProjector
import CrossEntry
import WordPair

/-! # Two physical crossing channels and positivity at finite lattice size -/
namespace Paper.Reflection
open Matrix Occupied YM.CF YM.CF.Fock YM.CF.Reflect MeasureTheory
open scoped Matrix.Norms.L2Operator InnerProductSpace BoundedContinuousFunction ComplexOrder
attribute [local instance] opCStarAlgebra componentOrder
noncomputable section
variable {N : ℕ+} (cut : Lattice N) (hN : Even N.val)
    (G X Y : GaugeField (N*2))

include hN in
theorem lowerBlock_identity :
    let P := cutM (timeSide N)
    let Q := cutM (timeSide N)ᶜ
    let T := hopping cut (fermionLinks (splice G X Y)) 3
    onSpin gammaFive * onSpin lowerSpin * (Q*T*P) =
      (reflectionUnit cut).val * lowerBlock Y * star (lowerBlock X) := by
  apply planeBlock_match cut 0 lowerSpin lowerSpin_project
    (fun x => (Y (fineSite x - unitStep 3,3))⁻¹) (fun x => (X (fineSite x - unitStep 3,3))⁻¹)
    (fun x => if (x - unitStep 3 : Lattice N) 3 = cut 3 then -1 else 1) 1 _ lowerSpin_sign
  · intro p q
    simpa only [inv_inv] using cross_lower_entry cut hN G X Y p q
  · intro x hx
    rw [seam_lower cut hN x hx,mul_one]

include hN in
theorem upperBlock_identity :
    let P := cutM (timeSide N)
    let Q := cutM (timeSide N)ᶜ
    let T := hopping cut (fermionLinks (splice G X Y)) 3
    onSpin gammaFive * onSpin upperSpin * (Q*star T*P) =
      (reflectionUnit cut).val * upperBlock Y * star (upperBlock X) := by
  apply planeBlock_match cut (N.val/2-1) upperSpin upperSpin_project
    (fun x => Y (fineSite x,3)) (fun x => X (fineSite x,3))
    (fun x => if x 3 = cut 3 then -1 else 1) (-1) _ upperSpin_sign
  · exact cross_upper_entry cut hN G X Y
  · intro x hx
    rw [seam_upper cut hN x hx,neg_mul_neg,mul_one]

include hN in
theorem physical_crossing :
    let P := cutM (timeSide N)
    let Q := cutM (timeSide N)ᶜ
    let H := hermitianWilson cut (fermionLinks (splice G X Y))
    Q * H * P =
      -((reflectionUnit cut).val * lowerBlock Y * star (lowerBlock X)) +
      -((reflectionUnit cut).val * upperBlock Y * star (upperBlock X)) := by
  dsimp only
  rw [cross_wilson,← lowerSpin_on,← upperSpin_on,lowerBlock_identity cut hN,
    upperBlock_identity cut hN]

include hN in
theorem physical_crossing_faced :
    ∃ C : CSeat (GaugeField (N*2)) (Component N),
      Faced (reflectionUnit cut) (timeSide N) C ∧ ∀ X Y,
        let P := cutM (timeSide N)
        let Q := cutM (timeSide N)ᶜ
        let H := hermitianWilson cut (fermionLinks (splice G X Y))
        C (X,Y) = dg (Q*H*P) + dg (star (Q*H*P)) :=
  crossChannel_two (reflectionUnit_side cut hN)
    (fun X Y => hermitianWilson cut (fermionLinks (splice G X Y))) lowerBlock upperBlock
    lowerBlock_continuous upperBlock_continuous (lowerBlock_support hN) (upperBlock_support hN)
    (physical_crossing cut hN G)

variable {ι : Type*} (s : Finset ι) (l : ι → List (Component N))
    (c : ι → C(GaugeField (N*2), ℂ)) (b : Bool)
    (β : ℝ) {w : SU2 → ℝ} (hw : IsCutoff w)
    (hs : ∀ i ∈ s, ∀ p ∈ l i, p ∈ timeSide N)
    (hb : ∀ i ∈ s, decide ((l i).length % 2 = 1) = b)
    (hl : ∀ i ∈ s, ∀ U V : GaugeField (N*2),
      (∀ e ∈ boundaryEdges N ∪ positiveEdges N, U e = V e) → c i U = c i V)
include hN hw hs hb hl

theorem physical_thermal_nonneg (u : ℝ) (hu : 0 ≤ u) (k : ℕ) :
    0 ≤ ∫ U, (reflectedWeight β w cut u k U : ℂ) *
      thermalReading cut U u (wordPair cut s l c b U) ∂gaugeMeasure (N*2) :=
  thermal_word_pair_nonneg cut s l c b β hw hN hs hb (wordCoefficient_local s c hl)
    u hu k (physical_crossing_faced cut hN)

theorem physical_transfer_nonneg :
    0 ≤ transferMoment cut β w (wordPair cut s l c b) :=
  physical_thermal_nonneg cut hN s l c b β hw hs hb hl
    (8 * Real.log (N.val:ℝ)^2) (by positivity) _

theorem physical_heat_nonneg :
    let u := 8 * Real.log (N.val:ℝ)^2
    let k := ⌈3072 * Real.log (N.val:ℝ)^2⌉₊
    let μ := stripLaw cut u k (weightLaw (wilsonFamily N β hw))
    0 ≤ heatMoment cut μ (wordPair cut s l c b) / heatMoment cut μ (fun _ => 1) := by
  dsimp only
  rw [← transferMoment_quotient cut β hw hN]
  exact div_nonneg (physical_transfer_nonneg cut hN s l c b β hw hs hb hl)
    (transferMoment_vacuum cut β hw hN).le

end
end Paper.Reflection
