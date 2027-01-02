import OrbitReading

/-! # Identification with an a.e. solution of the orbit recursion -/
set_option synthInstance.maxSize 8000
set_option maxRecDepth 6000
namespace Paper.Occupied
open YM YM.CF YM.Lattice YM.Wilson YM.Tree MeasureTheory Filter
open YM.CF.Lat YM.CF.Cube YM.CF.SU YM.CF.Fock YM.CF.Dial YM.CF.Phase
open YM.CF.Tulip YM.CF.Rush YM.CF.Peaks YM.CF.Paige YM.CF.Brace YM.CF.Spire
open YM.CF.Scroll YM.CF.Drapes YM.CF.Fir YM.CF.Tenant YM.CF.Skye YM.CF.Scree
open YM.Push.SectorMeasure (Chi)
open scoped Matrix.Norms.L2Operator Matrix InnerProductSpace
noncomputable section
attribute [local instance] opCStarAlgebra

theorem forestIntegral_congr {m n B : Side} (G : Ratio (mid m B) (mid n B))
    (T : RG.StepData (More (mid m B)) (More (mid n B)))
    (A : Loom (mid m B)) (D : Loom (mid n B)) (q : Chi) (d : ℝ)
    (Q : Op Slot) (β : ℝ) (M : Tulip.Male) (j : ℕ)
    {u v : OrbitVector (mid n B)} (h : u =ᵐ[city _] v) (s : Orbit (mid m B)) :
    (∫ x, forestTransfer G T A D q d Q β M u j s x ∂city _) =
    (∫ x, forestTransfer G T A D q d Q β M v j s x ∂city _) := by
  apply integral_congr_ae
  filter_upwards [h] with x hx
  unfold forestTransfer
  rw [hx]

variable {B L : Side} {j : ℕ}
variable {o : Odd L.val} {Y : Pricing j L o (Vault.Thread j)} {δ : ℝ}
variable (P : Grasp Y B δ) (a : ℕ → Side)
    (step : ∀ i, OrbitVector (mid (a (i+1)) B) → OrbitVector (mid (a i) B))
    (clip : RG.Clip) (β : ℝ) (q : RG.BudgetPoint) (k : ℕ)
    (v : ∀ i, OrbitVector (mid (a i) B))
    (h : ∀ i < k, ∀ u w, u =ᵐ[city _] w → step i u =ᵐ[city _] step i w)
    (h0 : ∀ u, v k u = bareVector P clip β q.threshold u.1)
    (hs : ∀ i < k, v i =ᵐ[city _] step i (v (i+1)))
include h h0 hs

theorem downMark_agrees {i : ℕ} (hi : i ≤ k) :
    downMark P a step clip β q k i (fun _ => 1) =ᵐ[city _] v i := by
  induction hi using Nat.decreasingInduction with
  | self =>
    exact ae_of_all _ fun u => (downMark_empty P a step clip β q k u).trans (h0 u).symm
  | of_succ i hi ih =>
    rw [downMark_step P a step clip β q k hi]
    exact (h i hi _ _ ih).trans (hs i hi).symm

theorem downMark_denominator {i : ℕ} (hi : i ≤ k) :
    orbitValue (downMark P a step clip β q k i (fun _ => 1)) = orbitValue (v i) := by
  refine integral_congr_ae ?_
  filter_upwards [downMark_agrees P a step clip β q k v h h0 hs hi] with x hx
  exact congrArg (beamZ _) hx

end
end Paper.Occupied
