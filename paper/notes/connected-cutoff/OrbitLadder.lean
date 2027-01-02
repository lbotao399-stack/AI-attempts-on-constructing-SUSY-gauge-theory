import OrbitEnvelope
import OrbitIdentify

/-! # Normalization by the partition function of an a.e. orbit trajectory -/
set_option synthInstance.maxSize 8000
set_option maxRecDepth 6000
namespace Paper.Occupied
open YM YM.CF YM.Lattice YM.Wilson MeasureTheory Filter
open YM.CF.Lat YM.CF.Cube YM.CF.SU YM.CF.Fock YM.CF.Dial YM.CF.Phase
open YM.CF.Tulip YM.CF.Rush YM.CF.Peaks YM.CF.Paige YM.CF.Brace YM.CF.Spire
open YM.CF.Scroll YM.CF.Drapes YM.CF.Fir YM.CF.Tenant YM.CF.Skye YM.CF.Scree
open ConnectedCutoff
open scoped Matrix.Norms.L2Operator Matrix InnerProductSpace
noncomputable section
attribute [local instance] opCStarAlgebra componentOrder
variable {B L : Side} {j r : ℕ}
variable {o : Odd L.val} {Y : Pricing j L o (Vault.Thread j)} {δ d e : ℝ}
variable (P : Grasp Y B δ) (a : ℕ → Side)
    (step : ∀ i, OrbitVector (mid (a (i+1)) B) → OrbitVector (mid (a i) B))
    (clip : RG.Clip) (β : ℝ) (q : RG.BudgetPoint) (k : ℕ)

variable {A : Orbit (mid (a k) B) → Pane (mid (a k) B)}
    (hr : Roof (mid (a k) B) d e r A) (ht : q.threshold ≤ d) (hu : d ≤ e) (he : e ≤ δ)
    (hs : P.roundZ ≤ (mid (a k) B).val)
    (hf : ∀ i < k, ∀ W, RG.Envelope W →
      RG.Envelope (step i W) ∧ orbitValue (step i W) = orbitValue W)
    (v : ∀ i, OrbitVector (mid (a i) B))
    (h : ∀ i < k, ∀ u w, u =ᵐ[city _] w → step i u =ᵐ[city _] step i w)
    (h0 : ∀ u, v k u = bareVector P clip β q.threshold u.1)
    (htower : ∀ i < k, v i =ᵐ[city _] step i (v (i+1)))
    {i : ℕ} (hi : i ≤ k)
include hr ht hu he hs hf hi

theorem orbit_marked {O : GaugeField (Domain (a k) B) → Grassmann (mid (a k) B)}
    (ho : Tame O) :
    RG.Envelope (downMark P a step clip β q k i O) ∧
    orbitValue (downMark P a step clip β q k i O) =
      latticeIntegral 0 (actionCutoff q.threshold β (flowAction clip)) O /
        massIntegral (mid (a k) B) :=
  downMark_value P a step clip β q k hr ht hu he hs hf
    (fun _ => orbitMark_envelope P clip β hr ht hu he hs) hi ho

include v h h0 htower

theorem orbit_partition :
    orbitValue (v i) ≠ 0 ∧ orbitValue (v i) =
      latticeIntegral (N:=mid (a k) B) 0 (actionCutoff q.threshold β (flowAction clip)) (fun _ => 1) /
        massIntegral (mid (a k) B) := by
  rw [← downMark_denominator P a step clip β q k v h h0 htower hi]
  exact ⟨downMark_vacuum P a step clip β q k hr ht hu he hs hf
    (fun _ => orbitMark_envelope P clip β hr ht hu he hs) hi,
    (orbit_marked P a step clip β q k hr ht hu he hs hf hi (tame_const 1)).2⟩

theorem orbit_expectation {O : GaugeField (Domain (a k) B) → Grassmann (mid (a k) B)}
    (ho : Tame O) :
    orbitValue (downMark P a step clip β q k i O) / orbitValue (v i) =
      expectation 0 (actionCutoff q.threshold β (flowAction clip)) O := by
  rw [← downMark_denominator P a step clip β q k v h h0 htower hi]
  exact downMark_expectation P a step clip β q k hr ht hu he hs hf
    (fun _ => orbitMark_envelope P clip β hr ht hu he hs) hi ho

theorem orbit_correlation (s : ℝ) (Z : Matrix Paper.Field Paper.Field ℂ) {n : ℕ}
    (l : Fin n → Paper.Field) (f : (Fin n → Space) → ℂ) :
    (∑ x : Fin n → Paper.Lattice (mid (a k) B),
      (s:ℂ)^(4*n) * f (fun i => position s (x i)) *
      (orbitValue (downMark P a step clip β q k i (ConnectedCutoff.column x l Z)) /
       orbitValue (v i))) =
    latticeCorrelation (N:=mid (a k) B) s 0
      (actionCutoff q.threshold β (flowAction clip)) Z l f := by
  rw [← downMark_denominator P a step clip β q k v h h0 htower hi]
  exact downMark_correlation P a step clip β q k hr ht hu he hs hf
    (fun _ => orbitMark_envelope P clip β hr ht hu he hs) hi s Z l f

end
end Paper.Occupied
