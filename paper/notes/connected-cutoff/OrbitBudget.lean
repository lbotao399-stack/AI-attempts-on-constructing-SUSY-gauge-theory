import OrbitMass
import OrbitPositive

/-! # Positivity of the propagated vacuum and an absolute bound on every marked projection -/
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
    (hn : ∀ i < k, ∀ W, RG.Envelope W →
      RG.Envelope (step i W) ∧ orbitNorm (step i W) ≤ orbitNorm W)
    (v : ∀ i, OrbitVector (mid (a i) B))
    (h : ∀ i < k, ∀ u w, u =ᵐ[city _] w → step i u =ᵐ[city _] step i w)
    (h0 : ∀ u, v k u = bareVector P clip β q.threshold u.1)
    (htower : ∀ i < k, v i =ᵐ[city _] step i (v (i+1)))
    {i : ℕ} (hi : i ≤ k)
open scoped ComplexOrder
include hr ht hu he hs

theorem orbit_initial_norm :
    orbitNorm (orbitMark P clip β (fun _ => (1 : Grassmann (mid (a k) B))) q.threshold) =
      massPartition (opposite (mid (a k) B)) (sharpLaw (mid (a k) B) clip β q.threshold) 0 := by
  have hq : q.threshold ≤ 1/2000 :=
    ((ht.trans hu).trans he).trans (by linarith only [P.baseY.2.1])
  refine (orbitMark_norm_integral P clip β hr ht hu he hs (tame_const 1)).trans ?_
  refine integral_congr_ae ?_
  filter_upwards [sharpLaw_regular (mid (a k) B) clip β q.threshold hq] with U hu
  rw [amplitude,map_one,YM.CF.act_one,physical_vacuum _ _ hu]

include hf hi v h h0 htower

theorem orbit_partition_mass :
    orbitValue (v i) =
      (massPartition (opposite (mid (a k) B)) (sharpLaw (mid (a k) B) clip β q.threshold) 0 : ℂ) := by
  rw [← downMark_denominator P a step clip β q k v h h0 htower hi]
  exact (descend_reading a step hi hf _
    (orbitMark_envelope P clip β hr ht hu he hs (tame_const 1))).2.trans
    (orbitMark_vacuum_mass P clip β hr ht hu he hs)

include hn

theorem orbit_partition_positive : ∀ᵐ u ∂city _, 0 ≤ beamZ _ (v i u) := by
  have ha := downMark_agrees P a step clip β q k v h h0 htower hi
  have hv := (orbit_marked P a step clip β q k hr ht hu he hs hf hi (tame_const 1)).1
  have hz := orbit_variation P a step clip β q k hr ht hu he hs hn hi (tame_const 1)
  rw [orbit_initial_norm P a clip β q k hr ht hu he hs,
    ← Complex.ofReal_re (massPartition _ _ 0),
    ← orbit_partition_mass P a step clip β q k hr ht hu he hs hf v h h0 htower hi,
    ← downMark_denominator P a step clip β q k v h h0 htower hi] at hz
  filter_upwards [ha,orbit_nonnegative hv hz] with u heq hu
  rwa [← heq]

theorem orbit_mass_ratio {m : ℝ} (hm : 0 < m) (hm1 : m ≤ 1) {n : ℕ}
    (x : Fin n → Paper.Lattice (mid (a k) B)) (l : Fin n → Paper.Field)
    (Z : Matrix Paper.Field Paper.Field ℂ) :
    orbitNorm (downMark P a step clip β q k i (ConnectedCutoff.column x l Z)) / ‖orbitValue (v i)‖ ≤
      (∏ j, ∑ f, ‖Z (l j) f‖ * minorFieldFactor (Real.sqrt m)⁻¹ f) *
        (massPartition (opposite (mid (a k) B)) (sharpLaw (mid (a k) B) clip β q.threshold) m /
         massPartition (opposite (mid (a k) B)) (sharpLaw (mid (a k) B) clip β q.threshold) 0) := by
  refine le_trans (div_le_div_of_nonneg_right
    (orbit_variation P a step clip β q k hr ht hu he hs hn hi (column_tame x l Z))
    (norm_nonneg _)) ?_
  rw [orbit_partition_mass P a step clip β q k hr ht hu he hs hf v h h0 htower hi,
    ← orbitMark_vacuum_mass P clip β hr ht hu he hs]
  exact orbitMark_mass_ratio P clip β hr ht hu he hs hm hm1 x l Z

end
end Paper.Occupied
