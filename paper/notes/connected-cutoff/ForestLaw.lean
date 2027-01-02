import ForestMark

/-! # The normalized ordered correlation after the first native forest average -/
set_option synthInstance.maxSize 8000
set_option maxRecDepth 6000
namespace Paper.Occupied
open YM YM.CF YM.Lattice YM.Wilson YM.Tree MeasureTheory
open YM.CF.Lat YM.CF.Cube YM.CF.SU YM.CF.Fock YM.CF.Dial YM.CF.Phase
open YM.CF.Tulip YM.CF.Rush YM.CF.Peaks YM.CF.Paige YM.CF.Brace YM.CF.Spire
open YM.CF.Scroll YM.CF.Drapes YM.CF.Fir YM.CF.Tenant YM.CF.Skye YM.CF.Scree
open YM.Push.SectorMeasure (Chi)
open ConnectedCutoff
open scoped Matrix.Norms.L2Operator Matrix InnerProductSpace
noncomputable section
attribute [local instance] opCStarAlgebra
variable {a b B L : Side} {j r : ℕ}
variable {o : Odd L.val} {Y : Pricing j L o (Vault.Thread j)} {δ e t : ℝ}
variable (P : Grasp Y B δ) (G : Ratio (mid a B) (mid b B))
variable (T : RG.StepData (More (mid a B)) (More (mid b B)))
variable (A : Loom (mid a B)) (D : Loom (mid b B)) (q : Chi) (d : ℝ)
variable (Q : Op Slot) (β : ℝ) (M : Tulip.Male)
variable (clip : RG.Clip) (β₀ : ℝ) (p : RG.BudgetPoint)

def forestReading (O : GaugeField (Domain b B) → Grassmann (mid b B)) : ℂ :=
  ∫ s, (∫ u, beamZ _ (forestTransfer G T A D q d Q β M
    (orbitMark P clip β₀ O p.threshold) j s u) ∂city (mid b B)) ∂city (mid a B)

variable (h : G.count = L) (k : P.roundZ ≤ (mid a B).val)
variable (g : ∀ (F : Forest (ratio G)) (Z : Pane (mid b B)) (s : Orbit (mid a B)),
    JointB G (seine G F q d Z (A s),A s) e)
variable (hr : Roof (mid b B) t e r D) (ht : p.threshold ≤ t) (hu : t ≤ e) (he : e ≤ δ)
variable (hp : T.IsKernel β SU.group)
include h k g hr ht hu he hp

theorem forest_lattice {O : GaugeField (Domain b B) → Grassmann (mid b B)} (hO : Tame O) :
    forestReading P G T A D q d Q β M clip β₀ p O =
      latticeIntegral 0 (actionCutoff p.threshold β₀ (flowAction clip)) O /
        massIntegral (mid b B) := by
  have hd := (((p.threshold_pos.trans_le ht).trans_le hu).trans_le he)
  obtain ⟨hi,hi'⟩ := roof_integral P clip β₀ hr ht hu he (P.clock_fine G k) hO
  exact (forest_scalar P G T A D q d Q β M _ h k g he hd hp hi).trans hi'

theorem forest_vacuum :
    forestReading P G T A D q d Q β M clip β₀ p (fun _ => 1) ≠ 0 := by
  have hs : p.threshold ≤ 1/2000 :=
    ((ht.trans hu).trans he).trans (by linarith only [P.baseY.2.1])
  rw [forest_lattice P G T A D q d Q β M clip β₀ p h k g hr ht hu he hp (tame_const 1)]
  exact div_ne_zero (action_finite (b:=β₀) (flowAction_smooth clip)
    p.threshold_pos hs (tame_const 1)).2 mass_ne

theorem forest_expectation {O : GaugeField (Domain b B) → Grassmann (mid b B)} (hO : Tame O) :
    forestReading P G T A D q d Q β M clip β₀ p O /
      forestReading P G T A D q d Q β M clip β₀ p (fun _ => 1) =
      expectation 0 (actionCutoff p.threshold β₀ (flowAction clip)) O := by
  rw [forest_lattice P G T A D q d Q β M clip β₀ p h k g hr ht hu he hp hO,
    forest_lattice P G T A D q d Q β M clip β₀ p h k g hr ht hu he hp (tame_const 1),
    div_div_div_cancel_right₀ mass_ne]
  rfl

theorem forest_correlation (s : ℝ) (Z : Matrix Paper.Field Paper.Field ℂ) {n : ℕ}
    (l : Fin n → Paper.Field) (f : (Fin n → Space) → ℂ) :
    (∑ x : Fin n → Paper.Lattice (mid b B),
      (s:ℂ)^(4*n) * f (fun i => position s (x i)) *
      (forestReading P G T A D q d Q β M clip β₀ p (ConnectedCutoff.column x l Z) /
       forestReading P G T A D q d Q β M clip β₀ p (fun _ => 1))) =
    latticeCorrelation (N:=mid b B) s 0
      (actionCutoff p.threshold β₀ (flowAction clip)) Z l f := by
  unfold latticeCorrelation
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [forest_expectation P G T A D q d Q β M clip β₀ p h k g hr ht hu he hp
    (column_tame x l Z)]
  rfl

end
end Paper.Occupied
