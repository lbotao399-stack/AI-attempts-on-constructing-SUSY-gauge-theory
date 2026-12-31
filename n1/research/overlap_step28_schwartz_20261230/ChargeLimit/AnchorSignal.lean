import ChargeLimit.AnchorSlope
import ChargeLimit.AnchorRows

/-! Four scalar non-vanishing checks, including a check of the diagonal energy on the line determined by the selected divergence. All are numerical conditions. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.Stability
open Physical GNS Ordered OneField
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {u x : Fit}

open Realization
variable {T : QuantumTheory} {B : TestFamily} {m m' : Word → ℂ}

namespace Port
variable (p : Port B) (W : SectorBase T) (V : Kinematics T)

def basis (m : Word → ℂ) : Fit := ![1,p.slope m,0]

def Visible (m : Word → ℂ) :=
  atFit m (p.probe 0) ![0,1,0] ≠ 0 ∧ atFit m (p.probe 1) ![0,0,1] ≠ 0

def Signal (m : Word → ℂ) :=
  p.Visible m ∧ atFit m (p.probe 2) 0 ≠ 0 ∧
    atFit m (p.probe 2) (p.basis m) ≠ atFit m (p.probe 2) 0

def Solves (m : Word → ℂ) (u : Fit) := ∀ i, atFit m (p.probe i) u = 0

lemma visible_congr (h : Screen.Coincide m m') : p.Visible m ↔ p.Visible m' := by
  simp only [Visible,atFit,read_congr h]

lemma signal_congr (h : Screen.Coincide m m') : p.Signal m ↔ p.Signal m' := by
  simp only [Signal,p.visible_congr h,basis,p.slope_congr h,atFit,read_congr h]

lemma solves_congr (h : Screen.Coincide m m') : p.Solves m x ↔ p.Solves m' x := by
  simp only [Solves,atFit,read_congr h]

lemma visible_iff :
    p.Visible (vacuumNumber (kinBase W)) ↔
      (p.frame (kinBase W)).dT ≠ 0 ∧ (p.frame (kinBase W)).b ≠ 0 := by
  rw [Visible,p.divergence W,p.variation W]
  simp [Frame.div,Frame.changeAt,Frame.act]

lemma scaled_energy (hd : (p.frame V).dT ≠ 0) (hz : (p.frame V).div x = 0) :
    (p.frame V).energy x = ‖x 0‖ ^ 2 * (p.frame V).energy (p.basis (vacuumNumber V)) := by
  have he : (p.frame V).pair x = (p.frame V).pair (x 0 • p.basis (vacuumNumber V)) := by
    simp only [Frame.pair,Frame.act,Frame.right,basis,Pi.smul_apply,smul_eq_mul,
      Matrix.cons_val_zero,Matrix.cons_val_one,mul_one,p.parallel V hd hz]
  rw [Frame.energy,he,Frame.scale,mul_pow]
  rfl

lemma zero_energy : (p.frame V).energy 0 = 0 := by
  simp [Frame.energy_eq,Frame.act,Frame.right]

lemma signal_iff :
    p.Signal (vacuumNumber (kinBase W)) ↔
      ((p.frame (kinBase W)).dT ≠ 0 ∧ (p.frame (kinBase W)).b ≠ 0) ∧
      p.driftAt (vacuumNumber (kinBase W)) ≠ 0 ∧
      (p.frame (kinBase W)).energy (p.basis (vacuumNumber (kinBase W))) ≠ 0 := by
  rw [Signal,p.visible_iff W,p.diagonal,p.diagonal,p.zero_energy]
  simp

end Port

end ChargeLimit.Stability
