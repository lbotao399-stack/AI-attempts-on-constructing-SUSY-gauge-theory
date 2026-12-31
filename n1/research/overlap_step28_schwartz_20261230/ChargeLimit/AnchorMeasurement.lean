import ChargeLimit.AnchorCalibration

/-! All norms in the stability constant can be read directly from the three scalar functions. No Hilbert coordinates have to be supplied. -/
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

def root (m : Word → ℂ) (i : Fin 3) (x : Fit) := Real.sqrt ‖atFit m (p.probe i) x‖
def amplitude (m : Word → ℂ) (x : Fit) :=
  Real.sqrt ‖atFit m (p.probe 2) x - atFit m (p.probe 2) 0‖

def strength (m : Word → ℂ) := p.root m 2 0 / p.amplitude m (p.basis m)
def responseSize (m : Word → ℂ) :=
  p.strength m * p.root m 1 (p.basis m) / p.root m 1 ![0,0,1]

def size (m : Word → ℂ) := ‖(![p.strength m,p.strength m * ‖p.slope m‖,p.responseSize m] : Fin 3 → ℝ)‖

def condition (m : Word → ℂ) :=
  let a := 1 / p.root m 0 ![0,1,0]
  let b := (a * p.root m 1 ![0,1,0] + 1) / p.root m 1 ![0,0,1]
  let c := (a * p.amplitude m ![0,1,0] + 1) / p.root m 2 0
  a + b + c * p.size m

lemma root_div (x : Fit) :
    p.root (vacuumNumber (kinBase W)) 0 x = ‖(p.frame (kinBase W)).div x‖ := by
  rw [root,p.div_norm W,Real.sqrt_sq (norm_nonneg _)]

lemma root_change (x : Fit) :
    p.root (vacuumNumber (kinBase W)) 1 x = ‖(p.frame (kinBase W)).changeAt x‖ := by
  rw [root,p.change_norm W,Real.sqrt_sq (norm_nonneg _)]

lemma root_energy (hu : p.Solves (vacuumNumber V) u) :
    p.root (vacuumNumber V) 2 0 = ‖(p.frame V).pair u‖ := by
  rw [root,p.energy_diff _ 0 u (hu 2),p.zero_energy,zero_sub,abs_neg,Frame.energy,
    abs_of_nonneg (sq_nonneg _),Real.sqrt_sq (norm_nonneg _)]

lemma amplitude_eq (x : Fit) : p.amplitude (vacuumNumber V) x = ‖(p.frame V).pair x‖ := by
  rw [amplitude,p.diagonal,p.diagonal,p.zero_energy,Complex.ofReal_zero,sub_sub_sub_cancel_right,
    sub_zero,Complex.norm_real,Real.norm_eq_abs,Frame.energy,abs_of_nonneg (sq_nonneg _),
    Real.sqrt_sq (norm_nonneg _)]

lemma tail_eq :
    p.amplitude (vacuumNumber V) ![0,1,0] = ‖(p.frame V).tail‖ := by
  rw [p.amplitude_eq]
  simp [Frame.pair,Frame.act,Frame.right,Frame.tail]

end Port

end ChargeLimit.Stability
