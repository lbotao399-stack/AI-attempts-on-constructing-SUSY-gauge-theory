import ChargeLimit.IntrinsicProbe

/-! A projective coordinate from an individual test, and a
fixed selection rule depending only on the two ordered columns. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.Intrinsic
open Ordered Physical LatticeWard Tubes Born
variable {R : QuantumTheory} {D E : Data} {L K : Regulators} {B : TestFamily}
variable {z y w u v t : ℂ} {f : Test} {n : ℕ} {α : Fin 2}

def Slot.slope (p : Slot B) (D : Data) := -p.read D 1 0 / p.read D 0 1

lemma Slot.cancel_iff (p : Slot B) (hp : p.read D 0 1 ≠ 0) (z y : ℂ) :
    p.read D z y = 0 ↔ y = z * p.slope D := by
  rw [p.linear D z y,slope,← mul_div_assoc,eq_div_iff hp,mul_neg]
  constructor
  · exact fun h => by linear_combination h
  exact fun h => by linear_combination h

lemma Slot.forced (p : Slot B) (hp : p.read D 0 1 ≠ 0) (hc : TwoPoint D z y) :
    y = z * p.slope D := (p.cancel_iff hp z y).mp (p.vanish hc)

def quotient {ι : Type} (a b : ι → ℂ) : ℂ := by
  classical
  exact if h : ∃ i, b i ≠ 0 then -a h.choose / b h.choose else 0

def slope (B : TestFamily) (D : Data) :=
  quotient (fun p : Slot B => p.read D 1 0) (fun p => p.read D 0 1)

lemma slope_congr (B : TestFamily) (h : Agrees D E 2) : slope B D = slope B E := by
  unfold slope
  exact congrArg₂ quotient (funext fun p => p.agrees h _ _) (funext fun p => p.agrees h _ _)

end ChargeLimit.Intrinsic
