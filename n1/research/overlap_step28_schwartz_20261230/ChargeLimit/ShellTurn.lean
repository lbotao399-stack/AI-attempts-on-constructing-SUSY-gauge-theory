import ChargeLimit.ShellMix

/-! Transfer a single quarter turn to all external rows. This permits
mixing across the two eigenvalues without paying for a row expansion. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Separated
open Finite (MatrixZ letters)
open Center (undo ext product selectPart read)
open Cross (Small Far linkCost spinCost)
open Tail (ray)
open ScalarMass (Priced)
variable {N : ℕ+} {t β : ℝ} {κ : SU2 → ℝ} {U : GaugeField (N*2)} {k m : ℕ}
  {x : Lattice N} {Z : MatrixZ} {l : Fin k → Paper.Field} {y : Fin k → Lattice N}

open Center (coefficient odd phase part)
open Contact (turn weighted)
open Finite (IndexWindow)
open Equation (Mark)
variable {X Y : Grassmann N} {A B : Mark N} {b : ℝ}

theorem rotate (Z : MatrixZ) (l : Fin k → Paper.Field) (hy : Function.Injective y)
    (U : GaugeField (N*2)) :
    turn N (ext Z l y U) = ext (Finite.rotate Z) l y U := by
  rw [Center.ext_raw _ _ hy,Center.ext_raw _ _ hy]
  exact (Finite.quarter_acts U).word Z (Finite.sites l y)

lemma unit (l : Paper.Field) : ‖Finite.phase l‖ = 1 := by
  cases l <;> simp [Finite.phase]
  split <;> simp

theorem rotate_total (Z : MatrixZ) (l : Fin k → Paper.Field) :
    Minor.total (Finite.rotate Z) l = Minor.total Z l := by
  simp only [Minor.total,Minor.budget,Finite.rotate,norm_mul,unit,mul_one]

lemma move (hw : IndexWindow N κ) (β : ℝ) (U : GaugeField (N*2)) (ho : odd Y) :
    coefficient β κ U (X * turn N Y) = - coefficient β κ U (turn N X * Y) := by
  rw [← Center.coefficient_turn hw β U (X * turn N Y),map_mul,Contact.turn_twice,
    show Finite.flip N Y = -Y from ho,mul_neg,map_neg]

theorem twist (hw : IndexWindow N κ) (β : ℝ) (U : GaugeField (N*2))
    (ho : odd Y) (u : Bool) :
    coefficient β κ U (X * part u Y) =
      coefficient β κ U ((1/2:ℂ) • (X * Y) + (phase u/2) • (turn N X * Y)) := by
  rw [part,mul_smul_comm,mul_sub,mul_smul_comm,map_smul,map_sub,map_smul,
    move hw β U ho,map_add,map_smul,map_smul]
  simp only [smul_eq_mul]
  ring

end ChargeLimit.Separated
