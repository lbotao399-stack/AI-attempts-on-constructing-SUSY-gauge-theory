import ChargeLimit.ShellTurn

/-! Both absolute coefficients of the two undivided weighted
readings are one half. The projected estimate has the same constant. -/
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

theorem transport (ha : Small β κ A b)
    (he : ∀ U, coefficient β κ U (A U) = coefficient β κ U (B U)) :
    Small β κ B b := by
  have h : weighted β κ (fun U => undo N (B U)) = weighted β κ (fun U => undo N (A U)) := by
    funext U
    apply mul_left_cancel₀ (Finite.partition_ne N)
    rw [← Cross.weight,← Cross.weight,he]
  constructor
  · rw [Center.Valid,LatticeWard.Readable,h]
    exact ha.valid
  rw [Center.read,LatticeWard.expect,h]
  exact ha.bound

lemma blend (ha : Small β κ A b) (hb : Small β κ B b) (u : Bool) :
    Small β κ (Equation.mix (1/2) (phase u/2) A B) b := by
  have h₁ (F : Mark N) : product (fun _ => 1) F = F := funext fun _ => one_mul _
  have h := combo (β:=β) (κ:=κ) (1/2) (phase u/2) (O:=fun _ => 1) (A:=A) (B:=B) (d:=b) (e:=b)
    (by simpa only [h₁] using ha)
    (by simpa only [h₁] using hb)
  have hu : ‖phase u‖ = 1 := by cases u <;> simp [phase]
  have e : ‖(1/2:ℂ)‖ * b + ‖phase u/2‖ * b = b := by
    rw [norm_div,norm_div,hu]
    norm_num
    ring
  rw [e] at h
  simpa only [h₁] using h

theorem project (hw : IndexWindow N κ) (hy : Function.Injective y) (ho : ∀ U, odd (B U))
    (ha : Small β κ (product (ext Z l y) B) b)
    (hb : Small β κ (product (ext (Finite.rotate Z) l y) B) b) (u : Bool) :
    Small β κ (product (ext Z l y) (selectPart u B)) b := by
  refine transport (blend ha hb u) fun U => ?_
  simp only [Center.product,Center.selectPart,Equation.mix,twist hw β U (ho U),rotate Z l hy]

end ChargeLimit.Separated
