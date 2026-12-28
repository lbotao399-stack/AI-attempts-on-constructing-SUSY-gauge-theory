import SecondCut

/-!
# The companion variation on a transverse transfer test

Its two terms come with the physical widths e t^4 and e t^5.
The first multiplies the null field, the second the offset.
-/
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits
open Continuum

set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s}
    {r c e : ℝ}
local notation "OpH" => H →L[ℂ] H


open Compose UniformGradient
variable {g : Generators m} {φ : Grading s} {z : Z} {v : ℂ} {I : Finset UniformGradient.Chart}
    {ρ u M R : ℝ} {d : ℕ} {W : ℕ → Ops D}


variable {Λ S : Type*} [AddCommGroup S] [Module ℝ S] {t : Tests S}
    {P : PointFamily m Λ} {q : Charges g P.grade} {ℓ : Fin 4 → Λ}
    {w : Momentum} {r₀ : ℝ}

theorem offset_derivative_slot (g : Generators m) (hd : det z (perp z) = 1)
    (hw : w 0 = 0) (hp : ray z w = 0) (he : 0 < e) (ht : 0 < r₀)
    (f : CompactTransfer) (A : OpH) :
    operatorTest m e (pullTest (zoom hd he ht) f)
      (partialSum g he.le (vectorWeights (coordinates w)) A) =
      Complex.I • (↑(e*r₀^4):ℂ) • operatorTest m e
        (pullTest (zoom hd he ht) (weightedTest f (offsetSlot z w))) A := by
  rw [physical_derivative g he,← transfer_line,← map_smul (transferLine m e A) (↑(e*r₀^4):ℂ)]
  apply congrArg (fun x => Complex.I • transferLine m e A x)
  funext k
  rw [frame_pair hd w hw hp]
  let u := zoom hd he ht k
  change f.f u * ↑((frameMap z w) 1 * (transverse z k).re +
    (frameMap z w) 2 * (transverse z k).im) =
    (↑(e*r₀^4):ℂ) * (f.f u * (((frameMap z w) 1:ℂ)*u 1 + ((frameMap z w) 2:ℂ)*u 2))
  obtain ⟨_,a,b,_⟩ := zoom_slots hd he ht k
  rw [a,b]
  dsimp only [u]
  push_cast
  ring

theorem ray_derivative_slot (g : Generators m) (hd : det z (perp z) = 1)
    (he : 0 < e) (ht : 0 < r₀) (f : CompactTransfer) (A : OpH) :
    operatorTest m e (pullTest (zoom hd he ht) f) (partialSum g he.le (rayWeights z) A) =
      Complex.I • (↑(e*r₀^5):ℂ) • operatorTest m e
        (pullTest (zoom hd he ht) (weightedTest f (slot 0))) A := by
  rw [transfer_generator g he]
  change partialSum g he.le (rayWeights z) (operatorTest m e _ A) = _
  rw [cut_partial,ray_slot g hd he ht f A 0 (y := z) (b := e*r₀^5)
    (fun k => (zoom_slots hd he ht k).1)]

theorem mixed_descent (h : testRelations t P q ℓ z w) (hd : det z (perp z) = 1)
    (hw : w 0 = 0) (hp : ray z w = 0) (he : 0 < e) (ht : 0 < r₀)
    (f : CompactTransfer) :
    let V := (rayAlgebra q.physical (companion_det hd)).cutBar q.cut he.le 0
    let X := operatorTest m e (pullTest (zoom hd he ht) f) ((P.point (ℓ 3)).block e)
    ‖V * X - X * V‖ ≤
      e*r₀^4 * ‖operatorTest m e (pullTest (zoom hd he ht) (weightedTest f (offsetSlot z w)))
        ((P.point (ℓ 1)).block e)‖ +
      e*r₀^5 * ‖operatorTest m e (pullTest (zoom hd he ht) (weightedTest f (slot 0)))
        ((P.point (ℓ 2)).block e)‖ := by
  intro V X
  have norm : ‖V * X - X * V‖ = ‖bandAct V false X‖ := by
    change _ = ‖rotatedAction V false X‖
    rw [rotatedAction,LinearMap.smul_apply,gradedAction_even,norm_smul,descentPhase_norm,one_mul]
  rw [norm]
  dsimp only [X]
  rw [← test_rotated m e _ V (fun x => (ray_motion q (companion_det hd) he x).2),
    second_cut h hd he,map_sub,offset_derivative_slot g hd hw hp he ht,
    ray_derivative_slot g hd he ht]
  refine (norm_sub_le _ _).trans_eq ?_
  simp only [norm_smul,Complex.norm_I,one_mul,Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ e*r₀^4),
    Real.norm_of_nonneg (by positivity : 0 ≤ e*r₀^5)]

#print axioms XuGap.EnergyUnits.offset_derivative_slot
#print axioms XuGap.EnergyUnits.ray_derivative_slot
#print axioms XuGap.EnergyUnits.mixed_descent
end EnergyUnits
end XuGap
