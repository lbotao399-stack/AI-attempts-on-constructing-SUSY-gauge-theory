import ScalarCut
import MixedMomentum

/-!
# Second descent on the two external cuts

The companion charge acts on the even primitive. Both derivatives
survive with their original sign. The formulas are first proved for
line smears, then passed to the norm limit at fixed energy.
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

theorem second_cut (h : testRelations t P q ℓ z w) (hz : det z (perp z) = 1)
    (he : 0 < e) :
    let S₀ := rayAlgebra q.physical (companion_det hz)
    bandAct (S₀.cutBar q.cut he.le 0) false ((P.point (ℓ 3)).block e) =
      partialSum g he.le (vectorWeights (coordinates w)) ((P.point (ℓ 1)).block e) -
      partialSum g he.le (rayWeights z) ((P.point (ℓ 2)).block e) := by
  intro S₀
  let L := onBrackets (fun i => s.right he.le (g.π i)) (rayWeights z)
  let M := onBrackets (fun i => s.right he.le (g.π i)) (vectorWeights (coordinates w))
  let U := bandAct (S₀.cutBar q.cut he.le 0) false
  have ht (i) := point_concentrate g q.positive he (P.point (ℓ i))
  apply tendsto_nhds_unique ((U.continuous.tendsto _).comp (ht 3))
  refine (((M.continuous.tendsto _).comp (ht 1)).sub
    ((L.continuous.tendsto _).comp (ht 2))).congr fun j => ?_
  let W i := siteRead g q.positive (P.point (ℓ i)) j 0
  change partialSum g he.le (vectorWeights (coordinates w)) (cutAt s e (W 1)) -
    partialSum g he.le (rayWeights z) (cutAt s e (W 2)) = U (cutAt s e (W 3))
  have hu : U (cutAt s e (W 3)) = cutAt s e (rotatedAction (dottedField q z) false (W 3)) := by
    have ha : dottedField q z = (rayOp q (perp z)).dagger :=
      Subtype.ext ((dotted_act q z).trans (ray_dagger q _).symm)
    rw [ha]
    exact (ray_rotated q (companion_det hz) he false (W 3)).2.symm
  have a (x : Spacetime) (i) :
      partialSum g he.le (vectorWeights x) (cutAt s e (W i)) =
        cutAt s e (translationAction (generatorField g x) (W i)) := by
    rw [cutAt,dif_pos he]
    exact (translation_cut g he x (W i)).symm
  have b : translationAction (generatorField g (coordinates w)) (W 1) =
      translationAction (generatorField g (direction z)) (W 2) +
      rotatedAction (dottedField q z) false (W 3) := (read_relations h j 0).2.2.2
  rw [hu,a,show rayWeights z = vectorWeights (direction z) from rfl,a,b,map_add,
    add_sub_cancel_left]

theorem physical_derivative (g : Generators m) (he : 0 < e) (w : Momentum)
    (f : CompactTransfer) (A : OpH) :
    operatorTest m e f (partialSum g he.le (vectorWeights (coordinates w)) A) =
      Complex.I • transferLine m e A (fun k => f.f k * (⟪w,k⟫_ℝ : ℂ)) := by
  let c := fun i => (w i : ℂ)
  let X := operatorTest m e f A
  have h : operatorTest m e f (partialSum g he.le (vectorWeights (coordinates w)) A) =
      Complex.I • (cutLinear g he.le c * X - X * cutLinear g he.le c) := by
    rw [partialSum,map_sum,cutLinear,Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul,tested_bracket m e f _ (momentum_motion g he i),
      smul_mul_assoc,mul_smul_comm,← smul_sub,smul_smul,vectorWeights,mul_comm]
    rfl
  rw [h]
  dsimp only [X]
  rw [linear_transfer g he]
  apply congrArg (fun x => Complex.I • transferLine m e A x)
  funext k
  rw [PiLp.inner_apply,Complex.ofReal_sum]
  apply congrArg (fun x => f.f k * x)
  refine Finset.sum_congr rfl fun i _ => ?_
  change (w i:ℂ) * (k i:ℂ) = ↑(k i * w i)
  rw [Complex.ofReal_mul,mul_comm]

#print axioms XuGap.EnergyUnits.second_cut
#print axioms XuGap.EnergyUnits.physical_derivative
end EnergyUnits
end XuGap
