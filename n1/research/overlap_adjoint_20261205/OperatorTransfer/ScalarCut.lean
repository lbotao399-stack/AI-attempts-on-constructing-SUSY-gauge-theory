import RayDivision
import LocalBounds.CompactFields

/-!
# First descent at the unsmeared point

Only the identities tested against compact functions are used.
The limits of both cut actions are taken at the same fixed energy.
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
    {w : Momentum}

theorem point_concentrate (g : Generators m) (pos : ∀ v : D, 0 ≤ (⟪v,s.energy v⟫_ℂ).re)
    (he : 0 < e) (A : Point s) :
    Tendsto (fun j => cutAt s e (siteRead g pos A j 0)) atTop (𝓝 (A.block e)) := by
  simpa only [Translations.origin] using site_cut_limit g pos A he 0

theorem same_block (g : Generators m) (pos : ∀ v : D, 0 ≤ (⟪v,s.energy v⟫_ℂ).re)
    {a b : Λ} (h : ∀ f : t.compact, (P.read g pos t a f).act = (P.read g pos t b f).act)
    (he : 0 < e) : (P.point a).block e = (P.point b).block e := by
  apply tendsto_nhds_unique (point_concentrate g pos he _)
  refine (point_concentrate g pos he (P.point b)).congr fun j => ?_
  exact congrArg (cutAt s e)
    (lift_eq (lift_point g pos t P b) (lift_point g pos t P a)
      (fun f => Subtype.ext (h f).symm) 0 (siteTest j))

theorem descent_cut (h : testRelations t P q ℓ z w) (hz : det z (perp z) = 1) (he : 0 < e) :
    let S := rayAlgebra q.physical (companion_det hz)
    bandAct (S.cutBar q.cut he.le 0) true ((P.point (ℓ 1)).block e) =
      partialSum g he.le (rayWeights z) ((P.point (ℓ 0)).block e) := by
  intro S
  let L := onBrackets (fun i => s.right he.le (g.π i)) (rayWeights z)
  let U := bandAct (S.cutBar q.cut he.le 0) true
  have ht (i) := point_concentrate g q.positive he (P.point (ℓ i))
  apply tendsto_nhds_unique ((U.continuous.tendsto _).comp (ht 1))
  refine ((L.continuous.tendsto _).comp (ht 0)).congr fun j => ?_
  let W i := siteRead g q.positive (P.point (ℓ i)) j 0
  change partialSum g he.le (rayWeights z) (cutAt s e (W 0)) =
    U (cutAt s e (W 1))
  rw [show U (cutAt s e (W 1)) =
    cutAt s e (rotatedAction (dottedField q z) true (W 1)) from
      (companion_cut q hz he (W 1)).symm]
  have h₁ : rotatedAction (dottedField q z) true (W 1) =
      translationAction (generatorField g (direction z)) (W 0) :=
    (read_relations h j 0).2.1
  rw [h₁,cutAt,dif_pos he]
  exact (translation_cut g he (direction z) (W 0)).symm

theorem scalar_division (h : testRelations t P q ℓ z w) (hz : det z (perp z) = 1)
    (f : CompactTransfer) (nz : ∀ k ∈ tsupport f.f, rayCoordinate z k ≠ 0)
    (he : 0 < e) (hr : 0 < ρ) :
    e*ρ*‖operatorTest m e (atScale f e ρ) ((P.point (ℓ 0)).block e)‖ ≤
      4*√e*‖operatorTest m e (atScale (quotient z f nz) e ρ) ((P.point (ℓ 1)).block e)‖ := by
  let S := rayAlgebra q.physical (companion_det hz)
  let Q := S.cutBar q.cut he.le 0
  let a := atScale (quotient z f nz) e ρ
  let Y := (P.point (ℓ 0)).block e
  let B := (P.point (ℓ 1)).block e
  have ht : bandAct Q true (operatorTest m e a B) =
      Complex.I • (↑(e*ρ):ℂ) • operatorTest m e (atScale f e ρ) Y := by
    rw [← test_rotated m e a Q (fun x => (ray_motion q (companion_det hz) he x).2)]
    have hh : bandAct Q true B = partialSum g he.le (rayWeights z) Y := descent_cut h hz he
    rw [hh,transfer_generator g he]
    change partialSum g he.le (rayWeights z) (operatorTest m e a Y) = _
    rw [cut_partial,divided g f nz he hr]
  have hq := (S.op_norm q.cut he.le 0).2
  have b : ‖bandAct Q true (operatorTest m e a B)‖ ≤ 4 * √e * ‖operatorTest m e a B‖ :=
    (rotated_norm Q _ _).trans (mul_le_mul_of_nonneg_right (by dsimp [Q]; linarith) (norm_nonneg _))
  rw [ht,norm_smul,Complex.norm_I,one_mul,norm_smul,Complex.norm_real,
    Real.norm_of_nonneg (mul_pos he hr).le] at b
  exact b

#print axioms XuGap.EnergyUnits.point_concentrate
#print axioms XuGap.EnergyUnits.same_block
#print axioms XuGap.EnergyUnits.descent_cut
#print axioms XuGap.EnergyUnits.scalar_division
end EnergyUnits
end XuGap
