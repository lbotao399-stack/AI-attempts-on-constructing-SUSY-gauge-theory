import RealizeSmears
import LocalBounds.SpinSmears

/-!
# Covariance of real smears and the physical vacuum
-/
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate Matrix MatrixGroups
namespace XuGap
namespace EnergyUnits
open Compose UniformGradient
open Continuum (PointFamily Motion Generators Sector Charges hookTests)

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5500

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {L ι : Type} [Group L] [TopologicalSpace L] {J : JointSpectrum H}
    {Z : ContinuumSector J L ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F} [MeasurableSpace L] {B : SpinKinematics Z.action}
    {R : SpinSlots 1 5 →ₗ[ℂ] V} (A : SpinMultiplet C B R)
    {s : Sector J.resolution.smooth} {m : Motion s} {g : Generators m}
    {Λ : Type*} {P : PointFamily m Λ} (q : Charges g P.grade)
    {encode : Hook.S → τ} {T : SL2 → H ≃ₗᵢ[ℂ] H} {h : SL2} {r : L}

omit [MeasurableSpace L] in
theorem vacuum_spin (same : q.physical = Z.fields.susy) (r : L) :
    Z.action.transform r s.Ω = s.Ω := by
  have a : J.cut 0 s.Ω = (s.Ω:H) := by
    have h := shared_cut q same (le_refl (0:ℝ))
    have i := congrArg Subtype.val (DFunLike.congr_fun h (s.Ω:H))
    exact i.symm.trans (s.fix le_rfl)
  have k := J.vacuum_projection Z.fields.vacuum Z.fields.normalized Z.ground Z.unique s.Ω
  rw [a] at k
  apply Subtype.ext
  change (Z.action.motion r).W s.Ω = (s.Ω:H)
  conv_lhs => rw [k,map_smul,Z.fixed]
  exact k.symm

theorem spin_move (same : q.physical = Z.fields.susy)
    (mat : B.matrix r = (↑(h⁻¹) : Mat2)ᵀ.mulVecLin)
    (t : Spacetime) (x : J.resolution.smooth) :
    Z.action.transform r (m.move (spinTest h t) x) = m.move t (Z.action.transform r x) := by
  obtain ⟨w,rfl⟩ : ∃ w, coordinates (Z.action.position r w) = t := by
    obtain ⟨z,rfl⟩ := coordinates.surjective t
    obtain ⟨w,rfl⟩ := (Z.action.position r).surjective z
    exact ⟨w,rfl⟩
  rw [position_match mat]
  apply Subtype.ext
  change (Z.action.motion r).W (m.U (coordinates w) x) =
    m.U (coordinates (Z.action.position r w)) ((Z.action.motion r).W x)
  rw [translation_match q same,translation_match q same,← map_neg]
  exact (Z.action.covariant r (-w) x).symm

theorem spin_integral (same : q.physical = Z.fields.susy) (split : splitTests C encode)
    (mat : B.matrix r = (↑(h⁻¹) : Mat2)ᵀ.mulVecLin) {f : Hook.S} (hf : HasCompactSupport f.val)
    (v : V) (x y : J.resolution.smooth) :
    ⟪x,D1.tested (sameFields same F) (encode f) v y⟫_ℂ =
      ⟪Z.action.transform r x,D1.tested (sameFields same F) (encode (spinTestFunction h f))
        (A.act r v) (Z.action.transform r y)⟫_ℂ := by
  rw [tested_integral q same split hf,tested_integral q same split (spin_test_compact h hf)]
  rw [← (spin_volume h).integral_comp' (f := (spinTest h).toHomeomorph.toMeasurableEquiv)
    (fun t => (f.val t : ℂ) * C.point v (m.move t x) (m.move t y))]
  apply integral_congr_ae
  filter_upwards with t
  change (f.val (spinTest h t) : ℂ) * C.point v
    (m.move (spinTest h t) x) (m.move (spinTest h t) y) = _
  rw [A.point r v,spin_move q same mat,spin_move q same mat]
  rfl

theorem spin_tested (same : q.physical = Z.fields.susy) (split : splitTests C encode)
    (mat : B.matrix r = (↑(h⁻¹) : Mat2)ᵀ.mulVecLin) {f : Hook.S} (hf : HasCompactSupport f.val)
    (v : V) (y : J.resolution.smooth) :
    Z.action.transform r (D1.tested (sameFields same F) (encode f) v y) =
      D1.tested (sameFields same F) (encode (spinTestFunction h f)) (A.act r v)
        (Z.action.transform r y) := by
  apply ext_inner_left ℂ
  intro z
  obtain ⟨x,rfl⟩ : ∃ x, Z.action.transform r x = z := ⟨_,Z.action.transform_inv r z⟩
  rw [Z.action.transform_inner]
  exact spin_integral A q same split mat hf v x y

#print axioms XuGap.EnergyUnits.vacuum_spin
#print axioms XuGap.EnergyUnits.spin_move
#print axioms XuGap.EnergyUnits.spin_integral
#print axioms XuGap.EnergyUnits.spin_tested
end EnergyUnits
end XuGap
