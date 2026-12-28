import EdgePositions

/-! # Signs at both translated sites and polarization of the two point operators -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {Ω : H}
    {R : ℝ → ℝ → H →L[ℂ] H} {Q : ℝ → Set (H →L[ℂ] H)}
    {C A p c δ B N : ℝ} {m b n : ℕ}


set_option maxHeartbeats 400000
open Metric Compose
open Continuum (Ops Sector Motion Generators Charges PointFamily)
variable {J : JointSpectrum H} {s : Sector J.resolution.smooth}
    {d e r : ℝ} {z w : ℂ} {X Y : Ops J.resolution.smooth}
    {G : Module.End ℂ J.resolution.smooth}
local notation "Oph" => H →L[ℂ] H

omit [CompleteSpace H] in
theorem edge_stage_moved (J : JointSpectrum H) (hd : 0 < d)
    (x : FourMomentum) (hx : 0 < x.1) (A B : Oph) :
    edgeLift J d x * edgeStage J d (edgeShift J x * A * edgeReturn J x)
      (edgeReturn J x * B * edgeShift J x) x.1 * edgeLift J d x =
    J.read (external_wave x d) *
      (J.cut d * A * J.read (euclidean_wave x) * B * J.cut d) * J.read (external_wave x d) := by
  calc
    _ = (edgeLift J d x * J.cut d * edgeShift J x) * A *
        (edgeReturn J x * edgeWave J x.1 * edgeReturn J x) * B *
        (edgeShift J x * J.cut d * edgeLift J d x) := by
      simp only [edgeStage,mul_assoc]
    _ = _ := by
      rw [edge_external J hd x hx,edge_external_right J hd x hx,edge_middle J x hx]
      simp only [mul_assoc]

omit [CompleteSpace H] in
theorem edge_mixed_algebra (P A B W L : Oph) :
    L * (P * (A+B) * W * (A+B) * P) * L -
      L * (P * A * W * A * P) * L - L * (P * B * W * B * P) * L =
    L * (P * A * W * B * P) * L + L * (P * B * W * A * P) * L := by
  simp only [add_mul,mul_add]
  abel

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {L ι : Type} [Group L] [TopologicalSpace L]
    {Z₀ : ContinuumSector J L ι} {F : PointMultiplet Z₀.fields.susy V τ}
    {C₀ : MultipletChart Z₀ F}
    {m₀ : Motion s} {g₀ : Generators m₀} {Λ : Type*} {P₀ : PointFamily m₀ Λ}
    (q : Charges g₀ P₀.grade)

theorem edge_motion (same : q.physical = Z₀.fields.susy) (x : FourMomentum) :
    m₀.U (edgePlace x) = edgeReturn J x ∧ m₀.U (-edgePlace x) = edgeShift J x := by
  have h : (-(0,(-1/2:ℝ) • x.2) : FourMomentum) = (0,(1/2:ℝ) • x.2) := by
    simp [neg_div]
  rw [edgePlace,← map_neg,translation_match q same,translation_match q same,neg_neg]
  constructor
  · change J.U (splitPosition (-(jointVector _))) = _
    rw [← map_neg,split_jointVector,h]
    rfl
  rw [JointSpectrum.move,split_jointVector]
  rfl

theorem edge_block_value (A : Continuum.Point s) (v : ℂ) (x : Spacetime) (he : 0 < e) :
    edgeBlock m₀ A v x e = m₀.U (-x) * (A.block e + v • s.P e) * m₀.U x := by
  have h : m₀.U (-x) * s.P e * m₀.U x = s.P e := by
    rw [mul_assoc,(ambient_reduce m₀ he.le x).eq,← mul_assoc,← m₀.add,neg_add_cancel,
      m₀.zero,one_mul]
  rw [edgeBlock,heat_point_orbit _ _ he,mul_add,add_mul,mul_smul_comm,smul_mul_assoc,h]

#print axioms XuGap.EnergyUnits.edge_stage_moved
#print axioms XuGap.EnergyUnits.edge_mixed_algebra
#print axioms XuGap.EnergyUnits.edge_motion
#print axioms XuGap.EnergyUnits.edge_block_value

end EnergyUnits
end XuGap
