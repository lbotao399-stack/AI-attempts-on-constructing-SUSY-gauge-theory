import SeaZero.Product

/-! The raw neighbour law at strict zero is determined by the same signed colour channel for every height test. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaZero

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
open SeaTranslations
open SeaFilter
open SeaWidths SeaGeometry
open SeaEndpoint
variable (r : FixedRegulator) (x : Site r.geometry.n) (i l : Fin 4) (a b : Fin 3)

def raw (s : ActualU1ResidualStage) (x : Site s.reference.geometry.n) (i l : Fin 4)
    (a b : Fin 3) (q : Spectator s) :=
  value s (outgoing s x i l b) (mateAt s x l a) q

theorem raw_limit {q : Spectator (bare r)} (hq : Measurable q) (bq : ∀ z, ‖q z‖ ≤ 1) :
    Tendsto (fun j => raw (stage r j) x i l a b q) atTop (𝓝 (raw (bare r) x i l a b q)) := by
  have t := value_limit (r:=r)
    (read_control (advance x i,otherSpin i l,b))
    (paired_control (read_control (x,l,a))) hq bq
  unfold raw outgoing mateAt
  simp only [pairedFamily,readRow] at t ⊢
  exact t

theorem lift_at (j : ℕ) {φ : Test} (hφ : Measurable φ) (bφ : ∀ z, ‖φ z‖ ≤ 1) :
    (∫ z, φ z * polarity a b z ∂productLaw (stage r j) a b) =
    -(coefficient (s:=bare r) x i l * raw (stage r j) x i l a b
      (φ ∘ jointReport (s:=bare r) (.edge x i))) := by
  rw [← (joint (stage_rho r j) x i l a b).2.2.2 φ hφ bφ]
  unfold raw jointReport SeaHopping.coefficient
  rfl

theorem edge_formula {φ : Test} (hφ : Measurable φ) (bφ : ∀ z, ‖φ z‖ ≤ 1) :
    -(coefficient (s:=bare r) x i l * raw (bare r) x i l a b
      (φ ∘ jointReport (s:=bare r) (.edge x i))) =
      ∫ z, φ z * polarity a b z ∂edgeLaw r a b := by
  have t := edge_limit r a b (hφ.mul (polarity_meas a b))
    (fun z => by rw [norm_mul,polarity_unit,mul_one]; exact bφ z)
  simp_rw [lift_at r x i l a b _ hφ bφ] at t
  have h := raw_limit r x i l a b
    (hφ.comp (joint_meas (s:=bare r) (.edge x i))) (fun _ => bφ _)
  exact tendsto_nhds_unique (h.const_mul (coefficient (s:=bare r) x i l)).neg t

theorem edge_norm {φ : Test} (hφ : Measurable φ) (bφ : ∀ z, ‖φ z‖ ≤ 1) :
    ‖raw (bare r) x i l a b (φ ∘ jointReport (s:=bare r) (.edge x i))‖ =
      ‖∫ z, φ z * polarity a b z ∂edgeLaw r a b‖ := by
  rw [← edge_formula r x i l a b hφ bφ,norm_neg,norm_mul,coefficient_unit,one_mul]

#print axioms XuGap.SeaZero.raw
#print axioms XuGap.SeaZero.raw_limit
#print axioms XuGap.SeaZero.lift_at
#print axioms XuGap.SeaZero.edge_formula
#print axioms XuGap.SeaZero.edge_norm

end XuGap.SeaZero
