import SeaTranslations.MatrixRead

/-! Two consequences of the same change of variables. The coordinate price is the identity insertion and the full complex singlet is the negative hopping insertion. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaTranslations

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)

variable (x : Site s.reference.geometry.n) (μ l : Fin 4) (a : Fin 3)

include hs in
theorem read_budget (j : Slot s.reference.geometry.n) :
    (diagRead s (fun _ => 1) j).re = budget s (readRow s j) := by
  rw [diagRead_eq]
  exact mixed_diag hs (f:=readRow s j) continuous_const

include hs in
theorem read_singlet :
    diagRead s (fun U => forward U μ) (x,l,a) = -singlet s x μ l := by
  have t : (fun U : Field s => forward U μ (x,l,a)) = walkRow μ (x,l,a) :=
    funext (fun U => forward_row U μ (x,l,a))
  rw [diagRead_eq,t,← neg_neg (mixed _ _ _),← original hs,link_identity hs,
    singlet_formula hs _ _ _ 0]

include hs in
theorem budget_exchange (g : Symmetry s.reference.geometry.n)
    {j k : Slot s.reference.geometry.n} (e : At g.basis j k) :
    budget s (readRow s j) = budget s (readRow s k) := by
  rw [← read_budget hs,← read_budget hs,
    diag_exchange hs g (fun _ => 1) (fun _ => 1) e (fun _ => g.basis.act_one)]

#print axioms XuGap.SeaTranslations.read_budget
#print axioms XuGap.SeaTranslations.read_singlet
#print axioms XuGap.SeaTranslations.budget_exchange

end XuGap.SeaTranslations
