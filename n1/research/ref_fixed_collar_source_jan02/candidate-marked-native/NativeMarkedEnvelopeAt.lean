import NativeMarkedBeam
import MarkedLiteralEnvelope
import YM.CF.Pyx.Pull
import YM.CF.Girt.Lane
set_option autoImplicit false
noncomputable section
namespace YM.CF.Pyx
open Function NormedSpace Filter Metric Lattice Wilson Laurent Finset MeasureTheory RG Precision Tree Push.SectorMeasure AnalyticBridge.LocalGaussianLaws
open Cube SU Fock Skye Scree Spire Dial Laic Pec Hest Hive
open scoped Topology ContDiff BigOperators InnerProductSpace ComplexConjugate NNReal ENNReal Matrix MatrixOrder Kronecker Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
open Rush Tulip Vault Paige Drapes Peaks Brace Branch Lat Kennel CF.Jet Pressure
open Girt Scroll Broc
variable {B C L:Side}{j:ℕ}{ho:Odd L.val}{Y:Pricing j L ho (Thread j)}{e:ℝ}
variable {M:Side}
variable {P:Grasp Y B e} {G:Ratio (CSide M B) (mid C B)}
    {R:GramM (mid C B)}{F₁:Scree.Loom (mid M B)}{F₂:Scree.Loom (mid C B)}{q:Chi}{u:ℝ}
variable (X:BaseL P G R F₁ F₂ q u)
    (T:StepData (Domain M B) (Domain C B))(p:T.ratio=ratio G)(t:T.patch.Branches T.kernel SU.group)
variable (Q:Op SU.Slot)

/-- Actual native Borel envelope for the marked integrated kernel.
`Pyx.flex` specifically accepts arbitrary input Envelope W and uses
actual repaired JointB heat continuity and tagged-kernel envelopes.
`scaleW` is a fixed continuous linear map. No original unmarked
RelayZ.fed or uniform inverse spectral estimate is used. -/
lemma marked_joint_envelope (ρ : Orbit (mid C B)→Phys (mid C B)) (hρ : RG.Envelope ρ) :
    RG.Envelope (fun z:Orbit (mid M B)×Orbit (mid C B)=>
      Scree.markedIntegrated (R':=R) (A:=F₁) (A':=F₂) (G:=G) (T:=T) (q:=q) (d:=u) (Q:=Q) ρ z.1 z.2) := by
  let W (z:Orbit (mid M B)×Orbit (mid C B)) := ρ z.2
  have hW : Envelope W := snap hρ measurable_snd
  have hF (D : Forest (ratio G)) : Envelope (fun z:Orbit (mid M B)×Orbit (mid C B)=>
    Scree.markedCarrier (R':=R) (A:=F₁) (A':=F₂) (G:=G) (T:=T) (q:=q) (d:=u) (Q:=Q) ρ D z.1 z.2) := by
    let K:=scaleW (mid M B) Q
    have hh := flex P G R F₁ F₂ q u X T p t D W hW
    have he := pole_w _ K K.continuous hh
    convert he using 1
    funext z
    unfold Scree.markedCarrier tale W
    rw [map_smul,ans]
  unfold Scree.markedIntegrated
  exact Env.scale (Envelope.const _) (Env.total _ hF)

/-- Borel boundedness gives joint Bochner integrability on the actual
normalized product CITY probability measures for this marked density. -/
lemma marked_joint_integrable (ρ : Orbit (mid C B)→Phys (mid C B)) (hρ : RG.Envelope ρ) :
    Integrable (fun z:Orbit (mid M B)×Orbit (mid C B)=>
      Scree.markedIntegrated (R':=R) (A:=F₁) (A':=F₂) (G:=G) (T:=T) (q:=q) (d:=u) (Q:=Q) ρ z.1 z.2)
      ((city (mid M B)).prod (city (mid C B))) :=
  Env.integrableX (marked_joint_envelope X T p t Q ρ hρ) _

/-- Every finite marked conditional block again produces a bounded
measurable density; permits the next selected block without a new
integrability hypothesis. -/
lemma marked_stove_envelope (ρ : Orbit (mid C B)→Phys (mid C B)) (hρ : RG.Envelope ρ) :
    RG.Envelope (Scree.markedStove (R':=R) (A:=F₁) (A':=F₂) (G:=G) (T:=T) (q:=q) (d:=u) (Q:=Q) ρ) :=
  Env.marginal (marked_joint_envelope X T p t Q ρ hρ) _

/-- Source geometric data for arbitrary marked beam from the ACTUAL
native BaseL and branch-kernel theorem. All selected rescalings are
covered by marked_wheel, derived from the actual normalized wave
factor and invariant free chiral reference line. -/
def actual_marked_relay : Scree.MarkedRelay (P:=P) (R':=R) (A:=F₁) (A':=F₂) (G:=G) (T:=T) (q:=q) (d:=u) (Q:=Q) :=
  ⟨marked_wheel _ _, X.power,p,X.size,X.pe,T.isKernel t R.beta,
    fun D V W=>X.trial D (F₂ W) V⟩

/-- Exact marked partition-read preservation at one actual native
stochastic block, with all Borel and finite-integrability obligations
discharged from the same native BaseL and actual arbitrary mark envelope. -/
theorem actual_marked_balance (ρ : Orbit (mid C B)→Phys (mid C B)) (hρ : RG.Envelope ρ) :
    (∫ V,beamZ (mid M B)
      (Scree.markedStove (R':=R) (A:=F₁) (A':=F₂) (G:=G) (T:=T) (q:=q) (d:=u) (Q:=Q) ρ V) ∂city (mid M B))=
      ∫ W,beamZ (mid C B) (ρ W) ∂city (mid C B) :=
  Scree.marked_balance (actual_marked_relay X T p t Q) ρ (marked_joint_integrable X T p t Q ρ hρ)

/-- Apply actual native marked beam to the literal Fine injection on
the same raw fine density, with exact physical source mark shape. -/
theorem actual_literal_marked_step
    (hn : 1<(mid C B).val)
    (F : Paper.GaugeField ((mid C B)*2)→Paper.Grassmann (mid C B))
    (hF : Paper.MarkedLiteralEnvelope.Expands F)
    (ρ : Orbit (mid C B)→Phys (mid C B)) (hρ : Envelope ρ) :
    (∫ V,beamZ (mid M B) (Scree.markedStove (R':=R) (A:=F₁) (A':=F₂) (G:=G) (T:=T) (q:=q) (d:=u) (Q:=Q)
        (Paper.MarkedLiteralEnvelope.injectMark F ρ) V) ∂city (mid M B)) =
      ∫ W,Paper.FixedLiteralMark.read (mid C B) (F (Paper.CityLiteralRead.literalize W)) (ρ W) ∂city (mid C B) := by
  have hh := Paper.MarkedLiteralEnvelope.injected_envelope F hF ρ hρ
  rw [actual_marked_balance X T p t Q _ hh]
  apply integral_congr_ae
  exact Eventually.of_forall (Paper.MarkedLiteralEnvelope.inject_read_all hn F ρ)

end YM.CF.Pyx
