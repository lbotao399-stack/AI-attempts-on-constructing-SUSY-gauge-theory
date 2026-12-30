import Map.Center
import WardProof.SpectrumModel
import GoT.Proof.SymbolBound
import GoT.Proof.VectorMeasure
import GoT.Proof.BorelCalculus
import GoT.Proof.CalculusLaws
import GoT.Proof.JointSpectrum
import GoT.Proof.EnergyDense
import XuGap.ActualCommonCenterStarAlgebra

/-! Part of node C2: in a theory with several vacua the bounded operators that commute with all fields commute with each
other (upstream's `actualCommonGraph_exactAbelian`). Open: `Φ` for such a theory (our bridge builds it from `SYM`), and
the decomposition over this commutative algebra. -/

noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix Filter Topology MeasureTheory Set
open GoT GoT.Ward LatticeGap
namespace LatticeMap
variable {T : Theory} {b : Base T}

/-- The joint spectrum of upstream only needs the forward cone. -/
theorem base (JS : Stmt.JointSpectrum) (ED : Stmt.EnergyDense) (h : T.U.SpectrumIn forwardCone) :
    Nonempty (Base T) := by
  obtain ⟨K⟩ := JS T.H T.U h
  refine ⟨{ K := K, J := WardProof.SpectrumModel.joint K, read := fun _ _ => rfl, measure := fun _ => rfl,
            smooth := ?_, trans := fun x v => ?_ }⟩
  · refine le_antisymm (fun v hv => ?_) fun v hv => WardProof.SpectrumModel.rapid_of_smooth K h ED hv
    exact contDiff_infty.mpr fun n => WardProof.SpectrumModel.smooth_of_rapid K h n v hv
  · rw [← K.trans]
    change K.read (fun p => XuGap.translationWave (XuGap.splitPosition x) (Ward.lowMomentum p)) v = _
    simp only [WardProof.SpectrumModel.wave]

variable (Φ : XuGap.ContinuumFields b.J.resolution (Bool × Lab T))

theorem commutant_commutative (h : Fields T) (P : FieldPins b Φ) (X Y : T.H →L[ℂ] T.H)
    (hX : XuGap.GraphComm b.J.resolution.dense (Φ.fields univ) X)
    (hY : XuGap.GraphComm b.J.resolution.dense (Φ.fields univ) Y) : Commute X Y :=
  let ⟨hD, hG, hT⟩ := center_inputs h P
  XuGap.actualCommonGraph_exactAbelian Φ hD hG hT X Y hX hY

end LatticeMap
