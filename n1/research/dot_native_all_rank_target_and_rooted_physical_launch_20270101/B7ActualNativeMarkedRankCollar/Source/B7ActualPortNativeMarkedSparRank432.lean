import YM.CF.Brace.Quartz
import YM.CF.Paige.Grasp
import ActualPortSeamCovariance432
import YM.CF.Index.Compare

/-! Exact rank of the native marked first-male raw projector at any
literal AP cut, without invoking an author target or a new color model. -/
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Index.Section Matrix
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder
noncomputable section
set_option maxHeartbeats 1000000
variable {B m L:Side}{j:ℕ}{ho:Odd L.val}{T:Script Male}{Y:Pricing j L ho T}{e:ℝ}

theorem actualPortNativeMarkedSparRank432(P:Grasp Y B e)(k:P.roundZ≤(CSide m B).val)
    (U:Skin m B)(hU:Guard U e)(d:Site (CSide m B)):
    (spar j firstM U).rank=(projector (frame matter (links U) d).H).rank:=by
  let W:=links U
  have hb:PlaqBound matter W (1/60):=plaq_lens P.baseY hU
  have hs:projector (frame matter W d).H=twist (actualPortSeamUnitary432 (CSide m B) YM.CF.SU.Slot d) (projector (frame matter W (northZ m B)).H):=by
    change projector (frame matter W d).H=twist _ (projector (frame matter W (anticut _)).H)
    rw [←actualPortSeamHermitian432 d matter W,←projector_twist (band matter W (anticut _) hb)]
  calc
    _=(projector (frame matter W (northZ m B)).H).rank:=by
      rw [frame_init P.topB P.baseY (P.couture k firstM) hU,portW,Matrix.rank_submatrix] <;> rfl
    _=_:=by rw [hs,rank_twist]
end
end Paper
#print axioms Paper.actualPortNativeMarkedSparRank432
