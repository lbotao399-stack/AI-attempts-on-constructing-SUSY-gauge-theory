import FrameRotations.FreeAction
import LatticeDag.Split.Charges.WardLeaves

/-! One right Weyl rotation exchanges the two dotted components. Check it on the free letters and independently on the given labels. -/

noncomputable section

open Filter Topology Set Function
open GoT GoT.WardLib GoT.WardLib.UnitaryMean GoT.WardLib.Reducible
open LatticeGap LatticeDag LatticeDag.RingSplit
open LatticeDag.RingSplit.FreeModel
open Recon.Free
namespace FrameRotations

def exchange : G := (1,Sl2.wl)

theorem exchange_mu : rS exchange (μb 0) = μb 1 := by
  simp [exchange,rS_μb,Sl2.wl,Fin.sum_univ_two,Matrix.SpecialLinearGroup.coe_inv,
    Matrix.adjugate_fin_two]

theorem exchange_alg (x : FreeModel.Alg) : rotA exchange (Qb 0 x) = Qb 1 (rotA exchange x) := by
  have b := der_comp (isDer_Qb 0) (isDer_Qb 1) (sub_sg (-1) _ _) (φ := rotA exchange) 1
    (by simp) (by simp [-rS_μb,exchange_mu]) (by simp [-rS_μb,exchange_mu]) (by simp) x
  rwa [one_smul] at b

theorem exchange_free (N : ℕ) (x : freeM.X N) :
    freeM.rot (N+1) exchange (freeM.δb N 0 x) =
      freeM.δb N 1 (freeM.rot N exchange x) := by
  apply Recon.Free.inc_inj
  change inc (N+1) (rt (N+1) exchange (dq N 0 x)) = inc (N+1) (dq N 1 (rt N exchange x))
  rw [inc_rot grade colour',inc_dq grade colour',inc_dq grade colour',inc_rot grade colour',
    exchange_alg]

theorem exchange_label {T : Theory} (p : Charges.ChargeSpinT T) (v : T.L) :
    T.rot exchange (T.δb 0 v) = T.δb 1 (T.rot exchange v) := by
  unfold exchange
  rw [p.spinb]
  simp [Sl2.wl,Fin.sum_univ_two,Matrix.SpecialLinearGroup.coe_inv,Matrix.adjugate_fin_two]

end FrameRotations

#print axioms FrameRotations.exchange_mu
#print axioms FrameRotations.exchange_alg
#print axioms FrameRotations.exchange_free
#print axioms FrameRotations.exchange_label
