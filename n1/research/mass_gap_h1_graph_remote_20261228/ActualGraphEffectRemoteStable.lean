import XuGap.ActualGraphRemotePreserves
import XuGap.ActualDoubleEnergyRegular
import XuGap.ActualCoreResolventAllPositive
noncomputable section
namespace XuGap
open Filter Topology
open scoped InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (D : Submodule ℂ H) (N F G Q Qadj : Module.End ℂ D)

theorem actualGraphEffect_remoteStable (hN : PowerCore N)
    (hF : EnergyRegular N F) (hG : EnergyRegular N G)
    (h : ∀ x y : D, ⟪(F x:H),(y:H)⟫_ℂ = ⟪(x:H),(G y:H)⟫_ℂ)
    (hq : ∀ x y : D, ⟪(Q x:H),(y:H)⟫_ℂ = ⟪(x:H),(Qadj y:H)⟫_ℂ)
    (hQ : SmoothSmear N Q) (c : ℂ) (hc : c*c=1)
    (hcommF : Q*F = c • (F*Q)) (hcommG : Q*G = c • (G*Q))
    (t : ℝ) (ht : 0 < t) :
    ∃ R : GraphSpace H →L[ℂ] GraphSpace H,
      CoreInverse (actualDoubleOff D (-G) F) t R ∧
      CoreInverse (-(actualDoubleOff D (-G) F)) t (ContinuousLinearMap.adjoint R) ∧
      PreservesGraph R (actualDoubleDiagonal D Q (c • Q)) ∧
      PreservesGraph (ContinuousLinearMap.adjoint R) (actualDoubleDiagonal D Q (c • Q)) ∧
      (actualFieldGraph D Q Qadj hN.dense hq).Stable
        ((actualFieldGraph D F G hN.dense h).effect t) ((actualFieldGraph D F G hN.dense h).effect t) := by
  let S := actualDoubleOff D (-G) F
  let M := actualDoubleDiag D N
  let Q' := actualDoubleDiagonal D Q (c • Q)
  have hcore : PowerCore M := actualDoubleDiag_Core D N hN
  have hr : EnergyRegular M S := actualDoubleOff_regular D N (-G) F hG.neg hF
  have hskew : CoreSkew S := actualDoubleOff_skew D F G h
  obtain ⟨R,r,radj⟩ := actualEnergyRegular_resolvent hcore hr hskew t ht
  have hc1 : ‖c‖ ≤ 1 := by
    have hn := congrArg norm hc
    rw [norm_mul,norm_one] at hn
    nlinarith [norm_nonneg c]
  obtain ⟨m,C,hC,hQ⟩ := hQ
  have hsmear : SmoothSmear M Q' :=
    ⟨m,2*C,by positivity,actualDoubleDiagonal_smooth_bound D N Q c m C hC hc1 hQ⟩
  have hcomm : Commute S Q' :=
    actualDoubleOff_remote_commute D F G Q c hc hcommF hcommG
  have hpres := r.preserves hcore hr hskew hsmear hcomm
  have hadj := radj.preserves hcore hr.neg hskew.neg hsmear hcomm.neg_left
  exact ⟨R,r,radj,hpres,hadj,actualGraphEffect_remoteStable_from_resolvent D Q c F G Qadj
    hN.dense h hq hc t R r hpres⟩

#print axioms XuGap.actualGraphEffect_remoteStable
end XuGap
