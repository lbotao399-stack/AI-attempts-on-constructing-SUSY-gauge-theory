import ActualOldRawTaggedBoxL1_432

/-! Same actual RawGeo positive J (not a forced new J+1
history value). Generalize the natural J and split only its
actual positivity; the existing exact J-fold sample mass
proof is reused. Source-only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualRepairedGaugeFrame851 XuGap.ActualReplicaParent851
  XuGap.ActualOldReverseRawTaggedPredictor432
open scoped BigOperators
variable {n m:ℕ}[NeZero n][NeZero m]
variable {Patch Order TagA TagB Edge Face:Type*}
 [Fintype Patch][Fintype Order][Nonempty Order][Fintype TagA][Nonempty TagA]
 [Fintype TagB][Nonempty TagB][Fintype Edge][Fintype Face]
variable (L J p:ℕ)(hL:0<L)(hJ:0<J)(hn:n=L*m)
variable (hodd:2*((L-1)/2)=L-1)(hp:0<p)(hpn:p≤n)
variable (hcap:J*((L-1)/2)≤(p-1)/2)
local notation "D" => ActualOldOffsetChoice432 L J
local notation "P" => ActualOldFramePatchIndex432 p
local instance : Nonempty (Fin 4→Fin L):=⟨fun _=>⟨0,hL⟩⟩
variable (G:RawPredictorGeometry (n:=n)(m:=m)(Patch:=Patch)(Order:=Order)
  (TagA:=TagA)(TagB:=TagB)(Box:=Fin 4→Fin L)(Edge:=Edge)(Face:=Face) J)
variable (hGL:G.L=L)
variable (eP:Patch≃P)
variable (hSite:∀y x,G.site y x=actualOldFramePatchSite432 (fineCenter L hL hn y) p (eP x))
variable (hMember:∀e d,
  eP (G.sampleLeft e (G.decode e d))=actualOldSamplePatchIndex432 L J p hodd hp hcap d ∧
  eP (G.sampleRight e (G.decode e d))=actualOldSamplePatchIndex432 L J p hodd hp hcap d)

theorem actualOldRawTaggedBondBoxL1PositiveJ432
    (U:Config n)(a:Site m→TagA)(b:Link m→TagB)
    (g:Site n→SU2)(c:Site m→SU2)(e:Link m)
    (hδ:0<G.δQ)(hδ1:G.δQ<1)(Kf Kg Bsum:ℝ)
    (frameBound:∀y∈({e.1,advance e.1 e.2}:Finset (Site m)),
      (∑x:P,chord ((c y)⁻¹*rawSelectedFrame432 G U a y (eP.symm x)*
        (g (actualOldFramePatchSite432 (fineCenter L hL hn y) p x))⁻¹))≤
          Kf*(L:ℝ)^2*Bsum)
    (straightBound:
      (∑e'∈actualOldStraightPatchReadSet432 (fineCenter L hL hn e.1) p L e.2,
        chord (gaugeFrame g U e'))≤Kg*(L:ℝ)*Bsum):
    chord (actualOldCommonFrame432 (c e.1) (c (advance e.1 e.2))
        (rawPredictor432 G U a b hδ1.le e))≤
      (2/G.δQ)*(2*Kf+Kg)*((L:ℝ)^2)⁻¹*Bsum:=by
  cases J with
  | zero=>omega
  | succ J=>exact actualOldRawTaggedBondBoxL1_432 L J p hL hn hodd hp hpn hcap
      G hGL eP hSite hMember U a b g c e hδ hδ1 Kf Kg Bsum frameBound straightBound

end Step17Source.Occupied.Marked
