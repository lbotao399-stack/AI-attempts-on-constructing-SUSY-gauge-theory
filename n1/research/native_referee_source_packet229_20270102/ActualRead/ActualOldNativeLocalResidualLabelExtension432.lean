import ActualOldNativeLocalPrimitiveChart432
import ActualFirstNativePhysicalResolventKTRead432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851
open scoped Matrix BigOperators
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1300000
variable {n m:ℕ}[NeZero n][NeZero m]
variable (L:ℕ)(hL:0<L)(hn:n=L*m)(cutF:NativeSite n)(cutC:NativeSite m)(η K a:ℝ)
local notation "Read" => ActualOldNativeLocalPrimitiveRead432 n m
local notation "Chart" => ActualOldNativeLocalPrimitiveChart432 n m
local notation "rX" => (actualOldNativeLocalColumnRead432 (m:=m))
local notation "rF" => (actualOldNativeLocalAlignedRead432 (m:=m))
local notation "rC" => (actualOldNativeLocalCoarseRead432 (n:=n))
def actualOldNativeLocalPrimitiveResidual432(p:ActualOldNativeHeldPair432 n m)(z ζ:ℂ):=
  actualOldNativeFirstPhysicalResidual432 L hL hn cutF cutC η K a rX rF rC p.Vcolumn p.Vf p.Ustar z ζ
def actualOldNativeLocalPrimitiveResidualShape432(p q:ActualOldNativeHeldPair432 n m)(z ζ:ℂ):=
  actualOldNativeFirstPhysicalResidualShape432 L hL hn cutF cutC η K a rX rF rC
    p.Vcolumn p.Vf p.Ustar q.Vcolumn q.Vf q.Ustar z z ζ ζ
theorem actualOldNativeLocalResidualLabelExtension432(p:ActualOldNativeHeldPair432 n m)(z ζ:ℂ)
    (i j:ActualOldNativeSpinCompression432 n m)
    (r:(actualOldNativeLocalPrimitiveResidual432 L hL hn cutF cutC η K a p z ζ).Path i j)
    (δ:ℝ)(hδ0:0≤δ)(hδ:δ<2)
    (h:∀e∈(actualOldNativeLocalPrimitiveResidual432 L hL hn cutF cutC η K a p z ζ).reads i j r,
      actualOldNativeLocalPrimitiveChord432 p e≤δ):
    ∃v:Chart,‖v‖≤(Real.pi/2)*δ∧
      let q:=actualOldNativeLocalPrimitiveExp432 v
      (actualOldNativeLocalPrimitiveResidual432 L hL hn cutF cutC η K a p z ζ).coeff i j r=
        (actualOldNativeLocalPrimitiveResidual432 L hL hn cutF cutC η K a q z ζ).coeff i j
          ((actualOldNativeLocalPrimitiveResidualShape432 L hL hn cutF cutC η K a p q z ζ).shape i j r):=by
  classical
  let F:=actualOldNativeLocalPrimitiveResidual432 L hL hn cutF cutC η K a p z ζ
  let S:Finset Read:=(F.reads i j r).toFinset
  let v:=actualOldNativeLocalPrimitiveLog432 p S
  let q:=actualOldNativeLocalPrimitiveExp432 v
  have hc(e:Read)(he:e∈S):actualOldNativeLocalPrimitiveChord432 p e≤δ:=h e (List.mem_toFinset.mp he)
  have hLog:=actualOldNativeLocalPrimitiveLogExact432 p S δ hδ hc
  have hX(e:Link n)(he:∀w∈rX e,w∈S):p.Vcolumn e=q.Vcolumn e:=
    (hLog.1 e (he (.inl e) (by simp [actualOldNativeLocalColumnRead432]))).symm
  have hF(e:Link n)(he:∀w∈rF e,w∈S):p.Vf e=q.Vf e:=
    (hLog.2.1 e (he (.inr (.inl e)) (by simp [actualOldNativeLocalAlignedRead432]))).symm
  have hC(e:Link m)(he:∀w∈rC e,w∈S):p.Ustar e=q.Ustar e:=
    (hLog.2.2 e (he (.inr (.inr e)) (by simp [actualOldNativeLocalCoarseRead432]))).symm
  let hR:=actualFirstNativePhysicalResidualRead432 L hL hn cutF cutC η K a rX rF rC
    p.Vcolumn p.Vf p.Ustar q.Vcolumn q.Vf q.Ustar hX hF hC z ζ
  have hShape:=actualFirstNativePhysicalResidualReadShape432 L hL hn cutF cutC η K a rX rF rC
    p.Vcolumn p.Vf p.Ustar q.Vcolumn q.Vf q.Ustar hX hF hC z ζ
  have hCoeff:=hR.coefficient i j r (fun e he=>List.mem_toFinset.mpr he)
  refine ⟨v,actualOldNativeLocalPrimitiveLogPrice432 p S δ hδ0 hδ hc,?_⟩
  change F.coeff i j r=(actualOldNativeLocalPrimitiveResidual432 L hL hn cutF cutC η K a q z ζ).coeff i j
    ((actualOldNativeLocalPrimitiveResidualShape432 L hL hn cutF cutC η K a p q z ζ).shape i j r)
  have hs:=congrArg (fun h=>h.shape i j r) hShape
  change hR.shape i j r=(actualOldNativeLocalPrimitiveResidualShape432 L hL hn cutF cutC η K a p q z ζ).shape i j r at hs
  rw [←hs]
  exact hCoeff
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeLocalResidualLabelExtension432

