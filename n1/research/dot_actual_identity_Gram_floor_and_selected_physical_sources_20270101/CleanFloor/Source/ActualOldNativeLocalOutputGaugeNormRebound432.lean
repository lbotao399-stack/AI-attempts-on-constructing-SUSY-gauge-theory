import ActualOldNativeAllColorPatchRebound432
import ActualOldNativeLocalAdjointNorm432

/-! Original local row OUTPUT gauge action: direct fine curvature
at original stored positive face base; right-trivial rooted noise
at actual D.rootL. All physical color slots at that same row type
are rotated together. The actual all-color generated row patch
sum is invariant. No componentwise color equality. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualReplicaParent851
open scoped BigOperators
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]{J L:ℕ}
variable {H:Type}[DecidableEq H]
local notation "RT"=>ActualOldIdentityInputRow432 N M H

def actualOldLocalOutputGaugeAction432
    (D:Link M.val→ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (g:Site N.val→SU2)(z:RT→ℝ)(a:RT):ℝ:=
  match a.2 with
  | .inl (f,k,c)=>∑d:Fin 3,adjColor (g f.1) c d*z (a.1,.inl (f,k,d))
  | .inr (b,c)=>∑d:Fin 3,adjColor (g (D b).rootL) c d*z (a.1,.inr (b,d))

theorem actualOldLocalOutputGaugeFineNorm432
    (D:Link M.val→ActualFirstProtectedBondRecord432 N (I:=I) L J)(g:Site N.val→SU2)(z:RT→ℝ)
    (h0:H)(f:RegisteredFace N.val)(k:Fin 2):
    ∑c:Fin 3,(actualOldLocalOutputGaugeAction432 D g z (h0,.inl (f,k,c)))^2=
      ∑c:Fin 3,(z (h0,.inl (f,k,c)))^2:=
  actualOldAdjColorNorm432 (g f.1) (fun d=>z (h0,.inl (f,k,d)))

theorem actualOldLocalOutputGaugeNoiseNorm432
    (D:Link M.val→ActualFirstProtectedBondRecord432 N (I:=I) L J)(g:Site N.val→SU2)(z:RT→ℝ)
    (h0:H)(b:Link M.val):
    ∑c:Fin 3,(actualOldLocalOutputGaugeAction432 D g z (h0,.inr (b,c)))^2=
      ∑c:Fin 3,(z (h0,.inr (b,c)))^2:=
  actualOldAdjColorNorm432 (g (D b).rootL) (fun d=>z (h0,.inr (b,d)))

theorem actualOldLocalOutputGaugeFinePatchNorm432
    (D:Link M.val→ActualFirstProtectedBondRecord432 N (I:=I) L J)(g:Site N.val→SU2)(z:RT→ℝ)
    (h0:H)(P:Finset (RegisteredFace N.val)):
    ∑c:Fin 3,∑a∈actualOldIdentityFinePatchRows432 (M:=M) h0 c P,(actualOldLocalOutputGaugeAction432 D g z a)^2=
      ∑c:Fin 3,∑a∈actualOldIdentityFinePatchRows432 (M:=M) h0 c P,(z a)^2:=by
  simp_rw [actualOldIdentityFinePatchSum432]
  rw [Finset.sum_comm]
  conv_rhs=>rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro f hf
  exact actualOldLocalOutputGaugeFineNorm432 D g z h0 f 0

theorem actualOldLocalOutputGaugeCrossingPatchNorm432
    (D:Link M.val→ActualFirstProtectedBondRecord432 N (I:=I) L J)(g:Site N.val→SU2)(z:RT→ℝ)
    (h0:H)(P:Finset (RegisteredFace N.val))(b:Link M.val):
    ∑c:Fin 3,∑a∈actualOldIdentityCrossingPatchRows432 h0 c P b,(actualOldLocalOutputGaugeAction432 D g z a)^2=
      ∑c:Fin 3,∑a∈actualOldIdentityCrossingPatchRows432 h0 c P b,(z a)^2:=by
  simp_rw [actualOldIdentityCrossingPatchSum432]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]
    conv_rhs=>rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro f hf
    exact actualOldLocalOutputGaugeFineNorm432 D g z h0 f 0
  · exact actualOldLocalOutputGaugeNoiseNorm432 D g z h0 b

theorem actualOldLocalOutputGaugeAllColorPatchNorm432
    (hL:0<L)(hNM:N.val=L*M.val)
    (D:Link M.val→ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (h0:H)(e:Link N.val)(g:Site N.val→SU2)(z:RT→ℝ):
    ∑a∈actualOldNativeAllColorRowPatch432 hL hNM D h0 e,(actualOldLocalOutputGaugeAction432 D g z a)^2=
      ∑a∈actualOldNativeAllColorRowPatch432 hL hNM D h0 e,(z a)^2:=by
  classical
  rw [actualOldNativeAllColorRowPatchSum432,actualOldNativeAllColorRowPatchSum432]
  unfold actualOldNativeSelectedPhysicalRowPatch432
  by_cases hc:crosses L e.1 e.2
  · simp only [if_pos hc]
    exact actualOldLocalOutputGaugeCrossingPatchNorm432 D g z h0 _ _
  · simp only [if_neg hc]
    exact actualOldLocalOutputGaugeFinePatchNorm432 D g z h0 _
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldLocalOutputGaugeAllColorPatchNorm432
