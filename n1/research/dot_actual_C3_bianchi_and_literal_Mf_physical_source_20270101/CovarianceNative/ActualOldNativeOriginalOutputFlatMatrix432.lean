import ActualOldNativeConstructedFlatMatrix432
import ActualOldNativeLocalOutputGaugeNorm432
import XuGap.ActualU1AdjointAlgebraU01

/-! Explicit original-output flat matrix: transformed reference
row bank followed by inverse native SU2 row-output adjoint at
actual fine face base / actual old D.rootL. Thus original A and
flatOrig may be compared in the same physical coordinates.
Forward output rotation of its action recovers exactly the
constructed transformed flat action. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Matrix XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualGeneratedSeedGeometry851
open scoped BigOperators Matrix
noncomputable section

theorem actualOldAdjColorInverseCompose432(g:SU2)(c k:Fin 3):
    ∑d:Fin 3,adjColor g c d*adjColor g⁻¹ d k=(if c=k then 1 else 0):=by
  have h:=adjoint_mul g g⁻¹
  rw [mul_inv_cancel,adjoint_one] at h
  have hh:=congrArg (fun M:Mat3=>Complex.re (M c k)) h.symm
  by_cases hck:c=k <;> simpa [adMatrix,Matrix.mul_apply,Matrix.one_apply,Complex.ofReal_mul,Complex.re_sum,hck] using hh

theorem actualOldAdjColorInverseVector432(g:SU2)(z:Fin 3→ℝ)(c:Fin 3):
    ∑d:Fin 3,adjColor g c d*(∑k:Fin 3,adjColor g⁻¹ d k*z k)=z c:=by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _=∑k:Fin 3,(∑d:Fin 3,adjColor g c d*adjColor g⁻¹ d k)*z k:=by
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro d hd
      ring
    _=_:=by simp [actualOldAdjColorInverseCompose432,mul_ite]

variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]{J L:ℕ}
variable {H:Type}[DecidableEq H]
local notation "RT"=>ActualOldIdentityInputRow432 N M H

theorem actualOldLocalOutputGaugeInverse432
    (D:Link M.val→ActualFirstProtectedBondRecord432 N (I:=I) L J)(g:Site N.val→SU2)(z:RT→ℝ):
    actualOldLocalOutputGaugeAction432 D g (actualOldLocalOutputGaugeAction432 D (fun x=>(g x)⁻¹) z)=z:=by
  funext a
  rcases a with ⟨h,a⟩
  rcases a with ⟨f,k,c⟩|⟨b,c⟩
  · exact actualOldAdjColorInverseVector432 (g f.1) (fun d=>z (h,.inl (f,k,d))) c
  · exact actualOldAdjColorInverseVector432 (g (D b).rootL) (fun d=>z (h,.inr (b,d))) c

local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {Seed:Type}[Fintype Seed]
variable (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool)
local notation "Col"=>ActualOldOrdinaryNativeCol432 N
local instance : DecidableEq Col:=Classical.decEq _

def actualOldNativeConstructedOriginalFlatMatrix432
    (D:Link M.val→ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (h0:H)(g:Col→Site N.val→SU2)(cd κ:ℝ):Col→Matrix RT Col ℝ:=
  fun i a q=>actualOldLocalOutputGaugeAction432 D (fun x=>(g i x)⁻¹)
    (fun b=>actualOldNativeConstructedFlatMatrix432 N M L sites r tree D h0 g cd κ i b q) a

theorem actualOldLocalOutputGaugeMatrixAction432 {G:Type}[Fintype G]
    (D:Link M.val→ActualFirstProtectedBondRecord432 N (I:=I) L J)(g:Site N.val→SU2)
    (A:Matrix RT G ℝ)(v:G→ℝ):
    ((fun a q=>actualOldLocalOutputGaugeAction432 D g (fun b=>A b q) a:Matrix RT G ℝ)*ᵥ v)=
      actualOldLocalOutputGaugeAction432 D g (A*ᵥ v):=by
  funext a
  rcases a with ⟨h,a⟩
  rcases a with ⟨f,k,c⟩|⟨b,c⟩
  · simp only [Matrix.mulVec,dotProduct,actualOldLocalOutputGaugeAction432,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d hd
    apply Finset.sum_congr rfl
    intro q hq
    ring
  · simp only [Matrix.mulVec,dotProduct,actualOldLocalOutputGaugeAction432,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d hd
    apply Finset.sum_congr rfl
    intro q hq
    ring

theorem actualOldNativeOriginalFlatMatrixActionGauge432
    (D:Link M.val→ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (h0:H)(g:Col→Site N.val→SU2)(cd κ:ℝ)(i:Col)(v:Col→ℝ):
    actualOldLocalOutputGaugeAction432 D (g i)
      (actualOldNativeConstructedOriginalFlatMatrix432 (N:=N) (M:=M) (L:=L) sites r tree D h0 g cd κ i *ᵥ v)=
    actualOldNativeConstructedFlatMatrix432 N M L sites r tree D h0 g cd κ i *ᵥ v:=by
  unfold actualOldNativeConstructedOriginalFlatMatrix432
  rw [actualOldLocalOutputGaugeMatrixAction432,actualOldLocalOutputGaugeInverse432]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeOriginalFlatMatrixActionGauge432
