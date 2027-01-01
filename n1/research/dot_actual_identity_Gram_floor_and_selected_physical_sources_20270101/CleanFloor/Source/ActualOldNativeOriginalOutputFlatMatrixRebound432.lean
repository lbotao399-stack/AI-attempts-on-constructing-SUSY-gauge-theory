import ActualOldAdjColorInverseVectorCore432
import ActualOldNativeConstructedFlatMatrixRebound432
import ActualOldNativeLocalOutputGaugeNormRebound432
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
