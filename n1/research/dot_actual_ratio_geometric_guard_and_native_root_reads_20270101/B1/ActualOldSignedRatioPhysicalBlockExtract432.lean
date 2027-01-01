import ActualOldSignedNativeFullRatioPhysicalMove432
import ActualOldRatioOriginalOrderedChainCoefficient432

/-! Extract the actual fixed physical ordered ratio chain
blocks from the full signed physical matrix covariance.
The signed chart P is a pullback: new physical link e
reads original p(e), with its true signed copied Ubar
block. No independent per-node color rotation. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01
open Matrix
open scoped Matrix BigOperators
noncomputable section
variable {N:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local notation "Col"=>Link N.val×Fin 3
variable (cut:Paper.Lattice N)(h:ActualFirstSignedChannel432)(Ubar:Config N.val)
local notation "P"=>actualOldPhysicalSignedCoordinateO432 cut h Ubar
local notation "p"=>actualOldSignedNativeStoredEquiv432 cut h
local notation "R" e=>actualOldSignedStoredColorBlock432 cut h Ubar e
local notation "Bl" A e f=>actualOldRatioPhysicalColorBlock432 A e f

theorem actualOldSignedRatioPhysicalMatrixBlock432(A:Matrix Col Col ℝ)(e f:Link N.val):
    Bl (P*A*P.transpose) e f=R e*Bl A (p e) (p f)*(R f).transpose:=by
  classical
  ext c d
  simp only [actualOldRatioPhysicalColorBlock432,Matrix.mul_apply,Matrix.transpose_apply]
  rw [Fintype.sum_prod_type,Finset.sum_eq_single (p f)]
  · simp only [actualOldPhysicalSignedCoordinateO432,if_true]
    apply Finset.sum_congr rfl
    intro k _
    rw [Fintype.sum_prod_type,Finset.sum_eq_single (p e)]
    · simp [actualOldPhysicalSignedCoordinateO432]
    · intro q _ hq;simp [actualOldPhysicalSignedCoordinateO432,hq.symm]
    · simp
  · intro q _ hq;simp [actualOldPhysicalSignedCoordinateO432,hq.symm]
  · simp

theorem actualOldSignedRatioPhysicalMatrixMove432(A A':Matrix Col Col ℝ)
    (hA:A'=P*A*P.transpose)(e f:Link N.val):
    Bl A' e f=R e*Bl A (p e) (p f)*(R f).transpose:=by
  rw [hA,actualOldSignedRatioPhysicalMatrixBlock432]

theorem actualOldSignedRatioPhysicalVectorMove432(z:Col→ℝ)(e:Link N.val):
    (fun c:Fin 3=>(P*ᵥz) (e,c))=R e*ᵥ(fun c:Fin 3=>z(p e,c)):=by
  funext c
  exact actualOldPhysicalSignedCoordinateRead432 cut h Ubar (e,c) z

/-- Full native Gram/defect extraction: either -E or the
terminal actual G has the same physical color endpoint
transformation. These are full matrix blocks, not fixed
scalar-color path factors. -/
theorem actualOldSignedRatioPhysicalNegativeBlockMove432(A A':Matrix Col Col ℝ)
    (hA:A'=P*A*P.transpose)(e f:Link N.val):
    Bl (-A') e f=R e*Bl (-A) (p e) (p f)*(R f).transpose:=by
  have h:=actualOldSignedRatioPhysicalMatrixMove432 cut h Ubar A A' hA e f
  simpa [actualOldRatioPhysicalColorBlock432,Matrix.neg_apply,Matrix.neg_mul,Matrix.mul_neg] using congrArg Neg.neg h

end
end Step17Source.Occupied.Marked
