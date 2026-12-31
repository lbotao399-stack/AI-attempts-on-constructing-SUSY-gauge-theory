import ActualOldNativeSignedHaarIntegral432
import XuGap.ActualU1AdjointAlgebraU01

/-! Exact original §10.4 reversal coordinate action at copied Ubar.
The actual signed field is a PULLBACK: output stored e reads original
positive stored p(e) (or its inverse). Thus the negative block is
−Ad(Ubar(p(e))^-1), not −Ad(U_raw^-1) or independent color rotation.
Orthogonality is from the actual native real iPauli adjoint.
Source only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open scoped BigOperators Matrix
noncomputable section

def actualOldRealAdjoint432(u:SU2):Matrix (Fin 3) (Fin 3) ℝ:=
  fun a b=>adjColor u a b

theorem actualOldRealAdjointOrthogonalL432(u:SU2):
    (actualOldRealAdjoint432 u).transpose*actualOldRealAdjoint432 u=1:=by
  ext a b
  have h:=congrFun (congrFun (adjoint_unitaryL u) a) b
  simp [actualOldRealAdjoint432,Matrix.mul_apply,Matrix.star_apply,adMatrix] at h ⊢
  exact_mod_cast h

theorem actualOldRealAdjointOrthogonalR432(u:SU2):
    actualOldRealAdjoint432 u*(actualOldRealAdjoint432 u).transpose=1:=by
  ext a b
  have h:=congrFun (congrFun (adjoint_unitaryR u) a) b
  simp [actualOldRealAdjoint432,Matrix.mul_apply,Matrix.star_apply,adMatrix] at h ⊢
  exact_mod_cast h

variable {N:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable (cut:Paper.Lattice N)(h:ActualFirstSignedChannel432)(Ubar:Config N.val)
local notation "p"=>actualOldSignedNativeStoredEquiv432 cut h
local notation "Col"=>Link N.val×Fin 3

def actualOldSignedStoredColorBlock432(e:Link N.val):Matrix (Fin 3) (Fin 3) ℝ:=
  if h.2 e.2 then 1 else -(actualOldRealAdjoint432 ((Ubar (p e))⁻¹))

theorem actualOldSignedStoredColorBlockL432(e:Link N.val):
    (actualOldSignedStoredColorBlock432 cut h Ubar e).transpose*
      actualOldSignedStoredColorBlock432 cut h Ubar e=1:=by
  by_cases he:h.2 e.2
  · simp [actualOldSignedStoredColorBlock432,he]
  · simp [actualOldSignedStoredColorBlock432,he,actualOldRealAdjointOrthogonalL432]

theorem actualOldSignedStoredColorBlockR432(e:Link N.val):
    actualOldSignedStoredColorBlock432 cut h Ubar e*
      (actualOldSignedStoredColorBlock432 cut h Ubar e).transpose=1:=by
  by_cases he:h.2 e.2
  · simp [actualOldSignedStoredColorBlock432,he]
  · simp [actualOldSignedStoredColorBlock432,he,actualOldRealAdjointOrthogonalR432]

def actualOldPhysicalSignedCoordinateO432:Matrix Col Col ℝ:=
  fun a b=>if p a.1=b.1 then actualOldSignedStoredColorBlock432 cut h Ubar a.1 a.2 b.2 else 0

theorem actualOldPhysicalSignedCoordinateRead432(a:Col)(x:Col→ℝ):
    (actualOldPhysicalSignedCoordinateO432 cut h Ubar).mulVec x a=
      ∑d:Fin 3,actualOldSignedStoredColorBlock432 cut h Ubar a.1 a.2 d*x(p a.1,d):=by
  unfold Matrix.mulVec dotProduct actualOldPhysicalSignedCoordinateO432
  rw [Fintype.sum_prod_type,Finset.sum_eq_single (p a.1)]
  · simp
  · intro e _ he; simp [he.symm]
  · simp

theorem actualOldPhysicalSignedCoordinateLeft432:
    (actualOldPhysicalSignedCoordinateO432 cut h Ubar).transpose*
      actualOldPhysicalSignedCoordinateO432 cut h Ubar=1:=by
  classical
  ext a b
  rcases a with ⟨e,c⟩
  rcases b with ⟨e',d⟩
  simp only [Matrix.mul_apply,Matrix.transpose_apply,actualOldPhysicalSignedCoordinateO432]
  rw [Fintype.sum_prod_type,Finset.sum_eq_single (p.symm e)]
  · by_cases hh:e=e'
    · subst e'
      simp only [Equiv.apply_symm_apply,if_true]
      have hB:=congrFun (congrFun (actualOldSignedStoredColorBlockL432 cut h Ubar (p.symm e)) c) d
      simpa [Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply] using hB
    · simp [hh,Matrix.one_apply]
  · intro f _ hf
    have hh:p f≠e:=fun he=>hf (p.injective (he.trans (p.apply_symm_apply e).symm))
    simp [hh]
  · simp

theorem actualOldPhysicalSignedCoordinateRight432:
    actualOldPhysicalSignedCoordinateO432 cut h Ubar*
      (actualOldPhysicalSignedCoordinateO432 cut h Ubar).transpose=1:=by
  classical
  exact Matrix.mul_eq_one_comm.mp (actualOldPhysicalSignedCoordinateLeft432 cut h Ubar)

end
end Step17Source.Occupied.Marked