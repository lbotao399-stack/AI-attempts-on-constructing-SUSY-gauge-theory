import ActualOldPhysicalPaddedWindowColumnOrient432
import ActualOldPhysicalSignedCoordinateOrthogonal432

/-! Exact ORIGINAL active color-block map from the actual full
physical signed coordinate orthogonal matrix. The active roster
is ALL active link-color components; arbitrary individual Used
color cuts must first use the exact saturation source.
Physical midpoint patch and active decisions transform by the
actual stored-link pull (named structural receipts). Source only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
open scoped Matrix BigOperators
noncomputable section
variable {N:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local notation "Col"=>Link N.val×Fin 3
variable {I:Type}[Fintype I][DecidableEq I]
variable (w w':Windows I Col)
variable (cut:Paper.Lattice N)(h:ActualFirstSignedChannel432)(Ubar:Config N.val)
local notation "O"=>actualOldPhysicalSignedCoordinateO432 cut h Ubar
local notation "p"=>actualOldSignedNativeStoredEquiv432 cut h

def actualOldPhysicalActiveCoordinateP432:Matrix I I ℝ:=
  O.submatrix w'.loc w.loc

theorem actualOldPhysicalEmbeddingLeft432(v:Windows I Col):
    (actualOldPhysicalActiveEmbedding432 v).transpose*
      actualOldPhysicalActiveEmbedding432 v=1:=by
  classical
  ext i j
  simp only [Matrix.mul_apply,Matrix.transpose_apply,actualOldPhysicalActiveEmbedding432]
  rw [Finset.sum_eq_single (v.loc i)]
  · by_cases hi:i=j
    · simp [hi,Matrix.one_apply]
    · simp [Matrix.one_apply,hi,show v.loc i≠v.loc j from fun hh=>hi (v.loc.injective hh)]
  · intro x _ hx;simp [hx]
  · simp

/-- The actual physical whole active roster on both charts
contains all active colors and is closed by exact stored
link-coordinate action. Therefore restriction intertwines
the actual embeddings, rather than an arbitrary submatrix
asserted orthogonal. -/
theorem actualOldPhysicalActiveCoordinateEmbedding432
    (hFull:∀x:Col,x∈w.active↔∃i:I,w.loc i=x)
    (hFull':∀x:Col,x∈w'.active↔∃i:I,w'.loc i=x)
    (hAct:∀a b:Col,p a.1=b.1→(a∈w'.active↔b∈w.active)):
    actualOldPhysicalActiveEmbedding432 w'*
      actualOldPhysicalActiveCoordinateP432 w w' cut h Ubar=
      O*actualOldPhysicalActiveEmbedding432 w:=by
  classical
  ext a j
  simp only [Matrix.mul_apply,actualOldPhysicalActiveEmbedding432,
    actualOldPhysicalActiveCoordinateP432,Matrix.submatrix_apply]
  rw [Finset.sum_eq_single (w.loc j)]
  · simp only [if_true,mul_one]
    by_cases ha:a∈w'.active
    · obtain ⟨i,hi⟩:=(hFull' a).mp ha
      rw [Finset.sum_eq_single i]
      · simp [hi]
      · intro k _ hk
        have hh:a≠w'.loc k:=fun he=>hk (w'.loc.injective (he.symm.trans hi.symm))
        simp [hh]
      · simp
    · have ho:O a (w.loc j)=0:=by
        by_contra hn
        have hp:p a.1=(w.loc j).1:=by
          by_contra he;simp [actualOldPhysicalSignedCoordinateO432,he] at hn
        exact ha ((hAct a (w.loc j) hp).mpr (w.live j))
      apply Finset.sum_eq_zero.trans ho.symm
      intro i _
      have he:a≠w'.loc i:=fun hh=>ha ((hFull' a).mpr ⟨i,hh.symm⟩)
      simp [he]
  · intro x _ hx;simp [hx]
  · simp

/-- True patch projection commutes with the actual block action
when the new and old whole midpoint patch membership are
registered at the physical stored-link image. This premise
is exactly the geometry of original §10.4.2 (all colors). -/
variable {RR:Type}[Fintype RR]
theorem actualOldPhysicalPatchBlockIntertwine432(i j:I)
    (hPatch:∀a b:Col,p a.1=b.1→(a∈w'.patch i↔b∈w.patch j)):
    actualOldPaddedWindowPatchDiag432 w' i*O=
      O*actualOldPaddedWindowPatchDiag432 w j:=by
  classical
  ext a b
  simp only [Matrix.mul_apply,actualOldPaddedWindowPatchDiag432]
  rw [Finset.sum_eq_single a,Finset.sum_eq_single b]
  · by_cases hp:p a.1=b.1
    · have he:=hPatch a b hp
      by_cases ha:a∈w'.patch i <;> simp [ha,←he]
    · simp [actualOldPhysicalSignedCoordinateO432,hp]
  · intro x _ hx;simp [hx,Ne.symm hx]
  · simp
  · intro x _ hx;simp [hx,Ne.symm hx]
  · simp

/-- Orthogonal actual active coordinate transport, from the
exact full physical O and true complete active roster. -/
theorem actualOldPhysicalActiveCoordinateOrthogonalL432
    (hFull:∀x:Col,x∈w.active↔∃i:I,w.loc i=x)
    (hFull':∀x:Col,x∈w'.active↔∃i:I,w'.loc i=x)
    (hAct:∀a b:Col,p a.1=b.1→(a∈w'.active↔b∈w.active)):
    (actualOldPhysicalActiveCoordinateP432 w w' cut h Ubar).transpose*
      actualOldPhysicalActiveCoordinateP432 w w' cut h Ubar=1:=by
  let P:=actualOldPhysicalActiveCoordinateP432 w w' cut h Ubar
  let E:=actualOldPhysicalActiveEmbedding432 w
  let E':=actualOldPhysicalActiveEmbedding432 w'
  have hE:E'*P=O*E:=actualOldPhysicalActiveCoordinateEmbedding432 w w' cut h Ubar hFull hFull' hAct
  have ho:=congrArg (fun X:Matrix Col I ℝ=>X.transpose*X) hE
  rw [Matrix.transpose_mul,Matrix.transpose_mul] at ho
  have h1:E.transpose*O.transpose*(O*E)=1:=by
    calc
      _=E.transpose*(O.transpose*O)*E:=by simp [Matrix.mul_assoc]
      _=1:=by rw [actualOldPhysicalSignedCoordinateLeft432,Matrix.mul_one,actualOldPhysicalEmbeddingLeft432]
  have h2:P.transpose*E'.transpose*(E'*P)=P.transpose*P:=by
    calc
      _=P.transpose*(E'.transpose*E')*P:=by simp [Matrix.mul_assoc]
      _=_:=by rw [actualOldPhysicalEmbeddingLeft432,Matrix.mul_one]
  rw [h1,h2] at ho
  exact ho

end
end Step17Source.Occupied.Marked