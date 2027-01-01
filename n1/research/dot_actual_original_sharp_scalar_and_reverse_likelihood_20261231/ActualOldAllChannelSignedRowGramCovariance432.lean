import ActualOldAllChannelCopiedAffineRows432
import ActualOldPhysicalSignedCoordinateOrthogonal432
import OriginalActualSelectedGramWindowBinding851

/-! The literal 384 signed-channel stack is permuted by an
actual signed-coordinate pull. The new chart h applied to
σ-pulled physical field is the original σ∘h channel. Its
oriented channel-native row labels are the SAME, not a
reselected positive lower corner. This fixes the row
permutation used in original §10.4. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 ActualSelectedGramWindowBinding851
open scoped BigOperators Matrix
noncomputable section
local notation "H"=>ActualFirstSignedChannel432

/-- h first then σ, signs multiply. True Bool true means +. -/
def actualOldSignedChannelThen432(h σ:H):H:=
  (h.1.trans σ.1,fun i=>h.2 i==σ.2 (h.1 i))

def actualOldSignedChannelInverse432(h:H):H:=
  (h.1.symm,fun i=>h.2 (h.1.symm i))

def actualOldSignedChannelIdentity432:H:=
  (Equiv.refl _,fun _=>true)

theorem actualOldSignedChannelThenInv432(h σ:H):
    actualOldSignedChannelThen432 (actualOldSignedChannelThen432 h σ)
      (actualOldSignedChannelInverse432 σ)=h:=by
  apply Prod.ext
  · ext i; simp [actualOldSignedChannelThen432,actualOldSignedChannelInverse432]
  · funext i
    rcases h.2 i <;> rcases σ.2 (h.1 i) <;>
      simp [actualOldSignedChannelThen432,actualOldSignedChannelInverse432,*]

theorem actualOldSignedChannelInvThen432(h σ:H):
    actualOldSignedChannelThen432 (actualOldSignedChannelThen432 h
      (actualOldSignedChannelInverse432 σ)) σ=h:=by
  apply Prod.ext
  · ext i; simp [actualOldSignedChannelThen432,actualOldSignedChannelInverse432]
  · funext i
    rcases h.2 i <;> rcases σ.2 (σ.1.symm (h.1 i)) <;>
      simp [actualOldSignedChannelThen432,actualOldSignedChannelInverse432,*]

def actualOldSignedChannelPullEquiv432(σ:H):Equiv.Perm H where
  toFun h:=actualOldSignedChannelThen432 h σ
  invFun h:=actualOldSignedChannelThen432 h (actualOldSignedChannelInverse432 σ)
  left_inv:=fun h=>actualOldSignedChannelThenInv432 h σ
  right_inv:=fun h=>actualOldSignedChannelInvThen432 h σ

variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
def actualOldAllChannelRowPullEquiv432(σ:H):
    Equiv.Perm (ActualOldAllChannelInputRow432 N M):=
  Equiv.prodCongr (actualOldSignedChannelPullEquiv432 σ) (Equiv.refl _)

/-- Physical weighted affine matrix at fixed original masks.
This is the actual stored row entry, already multiplied by
sqrt(1/384), not another channel weight. -/
variable {I Col RR:Type}[Fintype Col][DecidableEq Col][Fintype RR][DecidableEq RR]
def actualOldSelectedCoeffMatrix432(w:Windows I Col)(A:Rows Col RR):Matrix RR Col ℝ:=
  fun r c=>w.coeff A r c

def actualOldSelectedInactiveDiag432(w:Windows I Col):Matrix Col Col ℝ:=
  fun i j=>if i∉w.active ∧ i=j then 1 else 0

theorem actualOldFullSelectedGramMatrix432(w:Windows I Col)(A:Rows Col RR):
    fullSelectedGram w A=
      (actualOldSelectedCoeffMatrix432 w A).transpose*actualOldSelectedCoeffMatrix432 w A+
      actualOldSelectedInactiveDiag432 w:=by
  ext i j
  simp [fullSelectedGram,actualOldSelectedCoeffMatrix432,actualOldSelectedInactiveDiag432,Matrix.mul_apply]

theorem actualOldFullSelectedSourceMatrix432(w:Windows I Col)(A:Rows Col RR):
    fullSelectedSource w A=(actualOldSelectedCoeffMatrix432 w A).transpose.mulVec A.f:=by
  funext i
  simp [fullSelectedSource,actualOldSelectedCoeffMatrix432,Matrix.mulVec,dotProduct]

/-- Exact §10.4 on the actual selected weighted rows and
identity completion. The physical pull of L/f and mask are
the actual source obligations, not assumed from equality
of row types. -/
theorem actualOldFullSelectedGramOrthogonal432(w w':Windows I Col)(A A':Rows Col RR)
    (O:Matrix Col Col ℝ)(R:Matrix RR RR ℝ)
    (hR:R.transpose*R=1)
    (hL:actualOldSelectedCoeffMatrix432 w' A'=
      R*actualOldSelectedCoeffMatrix432 w A*O.transpose)
    (hD:actualOldSelectedInactiveDiag432 w'=
      O*actualOldSelectedInactiveDiag432 w*O.transpose):
    fullSelectedGram w' A'=O*fullSelectedGram w A*O.transpose:=by
  rw [actualOldFullSelectedGramMatrix432,actualOldFullSelectedGramMatrix432,hL,hD]
  simp only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_add,Matrix.add_mul]
  congr 1
  calc
    _=O*(actualOldSelectedCoeffMatrix432 w A).transpose*(R.transpose*R)*
      actualOldSelectedCoeffMatrix432 w A*O.transpose:=by simp [Matrix.mul_assoc]
    _=_:=by rw [hR,Matrix.mul_one];simp [Matrix.mul_assoc]

theorem actualOldFullSelectedSourceOrthogonal432(w w':Windows I Col)(A A':Rows Col RR)
    (O:Matrix Col Col ℝ)(R:Matrix RR RR ℝ)
    (hR:R.transpose*R=1)
    (hL:actualOldSelectedCoeffMatrix432 w' A'=
      R*actualOldSelectedCoeffMatrix432 w A*O.transpose)
    (hf:A'.f=R.mulVec A.f):
    fullSelectedSource w' A'=O.mulVec (fullSelectedSource w A):=by
  rw [actualOldFullSelectedSourceMatrix432,actualOldFullSelectedSourceMatrix432,hL,hf]
  simp only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mulVec_mulVec]
  congr 1
  calc
    _=O*(actualOldSelectedCoeffMatrix432 w A).transpose*(R.transpose*R):=by simp [Matrix.mul_assoc]
    _=_:=by rw [hR,Matrix.mul_one]

end
end Step17Source.Occupied.Marked