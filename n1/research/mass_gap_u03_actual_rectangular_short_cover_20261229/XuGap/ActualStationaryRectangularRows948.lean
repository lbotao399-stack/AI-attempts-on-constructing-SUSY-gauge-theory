import XuGap.ActualStationaryRectangularCompression948
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! Actual rectangular row R=(A_F B,A_G) on P⊕(1−H).
K and T are the two literal rows of the same compressed inverse.
Their identities are derived from the same Gram pair. -/
noncomputable section
namespace XuGap.ActualStationaryRectangularRows948
open scoped Matrix BigOperators
open Matrix
open XuGap.ActualStationaryRectangularCompression948
variable {F G J:Type*} [Fintype F] [DecidableEq F] [Fintype G] [DecidableEq G]
  [Fintype J] [DecidableEq J]

def occupiedPair (P:Matrix F F ℂ) (H:Matrix G G ℂ):Matrix (F⊕G) (F⊕G) ℂ:=
  fromBlocks P 0 0 (1-H)

def transitionRow (AF:Matrix J F ℂ) (B:Matrix F F ℂ) (AG:Matrix J G ℂ):Matrix J (F⊕G) ℂ:=
  fromCols (AF*B) AG

def compressedRows (AF:Matrix J F ℂ) (B:Matrix F F ℂ) (AG:Matrix J G ℂ)
    (P:Matrix F F ℂ) (H:Matrix G G ℂ) (Q:Matrix J J ℂ):Matrix (F⊕G) J ℂ:=
  compressedInverse (transitionRow AF B AG * occupiedPair P H) Q

omit [Fintype F] [DecidableEq F] [Fintype G] in
theorem pair_hermitian (P:Matrix F F ℂ) (H:Matrix G G ℂ)
    (hP:P.IsHermitian) (hH:H.IsHermitian):
    (occupiedPair P H).IsHermitian:=by
  change (occupiedPair P H)ᴴ=occupiedPair P H
  unfold occupiedPair
  rw [Matrix.fromBlocks_conjTranspose,Matrix.conjTranspose_zero,Matrix.conjTranspose_zero,show Pᴴ=P from hP,Matrix.conjTranspose_sub,Matrix.conjTranspose_one,show Hᴴ=H from hH]

omit [DecidableEq F] in
theorem pair_idem (P:Matrix F F ℂ) (H:Matrix G G ℂ)
    (hP:P*P=P) (hH:H*H=H):
    occupiedPair P H*occupiedPair P H=occupiedPair P H:=by
  have hh:(1-H)*(1-H)=1-H:=by rw [sub_mul,one_mul,mul_sub,mul_one,hH];abel
  simp [occupiedPair,Matrix.fromBlocks_multiply,hP,hh]

omit [DecidableEq F] [Fintype J] [DecidableEq J] in
theorem row_project (AF:Matrix J F ℂ) (B:Matrix F F ℂ) (AG:Matrix J G ℂ)
    (P:Matrix F F ℂ) (H:Matrix G G ℂ):
    transitionRow AF B AG*occupiedPair P H=fromCols ((AF*B)*P) (AG*(1-H)):=by
  simp [transitionRow,occupiedPair,Matrix.fromCols_mul_fromBlocks]

theorem actual_KT_identities (AF:Matrix J F ℂ) (B:Matrix F F ℂ) (AG:Matrix J G ℂ)
    (P:Matrix F F ℂ) (H:Matrix G G ℂ) (Q:Matrix J J ℂ) (Q':Matrix (F⊕G) (F⊕G) ℂ)
    (hP:P.IsHermitian) (hH:H.IsHermitian) (hPP:P*P=P) (hHH:H*H=H)
    (hQ:leftGram (transitionRow AF B AG*occupiedPair P H)*Q=1)
    (hQ':Q'*rightGram (transitionRow AF B AG*occupiedPair P H) (occupiedPair P H)=1):
    let L:=compressedRows AF B AG P H Q
    let K:=L.toRows₁
    let T:=L.toRows₂
    P*K=K ∧ (1-H)*T=T ∧ K*(AF*B*P)=P ∧ K*(AG*(1-H))=0 ∧
    T*(AF*B*P)=0 ∧ T*(AG*(1-H))=1-H ∧
    AF*B*K+AG*T=1:=by
  let L:=compressedRows AF B AG P H Q
  let K:=L.toRows₁
  let T:=L.toRows₂
  have hL:Matrix.fromRows K T=L:=Matrix.fromRows_toRows L
  obtain ⟨hRange,hRight,hLeft⟩:=actual_compression_rows (transitionRow AF B AG)
    (occupiedPair P H) Q Q' (pair_hermitian P H hP hH) (pair_idem P H hPP hHH) hQ hQ'
  change occupiedPair P H*L=L at hRange
  change (transitionRow AF B AG*occupiedPair P H)*L=1 at hRight
  change L*(transitionRow AF B AG*occupiedPair P H)=occupiedPair P H at hLeft
  have hrange:fromRows (P*K) ((1-H)*T)=fromRows K T:=by
    unfold occupiedPair at hRange
    rw [←hL,Matrix.fromBlocks_mul_fromRows] at hRange
    simpa only [Matrix.zero_mul,Matrix.mul_zero,add_zero,zero_add] using hRange
  have hp: P*K=K:=congrArg Matrix.toRows₁ hrange
  have ht:(1-H)*T=T:=congrArg Matrix.toRows₂ hrange
  have hblk:fromBlocks (K*(AF*B*P)) (K*(AG*(1-H))) (T*(AF*B*P)) (T*(AG*(1-H)))=
      fromBlocks P 0 0 (1-H):=by
    rw [row_project,←hL,Matrix.fromRows_mul_fromCols] at hLeft
    exact hLeft
  have hk1:K*(AF*B*P)=P:=congrArg Matrix.toBlocks₁₁ hblk
  have hk2:K*(AG*(1-H))=0:=congrArg Matrix.toBlocks₁₂ hblk
  have ht1:T*(AF*B*P)=0:=congrArg Matrix.toBlocks₂₁ hblk
  have ht2:T*(AG*(1-H))=1-H:=congrArg Matrix.toBlocks₂₂ hblk
  have hright':transitionRow AF B AG*L=1:=by
    rwa [Matrix.mul_assoc,hRange] at hRight
  rw [transitionRow,←hL,Matrix.fromCols_mul_fromRows] at hright'
  exact ⟨hp,ht,hk1,hk2,ht1,ht2,hright'⟩

end XuGap.ActualStationaryRectangularRows948
end
#print axioms XuGap.ActualStationaryRectangularRows948.actual_KT_identities
