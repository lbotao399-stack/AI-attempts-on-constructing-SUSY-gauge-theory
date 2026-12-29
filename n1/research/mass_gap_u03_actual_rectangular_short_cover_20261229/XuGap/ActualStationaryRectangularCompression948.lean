import XuGap.ActualStationaryRectQuaternion948
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Abel

/-! Original occupied curvature (4) and rectangular (3),(5)–(7):
the same full-space two Gram inverse yields the compressed
rectangular inverse, not an independently fitted row. Both
Gram inverse identities concern the literal actual A=R P. -/
noncomputable section
namespace XuGap.ActualStationaryRectangularCompression948
open scoped Matrix BigOperators
open Matrix
variable {I J:Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def leftGram (A:Matrix J I ℂ):Matrix J J ℂ:=A*Aᴴ
def rightGram (A:Matrix J I ℂ) (P:Matrix I I ℂ):Matrix I I ℂ:=Aᴴ*A+1-P

def compressedInverse (A:Matrix J I ℂ) (Q:Matrix J J ℂ):Matrix I J ℂ:=Aᴴ*Q

omit [DecidableEq I] in
theorem compressed_right (A:Matrix J I ℂ) (Q:Matrix J J ℂ)
    (hQ:leftGram A*Q=1):
    A*compressedInverse A Q=1:=by
  unfold compressedInverse leftGram at *
  rw [←Matrix.mul_assoc,hQ]

omit [DecidableEq I] [DecidableEq J] in
theorem compressed_range (A:Matrix J I ℂ) (P:Matrix I I ℂ) (Q:Matrix J J ℂ)
    (hP:P.IsHermitian) (hA:A*P=A):
    P*compressedInverse A Q=compressedInverse A Q:=by
  have hp:P*Aᴴ=Aᴴ:=by
    have ha:=congrArg Matrix.conjTranspose hA
    rwa [Matrix.conjTranspose_mul,show Pᴴ=P from hP] at ha
  unfold compressedInverse
  rw [←Matrix.mul_assoc,hp]

theorem compressed_left (A:Matrix J I ℂ) (P:Matrix I I ℂ)
    (Q:Matrix J J ℂ) (Q':Matrix I I ℂ)
    (hP:P.IsHermitian) (hPP:P*P=P) (hA:A*P=A)
    (hQ:leftGram A*Q=1) (hQ':Q'*rightGram A P=1):
    compressedInverse A Q*A=P:=by
  let T:=compressedInverse A Q
  have hR:A*T=1:=compressed_right A Q hQ
  have hL:P*T=T:=compressed_range A P Q hP hA
  have hPT:P*(T*A)=T*A:=by rw [←Matrix.mul_assoc,hL]
  have hAP:Aᴴ*A*P=Aᴴ*A:=by rw [Matrix.mul_assoc,hA]
  have hAT:Aᴴ*A*(T*A)=Aᴴ*A:=by
    rw [Matrix.mul_assoc Aᴴ A (T*A),←Matrix.mul_assoc A T A,hR,Matrix.one_mul]
  have hz₁:rightGram A P*P=Aᴴ*A:=by
    unfold rightGram
    rw [Matrix.sub_mul,Matrix.add_mul,hAP,Matrix.one_mul,hPP]
    abel
  have hz₂:rightGram A P*(T*A)=Aᴴ*A:=by
    unfold rightGram
    rw [Matrix.sub_mul,Matrix.add_mul,hAT,Matrix.one_mul,hPT]
    abel
  have hf:rightGram A P*(T*A)=rightGram A P*P:=hz₂.trans hz₁.symm
  change T*A=P
  calc
    _=(Q'*rightGram A P)*(T*A):=by rw [hQ',Matrix.one_mul]
    _=Q'*(rightGram A P*(T*A)):=Matrix.mul_assoc _ _ _
    _=Q'*(rightGram A P*P):=congrArg (fun X=>Q'*X) hf
    _=P:=by rw [←Matrix.mul_assoc,hQ',Matrix.one_mul]

theorem actual_compression_rows (R:Matrix J I ℂ) (P:Matrix I I ℂ)
    (Q:Matrix J J ℂ) (Q':Matrix I I ℂ)
    (hP:P.IsHermitian) (hPP:P*P=P)
    (hQ:leftGram (R*P)*Q=1) (hQ':Q'*rightGram (R*P) P=1):
    let L:=compressedInverse (R*P) Q
    P*L=L ∧ (R*P)*L=1 ∧ L*(R*P)=P:=by
  have hA:(R*P)*P=R*P:=by rw [Matrix.mul_assoc,hPP]
  exact ⟨compressed_range (R*P) P Q hP hA,
    compressed_right (R*P) Q hQ,compressed_left (R*P) P Q Q' hP hPP hA hQ hQ'⟩

end XuGap.ActualStationaryRectangularCompression948
end
#print axioms XuGap.ActualStationaryRectangularCompression948.compressed_right
#print axioms XuGap.ActualStationaryRectangularCompression948.compressed_range
#print axioms XuGap.ActualStationaryRectangularCompression948.compressed_left
#print axioms XuGap.ActualStationaryRectangularCompression948.actual_compression_rows
