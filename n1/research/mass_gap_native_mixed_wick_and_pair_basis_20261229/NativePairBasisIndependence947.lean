import XuGap.NativePairComplexTrace947
namespace XuGap.NativePairBasisIndependence947
noncomputable section
open scoped Matrix
open XuGap.NativePairComplexTrace947
abbrev M:=Matrix (Fin 4) (Fin 4) ℂ

/-- Same actual trace under a change of orthonormal paired basis.
The sign flip from (u,Ju,v,Jv) to (u,-Ju,v,-Jv) is a special
case; it preserves this scalar, not the chosen native top phase. -/
theorem halfTrace_conj (W H:M) (hW:W*Wᴴ=1):
    halfTrace (Wᴴ*H*W)=halfTrace H:=by
  unfold halfTrace
  rw [Matrix.trace_mul_comm (Wᴴ*H) W,←Matrix.mul_assoc,hW,one_mul]

theorem halfTrace_conj_product (W H K:M) (hW:W*Wᴴ=1):
    halfTrace ((Wᴴ*H*W)*(Wᴴ*K*W))=halfTrace (H*K):=by
  have h:(Wᴴ*H*W)*(Wᴴ*K*W)=Wᴴ*(H*K)*W:=by
    calc
      _=Wᴴ*H*(W*Wᴴ)*K*W:=by simp only [Matrix.mul_assoc]
      _=_:=by rw [hW,mul_one];simp only [Matrix.mul_assoc]
  rw [h,halfTrace_conj W (H*K) hW]

theorem pair_trace_basis_independent (W H K:M) (hW:W*Wᴴ=1):
    halfTrace (Wᴴ*H*W)*halfTrace (Wᴴ*K*W)-
      halfTrace ((Wᴴ*H*W)*(Wᴴ*K*W))=
      halfTrace H*halfTrace K-halfTrace (H*K):=by
  rw [halfTrace_conj W H hW,halfTrace_conj W K hW,
    halfTrace_conj_product W H K hW]

end
end XuGap.NativePairBasisIndependence947
#print axioms XuGap.NativePairBasisIndependence947.halfTrace_conj
#print axioms XuGap.NativePairBasisIndependence947.halfTrace_conj_product
#print axioms XuGap.NativePairBasisIndependence947.pair_trace_basis_independent
