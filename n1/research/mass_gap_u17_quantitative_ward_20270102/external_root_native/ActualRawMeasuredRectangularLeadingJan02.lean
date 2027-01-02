import ActualStationaryRectangularRows948
import ActualStationaryRectangularEnds948

/-! Exact intrinsic leading graph difference for the original compressed
matrix law. At flat B=I, use the actual common Zinv, not a second
inverse for the hole. This is the algebra after differentiation;
the genuine differentiability and matrix-to-path rebind need to be
established on the literal stationary source. Source-only. -/
namespace XuGap.ActualStationaryRectangularRows948
open Matrix
open scoped BigOperators Matrix
noncomputable section
variable {F G J:Type} [Fintype F] [DecidableEq F] [Fintype G] [DecidableEq G]
  [Fintype J] [DecidableEq J]

theorem actualRawMeasuredLeadingGraphJan02
    (AF:Matrix J F ℂ)(AG:Matrix J G ℂ)(P:Matrix F F ℂ)
    (H:Matrix G G ℂ)(Q:Matrix J J ℂ)(T:Matrix G J ℂ)
    (D:Matrix F F ℂ)(hPP:P*P=P)(hT:T*(AF*P)=0):
    let C:=(1-P)*D*P
    let dZ:=AF*C*P*AFᴴ+AF*P*Cᴴ*AFᴴ
    T*dZ*Q*AG*H=(T*AF)*D*(P*AFᴴ*Q*AG*H):=by
  dsimp only
  let C:=(1-P)*D*P
  have hTAF:(T*AF)*P=0:=by simpa [Matrix.mul_assoc] using hT
  have hCp:C*P=C:=by
    unfold C
    simp only [Matrix.mul_assoc,hPP]
  have hTC:(T*AF)*C=(T*AF)*D*P:=by
    unfold C
    rw [←Matrix.mul_assoc,←Matrix.mul_assoc,Matrix.mul_sub,Matrix.mul_one,hTAF,sub_zero]
  calc
    _ = (T*AF)*C*P*AFᴴ*Q*AG*H+(T*AF)*P*Cᴴ*AFᴴ*Q*AG*H:=by
      simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc]
    _ = (T*AF)*C*AFᴴ*Q*AG*H:=by
      rw [hTAF]
      simp only [Matrix.zero_mul,add_zero]
      rw [Matrix.mul_assoc (T*AF) C P,hCp]
    _=(T*AF)*D*P*AFᴴ*Q*AG*H:=by rw [hTC]
    _=_:=by simp only [Matrix.mul_assoc]

/-- The same original `actual_KT_identities` supplies the killing
receipt and common inverse for the flat row. This is the exact ungrouped
matrix linear response to degree k of G_in, not to an arbitrary changed
Wick or physical field. -/
theorem actualRawMeasuredLeadingFromRectangularJan02
    (AF:Matrix J F ℂ)(AG:Matrix J G ℂ)(P:Matrix F F ℂ)
    (H:Matrix G G ℂ)(Q:Matrix J J ℂ)(Q':Matrix (F⊕G) (F⊕G) ℂ)
    (D:Matrix F F ℂ)
    (hP:P.IsHermitian)(hH:H.IsHermitian)(hPP:P*P=P)(hHH:H*H=H)
    (hQ:leftGram (transitionRow AF (1:Matrix F F ℂ) AG*occupiedPair P H)*Q=1)
    (hQ':Q'*rightGram (transitionRow AF (1:Matrix F F ℂ) AG*occupiedPair P H)
      (occupiedPair P H)=1):
    let L:=compressedRows AF (1:Matrix F F ℂ) AG P H Q
    let T:=L.toRows₂
    let C:=(1-P)*D*P
    let dZ:=AF*C*P*AFᴴ+AF*P*Cᴴ*AFᴴ
    T*dZ*Q*AG*H=(T*AF)*D*(P*AFᴴ*Q*AG*H):=by
  dsimp only
  have ht:= (actual_KT_identities AF (1:Matrix F F ℂ) AG P H Q Q'
    hP hH hPP hHH hQ hQ').2.2.2.2.1
  exact actualRawMeasuredLeadingGraphJan02 AF AG P H Q
    (compressedRows AF (1:Matrix F F ℂ) AG P H Q).toRows₂ D hPP
      (by simpa only [Matrix.mul_one] using ht)

end
end XuGap.ActualStationaryRectangularRows948
