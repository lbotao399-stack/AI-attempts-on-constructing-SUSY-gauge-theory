import XuGap.ActualStationaryJetReality948

/-! Mixed curvature coefficient rows are real by polarization of
the actual real-direction Hessian, not by separately averaging
individual terms. -/
noncomputable section
namespace XuGap.ActualStationaryHessianReality948
open scoped Matrix
open Matrix
open XuGap.ActualNativeQuaternionicMatrix
open XuGap.ActualStationaryJetReality948
variable {I:Type*} [Fintype I] [DecidableEq I]
local notation "M" => Matrix I I ℂ
variable {V:Type*} [AddCommGroup V] [Module ℝ V]

omit [DecidableEq I] in
theorem mixed_real (J:M) (B:V→ₗ[ℝ] V→ₗ[ℝ] M)
    (sym:∀ x y,B x y=B y x) (h:∀ x,jReal J (B x x)) (x y:V):
    jReal J (B x y) := by
  have eq : B (x+y) (x+y)-B x x-B y y = B x y+B x y := by
    simp only [map_add,LinearMap.add_apply]
    rw [sym y x]
    abel
  have q:=jReal_sub J _ _ (jReal_sub J _ _ (h (x+y)) (h x)) (h y)
  rw [eq] at q
  have qr:=jReal_real_smul J _ (1/2) q
  have er : (((1/2:ℝ):ℂ) • (B x y+B x y))=B x y := by
    ext i j
    simp only [smul_apply,add_apply,smul_eq_mul]
    push_cast
    ring
  rwa [er] at qr

end XuGap.ActualStationaryHessianReality948
end

#print axioms XuGap.ActualStationaryHessianReality948.mixed_real
