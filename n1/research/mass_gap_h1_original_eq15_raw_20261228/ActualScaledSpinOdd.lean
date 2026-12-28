import XuGap.MeasureOrbit
import XuGap.TwistedJacobi
noncomputable section
open scoped InnerProductSpace
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {D : Submodule ℂ H} (G : Superalgebra D) {P : ℝ→H→L[ℂ] H}
  (p : EnergyCut (G.P 0) P) {E r : ℝ} (he : 0<E) (hr : 0<r) (z : ℂ)

omit [CompleteSpace H] in
theorem actualSpinCut_commute_core (v : D) :
    P E (G.spin z v)=(G.spin z (p.core he.le v):H) := by
  let q := p.core he.le
  have hq (w:H) : P E (G.spin z (q w))=(G.spin z (q w):H) :=
    G.spin_preserve z p he (p.core_fixed he.le w)
  apply ext_inner_left ℂ
  intro u
  rw [← p.hermitian E he.le,← hq v,← p.hermitian E he.le]
  change ⟪q u,G.spin z v⟫_ℂ=⟪q u,G.spin z (q v)⟫_ℂ
  rw [← G.spin_hermitian z,← G.spin_hermitian z]
  change ⟪(G.spin z (q u):H),(v:H)⟫_ℂ=⟪(G.spin z (q u):H),P E v⟫_ℂ
  rw [← p.hermitian E he.le,hq]

omit [CompleteSpace H] in
include hr in
theorem actualScaledSpin_project_odd (B : Module.End ℂ D) (Y C : H→L[ℂ] H)
    (hY : ∀ v:H, Y v=P E (B (p.core he.le v)))
    (hC : ∀ v:H, C v=(↑(Real.sqrt r):ℂ) • (oddDiff (G.spin z) B (p.core he.le v):H)) :
    P E*C=G.scaledRealCut z p he hr*Y-Y*G.scaledRealCut z p he hr := by
  apply ContinuousLinearMap.ext
  intro v
  have hcore (w:D) : p.core he.le (P E w)=p.core he.le w :=
    Subtype.ext (p.idem _ he.le w)
  have hq : p.core he.le (G.spin z (p.core he.le v))=G.spin z (p.core he.le v) :=
    Subtype.ext (G.spin_preserve z p he (p.core_fixed he.le v))
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.sub_apply,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.mul_apply,hC,hY,hY]
  change P E ((↑(Real.sqrt r):ℂ) • (oddDiff (G.spin z) B (p.core he.le v):H))=
    (↑(Real.sqrt r):ℂ) • (G.spin z (p.core he.le (P E (B (p.core he.le v)))):H)-
      P E (B (p.core he.le ((↑(Real.sqrt r):ℂ) • (G.spin z (p.core he.le v):H))))
  rw [map_smul,oddDiff_apply,Submodule.coe_sub,map_sub,smul_sub,actualSpinCut_commute_core G p he z,
    hcore,map_smul,hq,map_smul,Submodule.coe_smul,map_smul]

#print axioms XuGap.actualSpinCut_commute_core
#print axioms XuGap.actualScaledSpin_project_odd
end XuGap