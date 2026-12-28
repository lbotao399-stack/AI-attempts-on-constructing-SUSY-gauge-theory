import XuGap.ActualReadAt
import XuGap.PhysicalBand
noncomputable section
open scoped InnerProductSpace
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : JointSpectrum H) (G : Superalgebra T.resolution.smooth)
variable (p : EnergyCut (G.P 0) T.cut) {E r : ℝ} (he : 0<E)
variable (B : Module.End ℂ T.resolution.smooth) (Y : H→L[ℂ] H)
variable (hY : ∀ v:H, Y v=T.cut E (B (p.core he.le v)))

include hY in
omit [CompleteSpace H] in
theorem actualMoving_core (x : Momentum) (v : H) :
    T.moving Y E r x v=T.cut E (T.shiftCore (r • x) B (p.core he.le v)) := by
  have h1 : compressed (T.cut E) Y=Y := by
    ext w
    rw [compressed,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,hY,hY]
    have hc : p.core he.le (T.cut E w)=p.core he.le w := Subtype.ext (p.idem _ he.le w)
    rw [hc,← ContinuousLinearMap.mul_apply,T.nested le_rfl]
  rw [JointSpectrum.moving,h1,T.transport_apply,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,hY]
  have hc : p.core he.le (T.move (-(r • x)) v)=T.translate (-(r • x)) (p.core he.le v) := by
    apply Subtype.ext
    change T.cut E (T.move (-(r • x)) v)=T.move (-(r • x)) (T.cut E v)
    exact DFunLike.congr_fun (T.U_cut (splitPosition (-(r • x))) E).eq.symm v
  rw [hc]
  change T.move (r • x) (T.cut E (B (T.translate (-(r • x)) (p.core he.le v))))=
    T.cut E (T.move (r • x) (B (T.translate (-(r • x)) (p.core he.le v))))
  exact DFunLike.congr_fun (T.U_cut (splitPosition (r • x)) E).eq _

#print axioms XuGap.actualMoving_core
end XuGap