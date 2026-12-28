import XuGap.ActualPointFormFromWeightedRead
noncomputable section
open Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 {S:JointSpectrum H} (F:PointForm S.resolution.pieces)
def actualAdjointPointRead (x:Momentum):S.resolution.smooth→ₗ⋆[ℂ]S.resolution.smooth→ₗ[ℂ]ℂ where
  toFun u:={
    toFun:=fun v=>star (F.read x v u)
    map_add':=fun v w=>by simp [map_add,LinearMap.add_apply]
    map_smul':=fun c v=>by simp [map_smulₛₗ,LinearMap.smul_apply,smul_eq_mul] }
  map_add' u v:=by ext w;simp [map_add,LinearMap.add_apply]
  map_smul' c u:=by ext w;simp [map_smul,smul_eq_mul,LinearMap.smul_apply]
omit [CompleteSpace H] in
theorem actualAdjointPointRead_cont (u v:S.resolution.smooth):
    Continuous (fun x=>actualAdjointPointRead F x u v):=
  Complex.continuous_conj.comp (F.continuous v u)
omit [CompleteSpace H] in
theorem actualAdjointPointRead_bound (x:Momentum) (u v:S.resolution.smooth):
    ‖actualAdjointPointRead F x u v‖≤(4*F.C)*S.resolution.pieces.p (F.m+2) u*S.resolution.pieces.p (F.m+2) v:=by
  change ‖star (F.read x v u)‖≤_
  rw [norm_star]
  exact (F.bound x v u).trans_eq (by ring)
def actualAdjointPointForm:PointForm S.resolution.pieces:=
  actualPointForm_fromWeightedRead S (actualAdjointPointRead F) (actualAdjointPointRead_cont F)
    (by have h:=F.nonneg;positivity) (actualAdjointPointRead_bound F)
theorem actualAdjointPointForm_matrix (x:Momentum) (u v:S.resolution.smooth):
    (actualAdjointPointForm F).read x u v=star (F.read x v u):=rfl
theorem actualAdjointPointForm_comp (e:ℝ) (x:Momentum):
    physicalPoint (actualAdjointPointForm F) e x=ContinuousLinearMap.adjoint (physicalPoint F e x):=by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_right,physicalPoint_element,actualAdjointPointForm_matrix,←physicalPoint_element]
  exact inner_conj_symm _ _
theorem actualAdjointPointForm_translate
    (hTranslate:∀ x y u v,F.read (x+y) (S.translate y u) (S.translate y v)=F.read x u v)
    (x y:Momentum) (u v:S.resolution.smooth):
    (actualAdjointPointForm F).read (x+y) (S.translate y u) (S.translate y v)=
      (actualAdjointPointForm F).read x u v:=by rw [actualAdjointPointForm_matrix,actualAdjointPointForm_matrix,hTranslate]
#print axioms XuGap.actualAdjointPointRead
#print axioms XuGap.actualAdjointPointRead_cont
#print axioms XuGap.actualAdjointPointRead_bound
#print axioms XuGap.actualAdjointPointForm
#print axioms XuGap.actualAdjointPointForm_matrix
#print axioms XuGap.actualAdjointPointForm_comp
#print axioms XuGap.actualAdjointPointForm_translate
end XuGap
