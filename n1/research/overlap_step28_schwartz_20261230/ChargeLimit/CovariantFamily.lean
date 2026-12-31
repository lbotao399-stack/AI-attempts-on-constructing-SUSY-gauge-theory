import ChargeLimit.MatrixPairing
import ChargeLimit.ShearDescent

/-! Invariant outer vectors give mixed invariant kernels. Covariance
on weak images follows from the domain adjoint, without requiring
differentiable or analytic vectors in the invariant subspace. -/
noncomputable section
open Paper
open scoped InnerProductSpace
namespace ChargeLimit.Vacua
open Physical Ordered GNS
variable {T : QuantumTheory} {W : SectorBase T}

lemma polynomial_move (V : Kinematics T) (a : X) (A : Spin) (w : Word) (p : T.domain) :
    act V a A (product T w p) = polynomial T (basisMotion a A w) (act V a A p) := by
  induction w with
  | nil => rw [basisMotion,polynomial_ket]; rfl
  | cons e w ih =>
    rcases e with ⟨l,f⟩
    simp only [product,basisMotion,map_sum,map_smul,polynomial_prepend,Module.End.mul_apply,
      LinearMap.sum_apply,LinearMap.smul_apply,CoreDomain.covariance_D,ih]

namespace Family
variable (F : Family W)

lemma covariance (hs : Scalars W) (a : X) (A : Spin) (x : Fixed W) (w : Word) :
    F.lift (basisMotion a A w) x = T.poincare a A (F.apply w x) := by
  let V := kinBase W
  have he := adj_transform V a A (product_adj V w) (polynomial_move V a A w)
  apply (F.lift_image he x).unique W
  intro p
  have h (u : T.domain) :
      ⟪T.poincare a A (F.apply w x),(act V a A u:T.H)⟫_ℂ =
      ⟪(x:T.H),((act V a A*reverseProduct T w*undo V a A) (act V a A u):T.H)⟫_ℂ := by
    rw [Module.End.mul_apply,undo_act,Module.End.mul_apply,act_val,act_val,
      LinearIsometryEquiv.inner_map_map,← hs a A x,LinearIsometryEquiv.inner_map_map]
    exact F.image w x u
  simpa only [act_undo] using h (undo V a A p)

theorem invariant (hs : Scalars W) (x y : Fixed W) : Invariant (entry (F.reading x y)) := by
  intro a A u v
  rw [F.gram_eq,F.covariance hs,F.covariance hs,LinearIsometryEquiv.inner_map_map,F.pairing]

end Family
end ChargeLimit.Vacua
