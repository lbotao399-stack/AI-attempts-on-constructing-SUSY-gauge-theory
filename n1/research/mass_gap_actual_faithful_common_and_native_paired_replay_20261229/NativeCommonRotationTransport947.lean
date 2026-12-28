import XuGap.NativeCommonAngularTransport947
import XuGap.PointSelection
import XuGap.BoostSelection

noncomputable section
namespace XuGap
open Filter
variable {V W : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

def RotationFields.onFaithful (R : RotationFields W) (e : V ≃ₗ[ℂ] W) :
    RotationFields V where
  Q i := commonPullEnd e (R.Q i)
  q := commonPullEnd e R.q
  q' := commonPullEnd e R.q'
  p i := commonPullEnd e (R.p i)
  d i := commonPullEnd e (R.d i)
  j i := e.symm (R.j i)
  l i := e.symm (R.l i)
  X := e.symm R.X
  Xstar := e.symm R.Xstar
  B := e.symm R.B
  QQ i k v := by
    apply e.injective
    simpa only [map_add,map_zero,commonPullEnd_read] using R.QQ i k (e v)
  qq' v := by
    apply e.injective
    simpa only [map_add,map_zero,commonPullEnd_read] using R.qq' (e v)
  sq v := by
    apply e.injective
    simpa only [map_zero,commonPullEnd_read] using R.sq (e v)
  qQ i v := by
    apply e.injective
    simpa only [map_add,map_smul,commonPullEnd_read] using R.qQ i (e v)
  q'Q i v := by
    apply e.injective
    simpa only [map_add,map_smul,commonPullEnd_read] using R.q'Q i (e v)
  Qp i k v := by
    apply e.injective
    simpa only [commonPullEnd_read] using R.Qp i k (e v)
  qp i v := by
    apply e.injective
    simpa only [commonPullEnd_read] using R.qp i (e v)
  dQ i k v := by
    apply e.injective
    simpa only [commonPullEnd_read] using R.dQ i k (e v)
  chiral := by
    apply e.injective
    simpa only [commonPullEnd_read,LinearEquiv.apply_symm_apply,map_zero] using R.chiral
  anomaly i := by
    apply e.injective
    simpa only [map_sub,commonPullEnd_read,LinearEquiv.apply_symm_apply] using R.anomaly i
  adj_j := by
    apply e.injective
    simpa only [map_sub,commonPullEnd_read,LinearEquiv.apply_symm_apply] using R.adj_j
  adj_l := by
    apply e.injective
    simpa only [map_sub,commonPullEnd_read,LinearEquiv.apply_symm_apply] using R.adj_l
  special := by
    apply e.injective
    simpa only [map_sub,commonPullEnd_read,LinearEquiv.apply_symm_apply] using R.special

theorem RotationFields.onFaithful_along (R : RotationFields W)
    (e : V ≃ₗ[ℂ] W) (u : Fin 2 → ℂ) :
    (R.onFaithful e).along u = commonPullEnd e (R.along u) := by
  ext v
  apply e.injective
  simp [RotationFields.along,RotationFields.onFaithful,LinearMap.sum_apply]

def PointBoost.onFaithful {q : Module.End ℂ W}
    (B : PointBoost q) (e : V ≃ₗ[ℂ] W) : PointBoost (commonPullEnd e q) where
  act t := commonPullEnd e (B.act t)
  parity := commonPullEnd e B.parity
  invol v := by
    apply e.injective
    simpa only [commonPullEnd_read] using B.invol (e v)
  odd v := by
    apply e.injective
    simpa only [map_neg,commonPullEnd_read] using B.odd (e v)
  commute t v := by
    apply e.injective
    simpa only [commonPullEnd_read] using B.commute t (e v)
  shift t v := by
    apply e.injective
    simpa only [map_smul,commonPullEnd_read] using B.shift t (e v)
  spectrum v := by
    obtain ⟨s,a,h,ha⟩ := B.spectrum (e v)
    refine ⟨s,fun k => e.symm (a k),e.injective ?_,?_⟩
    · simpa only [map_sum,LinearEquiv.apply_symm_apply] using h
    · intro k hk t
      apply e.injective
      simpa only [map_smul,commonPullEnd_read,LinearEquiv.apply_symm_apply] using ha k hk t

theorem PointBoost.onFaithful_weight {q : Module.End ℂ W}
    (B : PointBoost q) (e : V ≃ₗ[ℂ] W) (k : ℝ) (v : V) :
    (B.onFaithful e).Weight k v ↔ B.Weight k (e v) := by
  constructor
  · intro h t
    simpa [PointBoost.onFaithful] using congrArg e (h t)
  · intro h t
    apply e.injective
    simpa [PointBoost.onFaithful] using h t

variable {Ω A C I Z : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup A] [InnerProductSpace ℂ A]
  [NormedAddCommGroup C] [InnerProductSpace ℂ C]
  [AddCommGroup Z] [Module ℂ Z]
  {D : AngularExpansion Ω A C} {P : Separated I W}
  {N : AngularWord P (C × Z)} {z : Z} {p q : Module.End ℂ W}

def AngularMotion.onFaithful (G : AngularMotion D N z p q)
    (e : V ≃ₗ[ℂ] W) :
    AngularMotion D (N.onFaithful e) z (commonPullEnd e p) (commonPullEnd e q) where
  U := G.U.onFaithful e
  M := G.M.onFaithful e
  T := G.T
  Q := G.Q
  hp i v := by simpa using G.hp i (e v)
  hq i v := by simpa using G.hq i (e v)
  motion b i := G.motion b i

#print axioms XuGap.RotationFields.onFaithful
#print axioms XuGap.RotationFields.onFaithful_along
#print axioms XuGap.PointBoost.onFaithful
#print axioms XuGap.PointBoost.onFaithful_weight
#print axioms XuGap.AngularMotion.onFaithful
end XuGap
