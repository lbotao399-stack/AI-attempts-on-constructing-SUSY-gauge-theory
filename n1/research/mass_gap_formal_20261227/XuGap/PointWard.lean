import XuGap.PointProbe
import XuGap.WeakVariation

/-!
# A weak point identity from the ordinary stress law on compact tests

Only the external vectors are acted on by an unbounded charge. The
two entries have continuous integrands on the same domain at the origin.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H ι L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
  (X : ContinuumSector S L ι)


theorem ContinuumSector.point_equality (a : ι)
    (A : Module.End ℂ S.resolution.smooth) (hs : SymmetricOnCore A)
    (ha : ∀ f : SpaceTest, HasCompactSupport ⇑f → tsupport f ⊆ localCone 1 →
      Commute A (X.fields.smear a f).act)
    (u v : S.resolution.smooth) :
    (X.fields.form a).read 0 (A u) v = (X.fields.form a).read 0 u (A v) := by
  let F := X.fields.form a
  apply sub_eq_zero.mp
  apply point_by_tests (fun x => F.read x (A u) v - F.read x u (A v))
    ((F.continuous _ _).sub (F.continuous _ _))
  intro f hf hv
  have h := DFunLike.congr_fun (ha f hf hv).eq v
  change A ((X.fields.smear a f).act v) = (X.fields.smear a f).act (A v) at h
  simp_rw [mul_sub]
  rw [integral_sub (X.sample_integrable a f hf _ _) (X.sample_integrable a f hf _ _)]
  rw [← X.fields.sample a f hf,← X.fields.sample a f hf,← hs,h,sub_self]

variable (i : TripleIndex → ι)

theorem ContinuumSector.point_ward (W : StressSystem X.fields i)
    (hi : ∀ p, X.fields.conjugate (i p) = i p)
    (a : ι) {r : ℝ} (hr : 1 < r) (j : HookIdx) (u v : S.resolution.smooth) :
    (X.fields.form a).read 0 (X.fields.susy.P j u) v -
      (X.fields.form a).read 0 u (X.fields.susy.P j v) =
    (X.fields.form a).read 0 (X.fields.localCharge i j r u) v -
      (X.fields.form a).read 0 u (X.fields.localCharge i j r v) := by
  have h0 := zero_lt_one.trans hr
  let A := X.fields.localCharge i j r - X.fields.susy.P j
  have ha : SymmetricOnCore A := by
    intro x y
    simp only [A,LinearMap.sub_apply,Submodule.coe_sub,inner_sub_right,inner_sub_left]
    rw [X.fields.charge_real i hi j h0]
    rw [show ⟪(X.fields.susy.P j x : H),(y : H)⟫_ℂ =
      ⟪(x : H),(X.fields.susy.P j y : H)⟫_ℂ from X.symmetric j x y]
  have h := X.point_equality a A ha (fun f hf hv =>
    W.local_commute a f hf hv hr h0 j) u v
  simp only [A,LinearMap.sub_apply,map_sub] at h
  linear_combination -h

#print axioms XuGap.ContinuumSector.point_equality
#print axioms XuGap.ContinuumSector.point_ward

end XuGap
