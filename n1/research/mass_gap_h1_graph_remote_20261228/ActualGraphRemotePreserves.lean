import XuGap.ActualGraphEffectResolvent
import XuGap.ActualDoubleRemote
import XuGap.GraphResolvent
noncomputable section
namespace XuGap
open Filter Topology
open scoped InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (D : Submodule ℂ H) (Q : Module.End ℂ D) (c : ℂ)

omit [CompleteSpace H] in
theorem actualDoubleRemote_lower (hc : c*c=1) (w : GraphSpace H × GraphSpace H)
    (hw : w ∈ fieldGraph (actualDoubleDiagonal D Q (c • Q))) :
    graphPair w.1.snd (c • w.2.snd) ∈ actualFieldGraphSpace D Q := by
  let E := WithLp.prodContinuousLinearEquiv 2 ℂ H H
  let g : GraphSpace H × GraphSpace H → GraphSpace H := fun w => graphPair w.1.snd (c • w.2.snd)
  have hg : Continuous g := (WithLp.prod_continuous_equiv_symm 2 H H).comp
    (((E.continuous.snd).comp continuous_fst).prodMk
      (continuous_const.smul ((E.continuous.snd).comp continuous_snd)))
  have hclosed : IsClosed (g ⁻¹' (actualFieldGraphSpace D Q : Set (GraphSpace H))) :=
    isClosed_closure.preimage hg
  apply closure_minimal _ hclosed hw
  rintro v ⟨x,rfl⟩
  change graphPair (actualDoubleSnd D x:H)
      (c • ((c • Q) (actualDoubleSnd D x):H)) ∈ actualFieldGraphSpace D Q
  rw [LinearMap.smul_apply,Submodule.coe_smul,smul_smul,hc,one_smul]
  exact actualFieldGraphSpace_pair D Q (actualDoubleSnd D x)

variable (F G Qadj : Module.End ℂ D)
variable (hd : Dense (D:Set H))
variable (h : ∀ x y : D, ⟪(F x:H),(y:H)⟫_ℂ = ⟪(x:H),(G y:H)⟫_ℂ)
variable (hq : ∀ x y : D, ⟪(Q x:H),(y:H)⟫_ℂ = ⟪(x:H),(Qadj y:H)⟫_ℂ)

theorem actualGraphEffect_remoteStable_from_resolvent (hc : c*c=1) (t : ℝ)
    (R : GraphSpace H →L[ℂ] GraphSpace H)
    (r : CoreInverse (actualDoubleOff D (-G) F) t R)
    (hR : PreservesGraph R (actualDoubleDiagonal D Q (c • Q))) :
    (actualFieldGraph D Q Qadj hd hq).Stable
      ((actualFieldGraph D F G hd h).effect t) ((actualFieldGraph D F G hd h).effect t) := by
  let A := (actualFieldGraph D F G hd h).effect t
  let J := actualFieldGraph D Q Qadj hd hq
  have hx (x : D) : J.Rel (A x) (A (Q x)) := by
    let z := actualDoublePair D 0 x
    have hw : ((R (z:GraphSpace H)), R (actualDoubleDiagonal D Q (c • Q) z)) ∈
        fieldGraph (actualDoubleDiagonal D Q (c • Q)) :=
      hR (fieldGraph_mem _ z)
    have hlow := actualDoubleRemote_lower D Q c hc _ hw
    change graphPair (R (graphPair 0 x)).snd
      (c • (R (actualDoubleDiagonal D Q (c • Q) (actualDoublePair D 0 x))).snd) ∈ _ at hlow
    rw [actualDoubleDiagonal_pair,map_zero,LinearMap.smul_apply] at hlow
    have heq : (actualDoublePair D 0 (c • Q x):GraphSpace H) =
        c • graphPair 0 (Q x:H) := by
      apply (WithLp.equiv 2 (H×H)).injective
      apply Prod.ext
      · simp [actualDoublePair,graphPair]
      · rfl
    rw [heq,map_smul] at hlow
    change graphPair (R (graphPair 0 x)).snd
      (c • (c • (R (graphPair 0 (Q x:H))).snd)) ∈ _ at hlow
    rw [smul_smul,hc,one_smul] at hlow
    unfold A
    rw [actualGraph_effect_resolvent D F G hd h t R r,
      actualGraph_effect_resolvent D F G hd h t R r]
    exact J.space.sub_mem (actualFieldGraph_rel D Q Qadj hd hq x) (J.space.smul_mem (t:ℂ) hlow)
  intro x y hxy
  have heq : graphPair (A x) (A y) ∈ J.space := by
    let E := WithLp.prodContinuousLinearEquiv 2 ℂ H H
    let g : GraphSpace H → GraphSpace H := fun w => graphPair (A w.fst) (A w.snd)
    have hg : Continuous g := (WithLp.prod_continuous_equiv_symm 2 H H).comp
      (((A.continuous.comp E.continuous.fst)).prodMk (A.continuous.comp E.continuous.snd))
    have hclosed : IsClosed (g ⁻¹' (J.space:Set (GraphSpace H))) := J.closed.preimage hg
    apply closure_minimal _ hclosed hxy
    rintro v ⟨z,rfl⟩
    exact hx z
  exact heq

#print axioms XuGap.actualDoubleRemote_lower
#print axioms XuGap.actualGraphEffect_remoteStable_from_resolvent
end XuGap
