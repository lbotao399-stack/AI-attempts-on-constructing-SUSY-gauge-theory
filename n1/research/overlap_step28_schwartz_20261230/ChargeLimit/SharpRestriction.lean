import ChargeLimit.SharpAdjoint

/-! Restriction to the dense words is inverse on the part of the
data that enters the heat construction. -/
noncomputable section
open Paper Filter MeasureTheory Set
open scoped Topology InnerProductSpace SchwartzMap
namespace ChargeLimit.Heat
variable {D E : Type} [AddCommGroup D] [Module ℂ D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
open Ordered Tubes
variable {K : Flow E} {size : D → ℝ} {step : ℝ → Three → D → D}

namespace Model
variable (W : Model K size step)

def entry (T : EndOp E) : Entries D where
  toFun x := (innerₛₗ ℂ (W.eval x)).comp (T.toLinearMap.comp W.eval)
  map_add' x y := by
    ext z
    change ⟪W.eval (x+y),T (W.eval z)⟫_ℂ = ⟪W.eval x,T (W.eval z)⟫_ℂ + ⟪W.eval y,T (W.eval z)⟫_ℂ
    rw [map_add,inner_add_left]
  map_smul' c x := by
    ext z
    change ⟪W.eval (c • x),T (W.eval z)⟫_ℂ = star c * ⟪W.eval x,T (W.eval z)⟫_ℂ
    rw [map_smul,inner_smul_left]
    rfl

lemma entry_apply (T : EndOp E) (x y : D) :
    W.entry T x y = ⟪W.eval x,T (W.eval y)⟫_ℂ := rfl

theorem bound_iff {L : ℝ → Profile → EndOp E} {R C : ℝ} {N j : ℕ} :
    ScalarBound size (fun e f => W.entry (L e f)) R N j C ↔ LocalBound L R N j C := by
  refine and_congr_right fun hc => ?_
  refine forall_congr' fun e => forall_congr' fun he => forall_congr' fun f =>
    forall_congr' fun _ => forall_congr' fun M => forall_congr' fun hm =>
      forall_congr' fun _ => ?_
  have hp := he.1
  rw [W.toWords.norm_iff (by positivity)]
  simp only [entry_apply,W.length]

def restrict (A : Smeared K) : Sharp size step where
  value e f := W.entry (A.read e f)
  add e he f g hf hg x y := by
    simp only [entry_apply,A.add _ he _ _ hf hg,add_apply,inner_add_right]
  scale e he c f hf x y := by
    simp only [entry_apply,A.scale _ he _ _ hf,smul_apply,inner_smul_right]
  bounds R hp := by
    obtain ⟨N,j,C,hb⟩ := A.bounds R hp
    exact ⟨N,j,C,W.bound_iff.mpr hb⟩
  move e s he hs h1 f hf a x y := by
    rw [entry_apply,entry_apply,A.move e s he hs h1 f hf]
    change ⟪W.eval x,K.spatial s a (A.read e f (K.spatial s (-a) (W.eval y)))⟫_ℂ = _
    rw [← ContinuousLinearMap.adjoint_inner_left,← ContinuousLinearMap.star_eq_adjoint,
      W.spatial_star hs,W.move _ hs,W.move _ hs]

theorem lift_restrict (A : Smeared K) {e : ℝ} (he : Scale e)
    {f : Profile} (hf : HasCompactSupport (⇑f)) :
    (W.smeared (W.restrict A)).read e f = A.read e f :=
  (W.unique _ he hf fun _ _ => rfl).symm

theorem restrict_lift (B : Sharp size step) {e : ℝ} (he : Scale e)
    {f : Profile} (hf : HasCompactSupport (⇑f)) :
    (W.restrict (W.smeared B)).value e f = B.value e f := by
  ext x y
  exact W.read_entry B he hf x y

end Model
end ChargeLimit.Heat
