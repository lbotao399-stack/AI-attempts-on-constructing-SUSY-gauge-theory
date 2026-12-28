import XuGap.GraphApprox
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (D : Submodule ℂ H) (F G : Module.End ℂ D)

def actualFieldGraphLinear : D →ₗ[ℂ] GraphSpace H where
  toFun x := graphPair (x:H) (F x:H)
  map_add' x y := by
    simp only [Submodule.coe_add,map_add]
    rfl
  map_smul' c x := by
    simp only [map_smul,Submodule.coe_smul]
    rfl

def actualFieldGraphSpace : Submodule ℂ (GraphSpace H) :=
  (LinearMap.range (actualFieldGraphLinear D F)).topologicalClosure

omit [CompleteSpace H] in
theorem actualFieldGraphSpace_pair (x : D) :
    graphPair (x:H) (F x:H) ∈ actualFieldGraphSpace D F :=
  Submodule.le_topologicalClosure _ ⟨x,rfl⟩

omit [CompleteSpace H] in
theorem actualFieldGraphSpace_dual
    (h : ∀ x y : D, ⟪(F x:H),(y:H)⟫_ℂ = ⟪(x:H),(G y:H)⟫_ℂ)
    (y : D) (u : GraphSpace H) (hu : u ∈ actualFieldGraphSpace D F) :
    ⟪u.snd,(y:H)⟫_ℂ = ⟪u.fst,(G y:H)⟫_ℂ := by
  let E := WithLp.prodContinuousLinearEquiv 2 ℂ H H
  have hc : IsClosed {v : GraphSpace H | ⟪v.snd,(y:H)⟫_ℂ = ⟪v.fst,(G y:H)⟫_ℂ} :=
    isClosed_eq ((E.continuous.snd).inner continuous_const) ((E.continuous.fst).inner continuous_const)
  apply closure_minimal _ hc hu
  rintro v ⟨x,rfl⟩
  exact h x y

def actualFieldGraph (hd : Dense (D : Set H))
    (h : ∀ x y : D, ⟪(F x:H),(y:H)⟫_ℂ = ⟪(x:H),(G y:H)⟫_ℂ) : FieldGraph H where
  space := actualFieldGraphSpace D F
  closed := isClosed_closure
  single y hy := by
    apply hd.eq_zero_of_inner_left (𝕜 := ℂ)
    intro z
    have h' := actualFieldGraphSpace_dual D F G h z (graphPair 0 y) hy
    change ⟪y,(z:H)⟫_ℂ = ⟪(0:H),(G z:H)⟫_ℂ at h'
    rw [inner_zero_left] at h'
    exact h'

omit [CompleteSpace H] in
theorem actualFieldGraph_rel (hd : Dense (D : Set H))
    (h : ∀ x y : D, ⟪(F x:H),(y:H)⟫_ℂ = ⟪(x:H),(G y:H)⟫_ℂ) (x : D) :
    (actualFieldGraph D F G hd h).Rel (x:H) (F x:H) :=
  actualFieldGraphSpace_pair D F x

omit [CompleteSpace H] in
theorem actualFieldGraph_dual (hd : Dense (D : Set H))
    (h : ∀ x y : D, ⟪(F x:H),(y:H)⟫_ℂ = ⟪(x:H),(G y:H)⟫_ℂ) (y : D) :
    (actualFieldGraph D F G hd h).Dual (y:H) (G y:H) := by
  intro x w hx
  exact actualFieldGraphSpace_dual D F G h y (graphPair x w) hx

theorem actualFieldGraph_effect (hd : Dense (D : Set H))
    (h : ∀ x y : D, ⟪(F x:H),(y:H)⟫_ℂ = ⟪(x:H),(G y:H)⟫_ℂ)
    (t : ℝ) (ht : 0 < t) :
    ∃ A : H →L[ℂ] H, ‖A‖ ≤ 1 ∧
      (∀ x y, ⟪A x,y⟫_ℂ = ⟪x,A y⟫_ℂ) ∧
      (∀ y : H, 0 ≤ (⟪y,A y⟫_ℂ).re) ∧
      (∀ y : D, (⟪(y:H),A y⟫_ℂ).re ≤ (‖G y‖/t)^2) ∧
      (∀ x : D, ‖(F x:H)-A (F x)‖ ≤ t*‖x‖) := by
  let R := actualFieldGraph D F G hd h
  refine ⟨R.effect t,R.effect_contract t,R.effect_symm t,fun y => ?_,
    fun y => R.vacuum_cut ht (actualFieldGraph_dual D F G hd h y),
    fun x => R.cut_error ht (actualFieldGraph_rel D F G hd h x)⟩
  rw [R.effect_pair]
  positivity

#print axioms XuGap.actualFieldGraphSpace_pair
#print axioms XuGap.actualFieldGraphSpace_dual
#print axioms XuGap.actualFieldGraph
#print axioms XuGap.actualFieldGraph_rel
#print axioms XuGap.actualFieldGraph_dual
#print axioms XuGap.actualFieldGraph_effect
end XuGap
