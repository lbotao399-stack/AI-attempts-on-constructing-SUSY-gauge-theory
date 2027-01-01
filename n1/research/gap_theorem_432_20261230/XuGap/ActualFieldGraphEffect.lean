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
    intro x hx
    let z : D := ⟨x, hx⟩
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

end XuGap
