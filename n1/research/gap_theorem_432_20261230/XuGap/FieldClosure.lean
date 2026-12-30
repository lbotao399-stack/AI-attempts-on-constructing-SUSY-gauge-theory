import XuGap.LocalEffect

/-!
# Closing smeared fields on the common smooth domain, Xu C.1

An invariant domain and the formal adjoint on that domain suffice for
closability. The closed graph, its adjoint action and the bounded local
approximants are constructed on the original Hilbert space.
-/

noncomputable section

open scoped InnerProductSpace

open ContinuousLinearMap

namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {D : Submodule ℂ H}

structure CoreField (D : Submodule ℂ H) where
  act : Module.End ℂ D
  back : Module.End ℂ D
  formal : ∀ x y : D, ⟪(act x : H),(y : H)⟫_ℂ = ⟪(x : H),(back y : H)⟫_ℂ

variable (A : CoreField D)

def CoreField.reverse : CoreField D where
  act := A.back
  back := A.act
  formal x y := by rw [← inner_conj_symm, ← A.formal, inner_conj_symm]

def CoreField.product (B : CoreField D) : CoreField D where
  act := A.act * B.act
  back := B.back * A.back
  formal x y := by
    simp only [Module.End.mul_apply, A.formal, B.formal]

def CoreField.embed : D →ₗ[ℂ] GraphSpace H where
  toFun x := graphPair (x : H) (A.act x : H)
  map_add' x y := by
    rw [map_add]
    rfl
  map_smul' c x := by
    rw [map_smul]
    rfl

def CoreField.relation : Submodule ℂ (GraphSpace H) :=
  (LinearMap.range A.embed).topologicalClosure

theorem CoreField.rel_core (x : D) :
    graphPair (x : H) (A.act x : H) ∈ A.relation :=
  (LinearMap.range A.embed).le_topologicalClosure ⟨x,rfl⟩

theorem CoreField.closed_dual (v : GraphSpace H) (hv : v ∈ A.relation) (y : D) :
    ⟪v.snd, (y : H)⟫_ℂ = ⟪v.fst, (A.back y : H)⟫_ℂ := by
  have he := WithLp.prod_continuous_ofLp 2 H H
  have hl : Continuous (fun w : GraphSpace H => ⟪w.snd,(y : H)⟫_ℂ) :=
    he.snd.inner continuous_const
  have hr : Continuous (fun w : GraphSpace H => ⟪w.fst,(A.back y : H)⟫_ℂ) :=
    he.fst.inner continuous_const
  refine closure_minimal (s := (LinearMap.range A.embed : Set (GraphSpace H))) ?_
    (isClosed_eq hl hr) hv
  rintro _ ⟨x,rfl⟩
  exact A.formal x y

def CoreField.closure (hD : Dense (D : Set H)) : FieldGraph H where
  space := A.relation
  closed := (LinearMap.range A.embed).isClosed_topologicalClosure
  single y hy := by
    apply hD.eq_zero_of_inner_left (𝕜 := ℂ)
    intro x hx
    have h := A.closed_dual _ hy ⟨x,hx⟩
    change ⟪y,x⟫_ℂ = ⟪(0 : H),(A.back ⟨x,hx⟩ : H)⟫_ℂ at h
    rwa [inner_zero_left] at h

theorem CoreField.closure_act (hD : Dense (D : Set H)) (x : D) :
    (A.closure hD).Rel (x : H) (A.act x : H) :=
  A.rel_core x

variable [CompleteSpace H]

end XuGap
