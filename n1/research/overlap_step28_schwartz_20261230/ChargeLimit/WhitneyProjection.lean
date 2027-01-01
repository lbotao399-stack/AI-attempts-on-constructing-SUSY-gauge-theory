import ChargeLimit.WhitneyPair

/-! Finite-dimensional least squares on any face subspace.
The residual is orthogonal and depends linearly on the input. -/
noncomputable section
open Paper
namespace ChargeLimit.Whitney
variable {N : ℕ+} {i j k : Fin 4}

variable {b c : Bit} {x y : Lattice N}

variable {A B : Edges N} {a : Edges (N*2)} {F G : Faces N} {f g : Scalar N}

variable (V : Submodule ℝ (Faces N))

def read : Faces N →ₗ[ℝ] Module.Dual ℝ V where
  toFun F := {
    toFun G := pairFaces F G.val
    map_add' := fun _ _ => add_right _ _ _
    map_smul' := fun _ _ => scale_right _ _ _
  }
  map_add' := by intro F G; ext H; exact add_left _ _ _
  map_smul' := by intro r F; ext H; exact scale_left _ _ _

lemma injective : Function.Injective ((read V).comp V.subtype) := by
  intro F G h
  have he : pairFaces F.val (F-G).val = pairFaces G.val (F-G).val :=
    DFunLike.congr_fun h (F-G)
  have hh : (F-G).val = 0 := by
    apply definite
    rw [← self,show (F-G).val = F.val-G.val from rfl,sub_left]
    exact sub_eq_zero.mpr he
  exact sub_eq_zero.mp (Subtype.ext hh : F - G = 0)

def riesz : V ≃ₗ[ℝ] Module.Dual ℝ V :=
  LinearEquiv.ofInjectiveOfFinrankEq ((read V).comp V.subtype) (injective V)
    Subspace.dual_finrank_eq.symm

def part : Faces N →ₗ[ℝ] Faces N :=
  V.subtype.comp ((riesz V).symm.toLinearMap.comp (read V))

lemma part_mem (F : Faces N) : part V F ∈ V := ((riesz V).symm (read V F)).property

lemma riesz_apply (X Y : V) : riesz V X Y = pairFaces X.val Y.val := rfl
lemma read_apply (F : Faces N) (Y : V) : read V F Y = pairFaces F Y.val := rfl
lemma part_apply (F : Faces N) : part V F = ((riesz V).symm (read V F)).val := rfl

lemma equal (F : Faces N) (h : G ∈ V) :
    pairFaces (part V F) G = pairFaces F G := by
  have he := DFunLike.congr_fun ((riesz V).apply_symm_apply (read V F)) (⟨G,h⟩ : V)
  rw [riesz_apply,read_apply,← part_apply] at he
  exact he

def residual : Faces N →ₗ[ℝ] Faces N := LinearMap.id - part V

theorem stationarity (F : Faces N) (h : G ∈ V) : pairFaces (residual V F) G = 0 := by
  change pairFaces (F - part V F) G = 0
  rw [sub_left,equal _ _ h,sub_self]

end ChargeLimit.Whitney
