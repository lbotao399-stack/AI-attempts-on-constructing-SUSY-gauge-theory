import XuGap.SourceExterior

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Two copies at the same fixed gauge field

The pair is a bilinear functional. Each left or right priming
operation acts on its own test argument by precomposition.
-/

abbrev Twins (I : Type) := Bra I →ₗ[ℂ] Ket I
abbrev OnTwins (I : Type) := Module.End ℂ (Twins I)

variable {I : Type}

def double (W : Ket I) : Twins I := W.smulRight W

theorem double_apply (W : Ket I) (a b : Bra I) : double W a b = W a * W b := rfl

def read : Twins I →ₗ[ℂ] ℂ where
  toFun F := F 1 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem read_apply (F : Twins I) : read F = F 1 1 := rfl

def left : Acting I →ₗ[ℂ] OnTwins I where
  toFun T :=
    { toFun := fun F => F.comp T
      map_add' := fun F G => rfl
      map_smul' := fun c F => rfl }
  map_add' S T := by
    apply LinearMap.ext
    intro F
    exact LinearMap.ext fun a => map_add F (S a) (T a)
  map_smul' c T := by
    apply LinearMap.ext
    intro F
    exact LinearMap.ext fun a => map_smul F c (T a)

def right : Acting I →ₗ[ℂ] OnTwins I where
  toFun T :=
    { toFun := fun F =>
        { toFun := fun a => (F a).comp T
          map_add' := fun a b => LinearMap.ext fun x => by simp only [map_add, LinearMap.comp_apply,LinearMap.add_apply]
          map_smul' := fun c a => LinearMap.ext fun x => by simp only [map_smul,LinearMap.comp_apply,LinearMap.smul_apply,RingHom.id_apply] }
      map_add' := fun F G => rfl
      map_smul' := fun c F => rfl }
  map_add' S T := by
    apply LinearMap.ext
    intro F
    exact LinearMap.ext fun a => LinearMap.ext fun b => map_add (F a) (S b) (T b)
  map_smul' c T := by
    apply LinearMap.ext
    intro F
    exact LinearMap.ext fun a => LinearMap.ext fun b => map_smul (F a) c (T b)

theorem left_apply (T : Acting I) (F : Twins I) (a b : Bra I) :
    left T F a b = F (T a) b := rfl

theorem right_apply (T : Acting I) (F : Twins I) (a b : Bra I) :
    right T F a b = F a (T b) := rfl

theorem twin_ext {X Y : OnTwins I}
    (h : ∀ (F : Twins I) (a b : Bra I), X F a b = Y F a b) : X = Y :=
  LinearMap.ext fun F => LinearMap.ext fun a => LinearMap.ext (h F a)

theorem left_right (S T : Acting I) : left S * right T = right T * left S :=
  twin_ext fun _ _ _ => rfl

#print axioms XuGap.OriginalMeasure.Occupied.double_apply
#print axioms XuGap.OriginalMeasure.Occupied.read_apply
#print axioms XuGap.OriginalMeasure.Occupied.left_apply
#print axioms XuGap.OriginalMeasure.Occupied.right_apply
#print axioms XuGap.OriginalMeasure.Occupied.twin_ext
#print axioms XuGap.OriginalMeasure.Occupied.left_right

end XuGap.OriginalMeasure.Occupied
