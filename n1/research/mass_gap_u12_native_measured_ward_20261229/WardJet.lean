import XuGap.WardInsertion
import Mathlib.Algebra.DualNumber

/-! # First jets. The first component is the value and the second is its derivative. -/

noncomputable section
namespace XuGap.Measured

/-- A value and one ordinary link derivative. -/
def Jet (E : Type*) := E × E

end XuGap.Measured
namespace XuGap.Measured.Jet

open TrivSqZeroExt
variable {E R : Type*} [AddCommGroup E] [CommRing R] [Module R E]

instance jetGroup : AddCommGroup (Jet E) := inferInstanceAs (AddCommGroup (E × E))

def value (x : Jet E) : E := x.1
def dot (x : Jet E) : E := x.2

omit [AddCommGroup E] in
theorem ext {x y : Jet E} (h : value x = value y) (t : dot x = dot y) : x = y :=
  Prod.ext h t

theorem value_add (x y : Jet E) : value (x+y) = value x + value y := rfl
theorem dot_add (x y : Jet E) : dot (x+y) = dot x + dot y := rfl
theorem value_zero : value (0 : Jet E) = 0 := rfl
theorem dot_zero : dot (0 : Jet E) = 0 := rfl

instance jetSmul : SMul (DualNumber R) (Jet E) :=
  ⟨fun c x => (c.fst • value x, c.fst • dot x + c.snd • value x)⟩

theorem value_smul (c : DualNumber R) (x : Jet E) : value (c • x) = c.fst • value x := rfl
theorem dot_smul (c : DualNumber R) (x : Jet E) :
    dot (c • x) = c.fst • dot x + c.snd • value x := rfl

instance jetModule : Module (DualNumber R) (Jet E) where
  one_smul x := by
    apply Jet.ext <;> simp only [value_smul,dot_smul,fst_one,snd_one,one_smul,zero_smul,add_zero]
  mul_smul c d x := by
    apply Jet.ext <;> simp only [value_smul,dot_smul,fst_mul,DualNumber.snd_mul,
      smul_add,add_smul,mul_smul]
    abel
  smul_add c x y := by
    apply Jet.ext <;> simp only [value_smul,dot_smul,value_add,dot_add,smul_add]
    abel
  smul_zero c := by
    apply Jet.ext <;> simp only [value_smul,dot_smul,value_zero,dot_zero,smul_zero,add_zero]
  add_smul c d x := by
    apply Jet.ext <;> simp only [value_smul,dot_smul,value_add,dot_add,fst_add,snd_add,add_smul]
    abel
  zero_smul x := by
    apply Jet.ext <;> simp only [value_smul,dot_smul,value_zero,dot_zero,fst_zero,snd_zero,
      zero_smul,add_zero]

def flow (R E : Type*) [CommRing R] [AddCommGroup E] [Module R E] :
    Flow (DualNumber R) R (Jet E) E where
  atPoint := TrivSqZeroExt.fst
  dot := TrivSqZeroExt.snd
  value := ⟨⟨Jet.value, rfl⟩, value_add⟩
  act := ⟨⟨Jet.dot, rfl⟩, dot_add⟩
  value_smul := Jet.value_smul
  act_smul := Jet.dot_smul

/-- A varied linear entry acts by the full product rule. -/
def lift (T dT : E →ₗ[R] E) : Jet E →ₗ[DualNumber R] Jet E where
  toFun x := (T (value x), T (dot x) + dT (value x))
  map_add' x y := by
    apply Jet.ext
    · change T (value (x+y)) = T (value x) + T (value y)
      rw [value_add,map_add]
    · change T (dot (x+y)) + dT (value (x+y)) =
        T (dot x) + dT (value x) + (T (dot y) + dT (value y))
      rw [value_add,dot_add,map_add,map_add]
      abel
  map_smul' c x := by
    apply Jet.ext
    · change T (value (c • x)) = c.fst • T (value x)
      rw [value_smul,map_smul]
    · change T (dot (c • x)) + dT (value (c • x)) =
        c.fst • (T (dot x) + dT (value x)) + c.snd • T (value x)
      simp only [dot_smul,value_smul,map_add,map_smul,smul_add]
      abel

theorem value_lift (T dT : E →ₗ[R] E) (x : Jet E) : value (lift T dT x) = T (value x) := rfl

theorem dot_lift (T dT : E →ₗ[R] E) (x : Jet E) :
    dot (lift T dT x) = T (dot x) + dT (value x) := rfl

#print axioms XuGap.Measured.Jet
#print axioms XuGap.Measured.Jet.jetGroup
#print axioms XuGap.Measured.Jet.value
#print axioms XuGap.Measured.Jet.dot
#print axioms XuGap.Measured.Jet.ext
#print axioms XuGap.Measured.Jet.value_add
#print axioms XuGap.Measured.Jet.dot_add
#print axioms XuGap.Measured.Jet.value_zero
#print axioms XuGap.Measured.Jet.dot_zero
#print axioms XuGap.Measured.Jet.jetSmul
#print axioms XuGap.Measured.Jet.value_smul
#print axioms XuGap.Measured.Jet.dot_smul
#print axioms XuGap.Measured.Jet.jetModule
#print axioms XuGap.Measured.Jet.flow
#print axioms XuGap.Measured.Jet.lift
#print axioms XuGap.Measured.Jet.value_lift
#print axioms XuGap.Measured.Jet.dot_lift

end XuGap.Measured.Jet
