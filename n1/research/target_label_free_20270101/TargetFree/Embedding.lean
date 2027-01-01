import TargetFree.Columns

/-! The two chiral bilinears use only the upper and the lower spin pair.
The four mixed spin pairs must still be kept when testing the response. -/

namespace TargetFree
open TargetLabelMotion
open Matrix Complex TargetReconstruction Paper
open scoped ComplexConjugate
noncomputable section

open Filter
open scoped Topology

def chirality (b : Bool) : Plane :=
  if b then ⟨(0,1),by decide⟩ else ⟨(2,3),by decide⟩

def place : Index → Labels
  | ⟨.bilinear b,_⟩ => .inl (chirality b)
  | ⟨.strength i j a,h⟩ => .inr (⟨(i,j),h⟩,a)

def underlying : Labels → Field
  | .inl x => .bilinear (decide (x = chirality true))
  | .inr (x,a) => .strength x.val.1 x.val.2 a

theorem val_place (l : Index) : underlying (place l) = l.val := by
  rcases l with ⟨u,h⟩
  cases u with
  | bilinear b => cases b <;> rfl
  | strength => rfl

theorem place_injective : Function.Injective place := by
  intro i j e
  exact Subtype.ext ((val_place i).symm.trans ((congrArg underlying e).trans (val_place j)))

def factor : Index → ℂ
  | ⟨.bilinear true,_⟩ => 2
  | ⟨.bilinear false,_⟩ => -2
  | ⟨.strength ..,_⟩ => 1

theorem factor_ne (i : Index) : factor i ≠ 0 := by
  rcases i with ⟨u,h⟩
  cases u with
  | bilinear b => cases b <;> norm_num [factor]
  | strength => exact one_ne_zero

variable (ref : (Field → ℂ) →ₗ[ℂ] Bare) (extra : Plane → Bare)

def columns : Labels → Bare
  | .inl x =>
    if x = chirality true then (2 : ℂ)⁻¹ • ref (unit (.bilinear true))
    else if x = chirality false then (-2 : ℂ)⁻¹ • ref (unit (.bilinear false))
    else extra x
  | .inr (x,a) => ref (unit (.strength x.val.1 x.val.2 a))

theorem chiral_column (i : Index) :
    ref (unit i) = factor i • columns ref extra (place i) := by
  have e : chirality false ≠ chirality true := by decide
  rcases i with ⟨u,h⟩
  cases u with
  | bilinear b => cases b <;> simp [place,columns,factor,e,smul_smul]
  | strength => simp [place,columns,factor]

variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem keep_target (T : Bare →ₗ[ℂ] V)
    (hl : LinearIndependent ℂ (fun j => T (columns ref extra j))) :
    LinearIndependent ℂ (fun l : Index => T (ref (unit l))) := by
  have e : (fun l : Index => T (ref (unit l))) =
      (fun l => Units.mk0 (factor l) (factor_ne l)) •
        ((fun j => T (columns ref extra j)) ∘ place) := by
    funext l
    rw [chiral_column ref extra l, map_smul]
    rfl
  rw [e]
  exact (hl.comp place place_injective).units_smul _

end
end TargetFree

#print axioms TargetFree.chirality
#print axioms TargetFree.place
#print axioms TargetFree.underlying
#print axioms TargetFree.val_place
#print axioms TargetFree.place_injective
#print axioms TargetFree.factor
#print axioms TargetFree.factor_ne
#print axioms TargetFree.columns
#print axioms TargetFree.chiral_column
#print axioms TargetFree.keep_target
