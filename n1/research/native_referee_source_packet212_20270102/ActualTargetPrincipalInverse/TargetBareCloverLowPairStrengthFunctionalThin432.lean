import TargetBareCloverRadialFunctionalThin432
import TargetBareCloverActualFirstPrincipalMatrix432

/-! The literal target first low read includes all SIX color-singlet
two-open directions, not only the two physical chiral bilinears, and
24 odd curvature-spin directions. Actual original TargetFree columns
keep the chiral scalar -6; degree-two/degree-one readers remove it only
at the coefficient read, never from the physical word a second time.
No generated interacting first matrix or measured/retained fit is
asserted by this bare reference identity. -/
namespace TargetFree
open TargetLabelMotion TargetReconstruction Paper Matrix Complex
noncomputable section
abbrev Odd := Plane × Axis
abbrev Labels := Plane ⊕ Odd

variable (ref : (Field → ℂ) →ₗ[ℂ] Bare) (extra : Plane → Bare)

def columns : Labels → Bare
  | .inl x =>
    if x = chirality true then (2 : ℂ)⁻¹ • ref (unit (.bilinear true))
    else if x = chirality false then (-2 : ℂ)⁻¹ • ref (unit (.bilinear false))
    else extra x
  | .inr (x,a) => ref (unit (.strength x.val.1 x.val.2 a))

end
end TargetFree

namespace TargetBareClover
open TargetReconstruction Paper
open TargetReconstruction.BareTurned
open TargetLabelMotion TargetFree
open scoped Classical
noncomputable section

def actualPairReader (p:Plane):Bare→ₗ[ℂ]ℂ :=
  (second p.val.1 p.val.2).comp (evaluate (fun _=>1)).toLinearMap

theorem actualPairReaderOne (p:Plane):actualPairReader p 1=0:=by
  simp [actualPairReader,second_one]

theorem actualPairReaderSpinPair (p q:Plane):
    actualPairReader p (spinPair q)=if q=p then 1 else 0:=by
  exact actualTargetSecondSpinPair432 p q (fun _=>1)

theorem actualPairReaderStrength (p:Plane)(i j α:Fin 4):
    actualPairReader p (strength i j α)=0:=by
  simp [actualPairReader,second_strength]

theorem actualRadialReaderSpinPair (i j α:Fin 4)(p:Plane):
    radialStrengthFunctional i j α (spinPair p)=0:=by
  change deriv (fun t:ℝ=>first α 2 (evaluate (radialLinks i j t) (spinPair p))) 0=0
  have he:(fun t:ℝ=>first α 2 (evaluate (radialLinks i j t) (spinPair p)))=(fun _=>0):=by
    funext t
    simp [spinPair,map_sum,map_mul,read_letter,as_psi,first_product]
  rw [he]
  simp

theorem actualRadialReaderOne (i j α:Fin 4):
    radialStrengthFunctional i j α 1=0:=by
  change deriv (fun t:ℝ=>first α 2 (evaluate (radialLinks i j t) 1)) 0=0
  simp [first_one]

def actualLowReader : Labels→(Bare→ₗ[ℂ]ℂ)
  | .inl p=>actualPairReader p
  | .inr (p,α)=>radialStrengthFunctional p.val.1 p.val.2 α

theorem actualPairReaderBilinear (p:Plane)(b:Bool):
    actualPairReader p (bilinear b)=(if b then 2 else -2:ℂ)*
      (if chirality b=p then 1 else 0):=by
  rw [bilinear,map_sub,map_smul,map_nsmul,actualPairReaderSpinPair,
    actualPairReaderOne,nsmul_zero,sub_zero,smul_eq_mul]

theorem actualRadialReaderBilinear (i j α:Fin 4)(b:Bool):
    radialStrengthFunctional i j α (bilinear b)=0:=by
  rw [bilinear,map_sub,map_smul,map_nsmul,actualRadialReaderSpinPair,
    actualRadialReaderOne,smul_zero,nsmul_zero,sub_zero]

theorem actualLowReaderPairColumn (p q:Plane):
    actualLowReader (.inl p) (columns reference spinPair (.inl q))=
      if q=p then 1 else 0:=by
  unfold actualLowReader columns
  by_cases h:q=chirality true
  · subst q
    simp only [if_pos rfl,map_smul,unit,reference_single,centered,
      actualPairReaderBilinear,smul_eq_mul]
    by_cases e:chirality true=p <;> norm_num [actualPairReaderBilinear,e]
  · by_cases h':q=chirality false
    · subst q
      simp only [if_neg h,if_pos rfl,map_smul,unit,reference_single,centered,
        actualPairReaderBilinear,smul_eq_mul]
      by_cases e:chirality false=p <;> norm_num [actualPairReaderBilinear,e]
    · simp [h,h',actualPairReaderSpinPair]

theorem actualLowReaderOddOnPair (p q:Plane)(α:Axis):
    actualLowReader (.inr (p,α)) (columns reference spinPair (.inl q))=0:=by
  unfold actualLowReader columns
  by_cases h:q=chirality true
  · subst q
    simp [unit,reference_single,centered,actualRadialReaderBilinear]
  · by_cases h':q=chirality false
    · subst q
      simp [h,unit,reference_single,centered,actualRadialReaderBilinear]
    · simp [h,h',actualRadialReaderSpinPair]

theorem actualLowReaderPairOnOdd (p q:Plane)(α:Axis):
    actualLowReader (.inl p) (columns reference spinPair (.inr (q,α)))=0:=by
  simp [actualLowReader,columns,unit,reference_single,centered,actualPairReaderStrength]

theorem actualLowReaderOddColumn (p q:Plane)(α β:Axis):
    actualLowReader (.inr (p,α)) (columns reference spinPair (.inr (q,β)))=
      if q=p ∧ β=α then 1 else 0:=by
  rcases p with ⟨⟨i,j⟩,hij⟩
  rcases q with ⟨⟨k,l⟩,hkl⟩
  simp only [actualLowReader,columns,unit,reference_single,centered]
  change deriv (fun t:ℝ=>first α 2 (evaluate (radialLinks i j t) (strength k l β))) 0=_
  have h:= (radialReadColumn hij α (⟨.strength k l β,hkl⟩:Index)).deriv
  simpa [centered,Subtype.ext_iff,Prod.ext_iff,and_assoc] using h

theorem actualLowColumnRead (l r:Labels):
    actualLowReader l (columns reference spinPair r)=if r=l then 1 else 0:=by
  cases l with
  | inl p =>
    cases r with
    | inl q =>simpa using actualLowReaderPairColumn p q
    | inr t =>simpa using actualLowReaderPairOnOdd p t.1 t.2
  | inr s =>
    cases r with
    | inl q =>simpa using actualLowReaderOddOnPair s.1 q s.2
    | inr t =>simpa [Prod.ext_iff] using actualLowReaderOddColumn s.1 t.1 s.2 t.2

end
end TargetBareClover
#print axioms TargetBareClover.actualPairReaderSpinPair
#print axioms TargetBareClover.actualLowColumnRead
