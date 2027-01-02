import TargetBareCloverPhysicalRadialThin432
import TargetBareCloverLiteralLowReference432
import Mathlib.Analysis.Complex.RealDeriv

/-! Actual 26 oriented reference reads from central exterior degrees
and the DIRECT infinitesimal radial constant-curvature profile. No
finite pulse replacement. The literal -6 contact is part of the
original bilinear, its second exterior coefficient is exactly zero. -/
namespace TargetBareClover
open TargetReconstruction Paper
open TargetReconstruction.BareTurned
open TargetLabelMotion
open scoped Classical
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000

def radialBilinearFunctional (b:Bool):Bare→ₗ[ℂ]ℂ :=
  (if b then (2:ℂ) else -2)⁻¹ •
    ((chiral b).comp (evaluate (fun _=>1)).toLinearMap)

def radialRead (l : Field) (f : Bare) : ℂ :=
  match l with
  | .bilinear b => radialBilinearFunctional b f
  | .strength i j α =>
      deriv (fun u : ℝ => first α 2 (evaluate (radialLinks i j u) f)) 0

theorem radialBilinearColumn (b:Bool)(l:Field):
    radialBilinearFunctional b (centered l)=if l=.bilinear b then 1 else 0:=by
  cases l with
  | bilinear d =>
    simp only [radialBilinearFunctional,centered,LinearMap.smul_apply,LinearMap.comp_apply,
      AlgHom.toLinearMap_apply,chiral_bilinear,smul_eq_mul]
    cases b <;> cases d <;> norm_num
  | strength i j α =>
    cases b <;> simp [radialBilinearFunctional,centered,chiral,second_strength]

theorem radialComplexProbe (i j k l : Fin 4) :
    HasDerivAt (fun u : ℝ => clover (radialLinks i j u) k l 2)
      (radialPlane i j k l : ℂ) 0 := by
  simp only [radialClover]
  apply HasDerivAt.ofReal_comp
  have h : HasDerivAt (fun v:ℝ=>v*radialPlane i j k l) (radialPlane i j k l) 0 := by
    simpa using (hasDerivAt_id (0:ℝ)).mul_const (radialPlane i j k l)
  simpa using h.sin

theorem radialReadColumn {i j : Fin 4} (ij : i<j) (α : Fin 4)
    (l : Index) :
    HasDerivAt (fun u : ℝ => first α 2
      (evaluate (radialLinks i j u) (centered l.val)))
      (if l.val = .strength i j α then 1 else 0) 0 := by
  rcases l with ⟨b | ⟨k,l,β⟩,h⟩
  · simp only [centered,first_bilinear]
    simpa using hasDerivAt_const (0:ℝ) (0:ℂ)
  · change k<l at h
    simp only [centered,test_strength,Field.strength.injEq]
    by_cases e : β=α
    · subst β
      have hh:=radialComplexProbe i j k l
      rw [radialPlane_oriented ij h] at hh
      by_cases e : k=i ∧ l=j <;> simpa [e] using hh
    · simp only [e,false_and,and_false,if_false]
      exact hasDerivAt_const (0:ℝ) (0:ℂ)

theorem radialBilinearReference (u:Field→ℂ)(b:Bool):
    radialBilinearFunctional b (reference u)=reduce u ⟨.bilinear b,trivial⟩:=by
  let l0:Index:=⟨.bilinear b,trivial⟩
  rw [via_basis,map_sum]
  simp only [map_smul,radialBilinearColumn,smul_eq_mul]
  change (∑l:Index,reduce u l*(if l.val=.bilinear b then 1 else 0))=reduce u l0
  rw [Finset.sum_eq_single l0]
  · simp [l0]
  · intro l _ hl
    have hne:l.val≠.bilinear b:=fun he=>hl (Subtype.ext he)
    simp [hne]
  · simp

theorem radialReadReference (u : Field → ℂ) (l : Index) :
    radialRead l.val (reference u) = reduce u l := by
  rcases l with ⟨b | ⟨i,j,α⟩,h⟩
  · exact radialBilinearReference u b
  · change i<j at h
    let l0 : Index := ⟨.strength i j α,h⟩
    have hs : HasDerivAt (fun t : ℝ => ∑ l:Index, reduce u l *
        first α 2 (evaluate (radialLinks i j t) (centered l.val)))
        (∑ l:Index, reduce u l * (if l.val = .strength i j α then 1 else 0)) 0 := by
      apply HasDerivAt.fun_sum
      intro l _
      simpa [smul_eq_mul] using (radialReadColumn h α l).const_mul (reduce u l)
    have hv : (fun t : ℝ => first α 2 (evaluate (radialLinks i j t) (reference u))) =
        (fun t : ℝ => ∑ l:Index, reduce u l *
          first α 2 (evaluate (radialLinks i j t) (centered l.val))) := by
      funext t
      rw [via_basis]
      simp only [map_sum,map_smul,smul_eq_mul]
    change deriv (fun t : ℝ => first α 2 (evaluate (radialLinks i j t) (reference u))) 0
      = reduce u l0
    rw [hv,hs.deriv]
    rw [Finset.sum_eq_single l0]
    · simp [l0]
    · intro l _ hl
      have hne : l.val ≠ .strength i j α := by
        intro he
        exact hl (Subtype.ext he)
      simp [hne]
    · simp

end
end TargetBareClover
#print axioms TargetBareClover.radialBilinearColumn
#print axioms TargetBareClover.radialReadColumn
#print axioms TargetBareClover.radialReadReference
