import XuGap.ActualMicroscopicRowsU01
import XuGap.OriginalU05CurrentFluxTrace851
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Actual original Algebra (3) spin intertwiners.
The source uses gammaSpin, chargeSpin of the microscopic old
Weyl convention, plus indices 0,1 and minus indices 2,3.
No abstract choice of four independent matrices. -/
noncomputable section
namespace XuGap.ActualMicroscopicRowsU01
open XuGap.ActualFiniteSU2OverlapU01
open scoped Matrix BigOperators
open Complex

def originalPlusIndex (a:Fin 2):Fin 4:=⟨a.val,by omega⟩
def originalMinusIndex (a:Fin 2):Fin 4:=⟨2+a.val,by omega⟩

theorem oldChargeSpinInverse:
    chargeSpin*(-chargeSpin)=(1:Matrix (Fin 4)(Fin 4) ℂ)∧
    (-chargeSpin)*chargeSpin=(1:Matrix (Fin 4)(Fin 4) ℂ):=by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [chargeSpin_literal,Matrix.mul_apply,Fin.sum_univ_four,Matrix.one_apply]

def originalFluxSpinMatrix (μ:Fin 4):Matrix (Fin 2)(Fin 2) ℂ:=
  fun a b=>(gammaSpin μ*(-chargeSpin)) (originalPlusIndex a) (originalMinusIndex b)

theorem originalFluxSpinMatrix_literal:
    originalFluxSpinMatrix =
      ![!![-I,0;0,I],!![-1,0;0,-1],!![0,I;I,0],!![0,-1;1,0]]:=by
  funext μ
  ext a b
  fin_cases μ <;> fin_cases a <;> fin_cases b <;>
    norm_num [originalFluxSpinMatrix,originalPlusIndex,originalMinusIndex,
      chargeSpin_literal,gammaSpin,Matrix.mul_apply,Fin.sum_univ_four]

/-- The two complex diagonal/anti-diagonal pairs have invertible
two-by-two coefficient systems. This proves the original four
physical t^μ matrices independent, including over ℝ. -/
theorem originalFluxSpinMatrix_independent:
    LinearIndependent ℝ originalFluxSpinMatrix:=by
  rw [Fintype.linearIndependent_iff]
  intro g hg μ
  have h00:=congrFun (congrFun hg (0:Fin 2)) (0:Fin 2)
  have h11:=congrFun (congrFun hg (1:Fin 2)) (1:Fin 2)
  have h01:=congrFun (congrFun hg (0:Fin 2)) (1:Fin 2)
  have h10:=congrFun (congrFun hg (1:Fin 2)) (0:Fin 2)
  simp [Fin.sum_univ_four,originalFluxSpinMatrix_literal,Matrix.sum_apply] at h00 h11 h01 h10
  have h1:=congrArg Complex.re h00
  have h0:=congrArg Complex.im h00
  have h3:=congrArg Complex.re h01
  have h2:=congrArg Complex.im h01
  simp at h0 h1 h2 h3
  fin_cases μ <;> linarith

/-- Use the existing exact coefficient receiver on the actual
physical intertwiners, not an arbitrary t basis. The original
A/P complete marked flux identity remains the hypothesis. -/
theorem actualOriginalCurrentFluxTrace
    (a m r V:ℝ)(ha:a≠0)(Θ:Fin 4→Fin 4→ℝ)
    (hflux:∀μ:Fin 4,
      (∑ν:Fin 4,(a*Θ μ ν) • originalFluxSpinMatrix ν)=
         (-r*m*V) • originalFluxSpinMatrix μ):
    (∀μ ν:Fin 4,Θ μ ν=if μ=ν then r*(-m/a)*V else 0)∧
      (∑μ:Fin 4,Θ μ μ)=4*r*(-m/a)*V:=
  XuGap.NativeSchwartz.originalU05CurrentFluxTrace851
    originalFluxSpinMatrix originalFluxSpinMatrix_independent a m r V ha Θ hflux

/-- Physical time is axis 3 in zero-based native coordinates.
The old reflection spin factor is Cγ_4; restricted to plus/minus
it is the same real matrix as t^4 in this convention. -/
def originalCurrentReflectionSpin:Matrix (Fin 2)(Fin 2) ℂ:=
  fun a b=>(chargeSpin*gammaSpin (3:Fin 4))
    (originalPlusIndex a) (originalMinusIndex b)

theorem originalCurrentReflectionSpin_literal:
    originalCurrentReflectionSpin=!![0,-1;1,0]:=by
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [originalCurrentReflectionSpin,originalPlusIndex,originalMinusIndex,
      chargeSpin_literal,gammaSpin,Matrix.mul_apply,Fin.sum_univ_four]

/-- Exact spin contraction of the conserved-current flux:
the energy sign uses the negative outward flux, hence −2m,
not an arbitrary trace convention or an extra spin multiplicity. -/
theorem originalCurrentReflectionFluxSpin (μ:Fin 4):
    (∑a:Fin 2,∑b:Fin 2,originalCurrentReflectionSpin a b*
       originalFluxSpinMatrix μ a b)=if μ=3 then 2 else 0:=by
  fin_cases μ <;>
    norm_num [Fin.sum_univ_two,originalCurrentReflectionSpin_literal,
      originalFluxSpinMatrix_literal]

end XuGap.ActualMicroscopicRowsU01
#print axioms XuGap.ActualMicroscopicRowsU01.actualOriginalCurrentFluxTrace
