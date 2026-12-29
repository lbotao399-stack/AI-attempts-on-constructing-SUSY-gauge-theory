import OddShell.PairLift
import XuGap.AxialTransform

/-! A real Lorentz shear continues to an independent dotted shear at the imaginary parameter i. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 1800000
set_option maxRecDepth 5400

open scoped Classical

def spinShear (b : Bool) (w : ℂ) : Module.End ℂ WeylPair where
  toFun v := if b then ![v 0 + w*v 1,v 1] else ![v 0,v 1 + w*v 0]
  map_add' x y := by ext i; cases b <;> fin_cases i <;> simp <;> ring
  map_smul' c x := by ext i; cases b <;> fin_cases i <;> simp <;> ring

theorem spinShear.proper (b : Bool) (w : ℂ) : unitSpin (spinShear b w) := by
  cases b <;> simp [unitSpin,spinShear,spinUnit,Pi.single_apply]

theorem spinShear.conjugate (b : Bool) (w : ℂ) :
    dottedMap (spinShear b w) = spinShear b (conj w) := by
  ext x i
  cases b <;> fin_cases i <;> simp [spinShear,dottedMap]

theorem spinShear.poly (b : Bool) (f : ℂ → ℂ) (hf : linePolynomial f)
    (v : WeylPair) (i : Fin 2) : linePolynomial fun z => spinShear b (f z) v i := by
  cases b <;> fin_cases i <;> simp only [spinShear,LinearMap.coe_mk,AddHom.coe_mk,
    Bool.false_eq_true,if_true,if_false,Fin.zero_eta,Fin.mk_one,Matrix.cons_val_zero,
    Matrix.cons_val_one]
  · exact linePolynomial.constant _
  · exact (linePolynomial.constant _).add (hf.mul (linePolynomial.constant _))
  · exact (linePolynomial.constant _).add (hf.mul (linePolynomial.constant _))
  exact linePolynomial.constant _

theorem spinShear.path (b : Bool) (w : ℂ) :
    ∃ M N : ℂ → Module.End ℂ WeylPair,
      (∀ u i, linePolynomial (fun z => M z u i)) ∧
      (∀ u i, linePolynomial (fun z => N z u i)) ∧
      (∀ t : ℝ, unitSpin (M t) ∧ dottedMap (M t) = N t) ∧
      M Complex.I = 1 ∧ N Complex.I = spinShear b w := by
  let f (z : ℂ) := (conj w / 2) * (1 + Complex.I * z)
  let g (z : ℂ) := (w / 2) * (1 + -Complex.I * z)
  have pf : linePolynomial f := (linePolynomial.constant _).mul
    ((linePolynomial.constant _).add ((linePolynomial.constant _).mul linePolynomial.parameter))
  have pg : linePolynomial g := (linePolynomial.constant _).mul
    ((linePolynomial.constant _).add ((linePolynomial.constant _).mul linePolynomial.parameter))
  refine ⟨fun z => spinShear b (f z),fun z => spinShear b (g z),
    spinShear.poly b f pf,spinShear.poly b g pg,fun t => ⟨spinShear.proper _ _,?_⟩,?_,?_⟩
  · rw [spinShear.conjugate]
    simp [f,g,map_ofNat]
  · have e : f Complex.I = 0 := by simp [f]
    simp only [e]
    ext x i
    cases b <;> fin_cases i <;> simp [spinShear]
  have e : g Complex.I = w := by
    simp [g]
    ring
  simp only [e]

#print axioms XuGap.NativeSchwartz.spinShear
#print axioms XuGap.NativeSchwartz.spinShear.proper
#print axioms XuGap.NativeSchwartz.spinShear.conjugate
#print axioms XuGap.NativeSchwartz.spinShear.poly
#print axioms XuGap.NativeSchwartz.spinShear.path
end XuGap.NativeSchwartz
