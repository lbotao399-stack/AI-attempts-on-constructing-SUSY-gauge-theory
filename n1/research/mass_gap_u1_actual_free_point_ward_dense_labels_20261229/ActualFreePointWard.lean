import XuGap.PointMultiplet
import XuGap.ActualOperators8Catalogue
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
noncomputable section
open scoped ComplexConjugate
namespace XuGap
variable {H ι:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S:JointSpectrum H} (F:ContinuumFields S.resolution ι)
/-- Literal compact REAL profiles; FZ's formal adjoints are only at real smears. -/
abbrev OriginalRealCompactTest := {f:SpaceTest // HasCompactSupport (⇑f:Momentum→ℂ) ∧ ∀ x, conj (f x)=f x}
/-- Linear span of the original homogeneous physical labels with the indicated parity. -/
def actualFreePointSmear (f:OriginalRealCompactTest) (p:Bool) :
    (ι→₀ ℂ) →ₗ[ℂ] Module.End ℂ S.resolution.smooth :=
  Finsupp.linearCombination ℂ (fun i => if F.parity i=p then (F.smear i f.1).act else 0)
def actualFreePointQ (K:ActualOperators8Labels F) (a:Fin 2) :
    Module.End ℂ (ι→₀ ℂ) :=
  Finsupp.linearCombination ℂ (fun i => Finsupp.single (K.qLabel a i) descentPhase)
def actualFreePointBar (K:ActualOperators8Labels F) (a:Fin 2) :
    Module.End ℂ (ι→₀ ℂ) :=
  Finsupp.linearCombination ℂ (fun i => Finsupp.single (K.barLabel a i) descentPhase)
theorem actualFreePointSmear_Q (K:ActualOperators8Labels F) (f:OriginalRealCompactTest)
    (p:Bool) (a:Fin 2) (v:ι→₀ ℂ) :
    actualFreePointSmear F f p (actualFreePointQ F K a v)=
      F.susy.undotted a (!p) (actualFreePointSmear F f (!p) v) := by
  have h : (actualFreePointSmear F f p).comp (actualFreePointQ F K a) =
      (F.susy.undotted a (!p)).comp (actualFreePointSmear F f (!p)) := by
    apply Finsupp.lhom_ext
    intro i c
    have hv : F.susy.undotted a (F.parity i) (F.smear i f.1).act = descentPhase •
          (F.smear (K.qLabel a i) f.1).act := by
      rw [Superalgebra.undotted,rotatedAction,LinearMap.smul_apply]
      have he : gradedAction (F.susy.Q a) (F.parity i) (F.smear i f.1).act =
          gradedDiff (F.susy.Q a) (F.smear i f.1).act (F.parity i) := by
        cases F.parity i <;> rfl
      rw [he,K.qIdentity a i f.1 f.2.1]
    simp only [LinearMap.comp_apply,actualFreePointQ,actualFreePointSmear,
      Finsupp.linearCombination_single,map_smul,K.qParity,smul_smul]
    cases p <;> cases hp:F.parity i <;>
      simp only [hp,Bool.not_true,Bool.not_false,Bool.true_eq_false,Bool.false_eq_true,
        if_true,if_false,smul_zero,map_zero] at hv ⊢ <;>
      first | rfl | rw [hv,smul_smul]
  exact congrArg (fun A:(ι→₀ ℂ)→ₗ[ℂ] Module.End ℂ S.resolution.smooth => A v) h
theorem actualFreePointSmear_bar (K:ActualOperators8Labels F) (f:OriginalRealCompactTest)
    (p:Bool) (a:Fin 2) (v:ι→₀ ℂ) :
    actualFreePointSmear F f p (actualFreePointBar F K a v)=
      F.susy.dotted a (!p) (actualFreePointSmear F f (!p) v) := by
  have h : (actualFreePointSmear F f p).comp (actualFreePointBar F K a) =
      (F.susy.dotted a (!p)).comp (actualFreePointSmear F f (!p)) := by
    apply Finsupp.lhom_ext
    intro i c
    have hv : F.susy.dotted a (F.parity i) (F.smear i f.1).act = descentPhase •
          (F.smear (K.barLabel a i) f.1).act := by
      rw [Superalgebra.dotted,rotatedAction,LinearMap.smul_apply]
      have he : gradedAction (F.susy.bar a) (F.parity i) (F.smear i f.1).act =
          gradedDiff (F.susy.bar a) (F.smear i f.1).act (F.parity i) := by
        cases F.parity i <;> rfl
      rw [he,K.barIdentity a i f.1 f.2.1]
    simp only [LinearMap.comp_apply,actualFreePointBar,actualFreePointSmear,
      Finsupp.linearCombination_single,map_smul,K.barParity,smul_smul]
    cases p <;> cases hp:F.parity i <;>
      simp only [hp,Bool.not_true,Bool.not_false,Bool.true_eq_false,Bool.false_eq_true,
        if_true,if_false,smul_zero,map_zero] at hv ⊢ <;>
      first | rfl | rw [hv,smul_smul]
  exact congrArg (fun A:(ι→₀ ℂ)→ₗ[ℂ] Module.End ℂ S.resolution.smooth => A v) h
def actualFreePointDeriv (K:ActualOperators8Labels F) (i j:Fin 2) :
    Module.End ℂ (ι→₀ ℂ) :=
  (1/2:ℂ) • (actualFreePointBar F K j * actualFreePointQ F K i +
    actualFreePointQ F K i * actualFreePointBar F K j)
theorem actualFreePointSmear_deriv (K:ActualOperators8Labels F) (f:OriginalRealCompactTest)
    (p:Bool) (i j:Fin 2) (v:ι→₀ ℂ) :
    actualFreePointSmear F f p (actualFreePointDeriv F K i j v)=
      F.susy.deriv i j (actualFreePointSmear F f p v) := by
  simp only [actualFreePointDeriv,LinearMap.smul_apply,LinearMap.add_apply,
    Module.End.mul_apply,map_smul,map_add,actualFreePointSmear_bar,actualFreePointSmear_Q,Bool.not_not]
  rw [F.susy.descent_mixed,smul_smul,show (1/2:ℂ)*2=1 by norm_num,one_smul]
#print axioms XuGap.actualFreePointSmear_Q
#print axioms XuGap.actualFreePointSmear_bar
#print axioms XuGap.actualFreePointSmear_deriv
end XuGap
