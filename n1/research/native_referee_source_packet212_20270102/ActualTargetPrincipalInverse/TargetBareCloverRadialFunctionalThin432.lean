import TargetBareCloverRadialReaderThin432
import Mathlib.Analysis.Complex.RealDeriv

/-! A genuine radial coefficient functional on the entire original bare
polynomial algebra. No topology on the infinite exterior algebra is
assumed. Every bare polynomial along the radial test is a finite sum of
smooth scalar functions times fixed exterior vectors, by actual adjoin
induction. Thus the derivative of its first exterior coefficient is a
complex-linear functional, not an arbitrary totalized deriv. -/
namespace TargetBareClover
open TargetReconstruction Paper
open TargetReconstruction.BareTurned
open scoped Classical
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000

structure RadialScalarRoster (i j : Fin 4) (F : Links → Gluinos) where
  I : Type
  finite : Fintype I
  v : I → Gluinos
  c : I → ℝ → ℂ
  diff : ∀ a, Differentiable ℝ (c a)
  readEq : letI := finite; ∀ t : ℝ, F (radialLinks i j t) = ∑ a:I, c a t • v a

theorem radialEntryDiff (i j : Fin 4) (e : Point × Fin 4) (a b : Fin 2) :
    Differentiable ℝ (fun t => ((radialLinks i j t e).val a b)) := by
  fin_cases a <;> fin_cases b <;> simp [radialLinks,radialPhase] <;> fun_prop

def radialRosterOne (i j : Fin 4) (F : Links → Gluinos) (v : Gluinos)
    (c : ℝ → ℂ) (hc : Differentiable ℝ c)
    (he : ∀ t, F (radialLinks i j t) = c t • v) :
    RadialScalarRoster i j F where
  I := Unit
  finite := inferInstance
  v := fun _ => v
  c := fun _ => c
  diff := fun _ => hc
  readEq := by intro t; simpa using he t

def radialRosterAdd {i j : Fin 4} {F G : Links → Gluinos}
    (A : RadialScalarRoster i j F) (B : RadialScalarRoster i j G) :
    RadialScalarRoster i j (F+G) := by
  letI := A.finite
  letI := B.finite
  refine ⟨A.I ⊕ B.I,inferInstance,Sum.elim A.v B.v,Sum.elim A.c B.c,?_,?_⟩
  · intro a; cases a with | inl a => exact A.diff a | inr a => exact B.diff a
  · intro t
    change F (radialLinks i j t)+G (radialLinks i j t)=_
    rw [A.readEq t,B.readEq t,Fintype.sum_sum_type] <;> rfl

def radialRosterMul {i j : Fin 4} {F G : Links → Gluinos}
    (A : RadialScalarRoster i j F) (B : RadialScalarRoster i j G) :
    RadialScalarRoster i j (F*G) := by
  letI := A.finite
  letI := B.finite
  refine ⟨A.I × B.I,inferInstance,fun a => A.v a.1 * B.v a.2,
    fun a t => A.c a.1 t * B.c a.2 t,?_,?_⟩
  · intro a; exact (A.diff a.1).mul (B.diff a.2)
  · intro t
    change F (radialLinks i j t)*G (radialLinks i j t)=_
    rw [A.readEq t,B.readEq t,Fintype.sum_prod_type,Finset.sum_mul]
    simp_rw [Finset.mul_sum,smul_mul_smul_comm]

theorem radialBareRoster (i j : Fin 4) (f : Bare) :
    Nonempty (RadialScalarRoster i j f.val) := by
  have hf : f.val ∈ Algebra.adjoin ℂ letters := f.property
  refine Algebra.adjoin_induction
    (p:=fun x _=>Nonempty (RadialScalarRoster i j x)) ?_ ?_ ?_ ?_ hf
  · intro x hx
    rcases hx with ⟨e,rfl⟩ | ⟨q,rfl⟩
    · exact ⟨radialRosterOne i j _ 1 (fun t => ((radialLinks i j t e.1).val e.2.1 e.2.2))
        (radialEntryDiff i j e.1 e.2.1 e.2.2)
        (fun t => by simp [Algebra.smul_def])⟩
    · exact ⟨radialRosterOne i j _ (bareGluino q) (fun _=>1) (differentiable_const 1)
        (by intro t; simp)⟩
  · intro r
    exact ⟨radialRosterOne i j _ 1 (fun _=>r) (differentiable_const r)
      (by intro t; simp [Algebra.smul_def])⟩
  · intro x y hx hy ha hb
    exact ⟨radialRosterAdd ha.some hb.some⟩
  · intro x y hx hy ha hb
    exact ⟨radialRosterMul ha.some hb.some⟩

theorem radialBareLinearDiff (i j : Fin 4) (f : Bare) (p : Gluinos →ₗ[ℂ] ℂ) :
    Differentiable ℝ (fun t => p (evaluate (radialLinks i j t) f)) := by
  let A := (radialBareRoster i j f).some
  letI := A.finite
  have he : (fun t => p (evaluate (radialLinks i j t) f)) =
      (fun t => ∑ a:A.I, A.c a t * p (A.v a)) := by
    funext t
    change p (f.val (radialLinks i j t))=_
    rw [A.readEq t]
    simp [map_sum,map_smul,smul_eq_mul]
  rw [he]
  apply Differentiable.fun_sum
  intro a _
  exact (A.diff a).mul (differentiable_const _)

def radialStrengthFunctional (i j α : Fin 4) : Bare →ₗ[ℂ] ℂ where
  toFun f := deriv (fun t : ℝ => first α 2 (evaluate (radialLinks i j t) f)) 0
  map_add' f g := by
    have hf : DifferentiableAt ℝ (fun t : ℝ => first α 2 (evaluate (radialLinks i j t) f)) 0 :=
      (radialBareLinearDiff i j f (first α 2)).differentiableAt
    have hg : DifferentiableAt ℝ (fun t : ℝ => first α 2 (evaluate (radialLinks i j t) g)) 0 :=
      (radialBareLinearDiff i j g (first α 2)).differentiableAt
    change deriv (fun t:ℝ=>first α 2 (evaluate (radialLinks i j t) (f+g))) 0 = _
    have he:(fun t:ℝ=>first α 2 (evaluate (radialLinks i j t) (f+g)))=
      (fun t:ℝ=>first α 2 (evaluate (radialLinks i j t) f))+
      (fun t:ℝ=>first α 2 (evaluate (radialLinks i j t) g)):=by
        funext t; simp only [map_add,Pi.add_apply]
    rw [he]
    exact (hf.hasDerivAt.add hg.hasDerivAt).deriv
  map_smul' c f := by
    have hf : DifferentiableAt ℝ (fun t : ℝ => first α 2 (evaluate (radialLinks i j t) f)) 0 :=
      (radialBareLinearDiff i j f (first α 2)).differentiableAt
    change deriv (fun t:ℝ=>first α 2 (evaluate (radialLinks i j t) (c • f))) 0 = _
    have he:(fun t:ℝ=>first α 2 (evaluate (radialLinks i j t) (c • f)))=
      c • (fun t:ℝ=>first α 2 (evaluate (radialLinks i j t) f)):=by
        funext t; simp only [map_smul,Pi.smul_apply]
    rw [he]
    exact (hf.hasDerivAt.const_smul c).deriv

def actualRadialFunctional (l : Field) : Bare →ₗ[ℂ] ℂ :=
  match l with
  | .bilinear b => radialBilinearFunctional b
  | .strength i j α => radialStrengthFunctional i j α

theorem actualRadialFunctional_reference (u : Field → ℂ) (l : TargetLabelMotion.Index) :
    actualRadialFunctional l.val (reference u) = TargetLabelMotion.reduce u l := by
  cases h:l.val with
  | bilinear b=>simpa only [actualRadialFunctional,radialRead,h] using radialReadReference u l
  | strength i j α=>
    change deriv (fun t:ℝ=>first α 2 (evaluate (radialLinks i j t) (reference u))) 0 = _
    simpa only [radialRead,h] using radialReadReference u l

end
end TargetBareClover

#print axioms TargetBareClover.radialBareLinearDiff
#print axioms TargetBareClover.radialStrengthFunctional
#print axioms TargetBareClover.actualRadialFunctional_reference
