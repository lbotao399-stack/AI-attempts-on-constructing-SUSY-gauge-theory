import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Algebra.Basic

/-!
# Functions with a finite expansion in constant words

The free algebra needs no choice of topology. Coefficients are
continuous functions on the original compact link space.
-/

noncomputable section
namespace XuGap.CommonOS

variable {X A : Type} [TopologicalSpace X] [Ring A] [Algebra ℂ A]

inductive Expansion : (X → A) → Prop
  | piece (f : X → ℂ) (hf : Continuous f) (v : A) : Expansion (fun x => f x • v)
  | plus {f g : X → A} (hf : Expansion f) (hg : Expansion g) : Expansion (fun x => f x + g x)

theorem Expansion.const (v : A) : Expansion (fun _ : X => v) := by
  simpa only [one_smul] using Expansion.piece (fun _ : X => (1:ℂ)) continuous_const v

theorem Expansion.times {f g : X → A} (hf : Expansion f) (hg : Expansion g) :
    Expansion (fun x => f x * g x) := by
  induction hf with
  | piece a ha v =>
    induction hg with
    | piece b hb w =>
      simp only [smul_mul_assoc,mul_smul_comm,smul_smul]
      exact Expansion.piece _ (hb.mul ha) (v*w)
    | plus _ _ ih jh =>
      simp only [mul_add]
      exact Expansion.plus ih jh
  | plus _ _ ih jh =>
    simp only [add_mul]
    exact Expansion.plus ih jh

theorem Expansion.scale {f : X → A} (hf : Expansion f) (c : ℂ) :
    Expansion (fun x => c • f x) := by
  simp only [Algebra.smul_def]
  exact (Expansion.const _).times hf

theorem Expansion.minus {f g : X → A} (hf : Expansion f) (hg : Expansion g) :
    Expansion (fun x => f x - g x) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using hf.plus (hg.scale (-1))

theorem Expansion.sum {I : Type*} (s : Finset I) (f : I → X → A)
    (h : ∀ i, Expansion (f i)) : Expansion (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Expansion.const _
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).plus ih

theorem Expansion.prod {k : ℕ} (f : Fin k → X → A) (h : ∀ i, Expansion (f i)) :
    Expansion (fun x => (List.ofFn fun i => f i x).prod) := by
  induction k with
  | zero =>
    simp only [List.ofFn_zero,List.prod_nil]
    exact Expansion.const _
  | succ k ih =>
    simp only [List.ofFn_succ,List.prod_cons]
    exact (h 0).times (ih (fun i => f i.succ) (fun i => h i.succ))

theorem Expansion.read {T : X → A →ₗ[ℂ] ℂ} (h : ∀ v, Continuous (fun x => T x v))
    {f : X → A} (hf : Expansion f) : Continuous (fun x => T x (f x)) := by
  induction hf with
  | piece a ha v =>
    simp only [map_smul]
    exact ha.smul (h v)
  | plus _ _ ih jh =>
    simp only [map_add]
    exact ih.add jh

#print axioms XuGap.CommonOS.Expansion
#print axioms XuGap.CommonOS.Expansion.const
#print axioms XuGap.CommonOS.Expansion.times
#print axioms XuGap.CommonOS.Expansion.scale
#print axioms XuGap.CommonOS.Expansion.minus
#print axioms XuGap.CommonOS.Expansion.sum
#print axioms XuGap.CommonOS.Expansion.prod
#print axioms XuGap.CommonOS.Expansion.read

end XuGap.CommonOS
