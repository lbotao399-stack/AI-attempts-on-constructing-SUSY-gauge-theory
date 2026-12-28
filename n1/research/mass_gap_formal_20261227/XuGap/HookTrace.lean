import XuGap.HookDerivative
import Mathlib.Tactic.Module

/-!
# Hook symmetry in signature +---

Identities in the real space of tests. The same algebra applies to
germs on the constant portions of the time step.
-/
noncomputable section
open Filter Topology Set
open scoped ContDiff ENat
namespace XuGap

def hookSign (i : HookIdx) : ℝ := if i = 0 then 1 else -1

def hookMetric (i j : HookIdx) : ℝ := if i = j then hookSign i else 0

theorem hookSign_sq (i : HookIdx) : hookSign i * hookSign i = 1 := by
  unfold hookSign
  split <;> norm_num

theorem hookMetric_comm (i j : HookIdx) : hookMetric i j = hookMetric j i := by
  by_cases h : i = j
  · rw [h]
  simp [hookMetric,h,Ne.symm h]

variable {M : Type*} [AddCommGroup M] [Module ℝ M]

theorem metric_collapse (j : HookIdx) (f : HookIdx → M) :
    (∑ i, hookSign i • hookMetric i j • f i) = f j := by
  simp [hookMetric,ite_smul,smul_ite,smul_smul,hookSign_sq]

theorem metric_dimension (v : M) :
    (∑ i, hookSign i • hookMetric i i • v) = (4 : ℝ) • v := by
  simp only [hookMetric,if_true,smul_smul,hookSign_sq,one_smul,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,HookIdx]
  module

structure TestDerivatives (M : Type*) [AddCommGroup M] [Module ℝ M] where
  d : HookIdx → M →ₗ[ℝ] M
  swap : ∀ i j f, d i (d j f) = d j (d i f)

def IsHook (t : HookIdx → HookIdx → HookIdx → M) : Prop :=
  (∀ i j k, t i j k = -t j i k) ∧
  (∀ i j k, t i j k + t j k i + t k i j = 0) ∧
  (∀ j, ∑ i, hookSign i • t i j i = 0)

variable (D : TestDerivatives M) (v : HookIdx → M)

def TestDerivatives.curl (i j : HookIdx) : M := D.d i (v j) - D.d j (v i)

def TestDerivatives.w (j : HookIdx) : M :=
  ∑ i, hookSign i • D.d i (D.curl v i j)

def TestDerivatives.C (i j k : HookIdx) : M :=
  (1/2 : ℝ) • ((3 : ℝ) • D.d k (D.curl v i j) -
    hookMetric i k • D.w v j + hookMetric j k • D.w v i)

theorem TestDerivatives.skew (i j : HookIdx) : D.curl v i j = -D.curl v j i := by
  simp [TestDerivatives.curl]

theorem TestDerivatives.closed (i j k : HookIdx) :
    D.d k (D.curl v i j) = D.d i (D.curl v k j) - D.d j (D.curl v k i) := by
  simp only [TestDerivatives.curl,map_sub]
  rw [D.swap k i,D.swap k j,D.swap i j]
  abel

theorem TestDerivatives.hook : IsHook (D.C v) := by
  refine ⟨?_,?_,?_⟩
  · intro i j k
    simp only [TestDerivatives.C]
    rw [D.skew v i j,map_neg]
    module
  · intro i j k
    simp only [TestDerivatives.C]
    rw [D.closed v i j k,D.skew v j k,map_neg,hookMetric_comm j i,
      hookMetric_comm k j,hookMetric_comm k i]
    module
  · intro j
    have e := metric_collapse j (D.w v)
    simp_rw [hookMetric_comm _ j] at e
    simp only [TestDerivatives.C,smul_comm (hookSign _) (1/2 : ℝ),
      smul_add (hookSign _),smul_sub (hookSign _),smul_comm (hookSign _) (3 : ℝ)]
    rw [← Finset.smul_sum,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      ← Finset.smul_sum,metric_dimension,e]
    change (1/2 : ℝ) • ((3 : ℝ) • D.w v j - (4 : ℝ) • D.w v j + D.w v j) = 0
    module

#print axioms XuGap.hookSign_sq
#print axioms XuGap.hookMetric_comm
#print axioms XuGap.metric_collapse
#print axioms XuGap.metric_dimension
#print axioms XuGap.TestDerivatives.skew
#print axioms XuGap.TestDerivatives.closed
#print axioms XuGap.TestDerivatives.hook

end XuGap
