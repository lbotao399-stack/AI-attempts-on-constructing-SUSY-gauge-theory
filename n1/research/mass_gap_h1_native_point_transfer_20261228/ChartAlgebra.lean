import D4Bridge.ThreeTransforms

/-! Allow a power of one pivot to clear denominators. Products and sums are identities of functions, including at a vanishing pivot. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate Classical
variable {X : Type} (R : Subalgebra ℂ (X → ℂ))

def clearAt (h f : X → ℂ) : Prop :=
  ∃ n : ℕ, h^n * f ∈ R

theorem clear_plain {f : X → ℂ} (hf : f ∈ R) (h : X → ℂ) : clearAt R h f :=
  ⟨0,by simpa using hf⟩

theorem clear_times {h f g : X → ℂ} (hf : clearAt R h f) (hg : clearAt R h g) :
    clearAt R h (f*g) := by
  obtain ⟨m,e⟩ := hf
  obtain ⟨n,d⟩ := hg
  exact ⟨m+n,by rw [pow_add,mul_mul_mul_comm]; exact R.mul_mem e d⟩

theorem clear_plus {h f g : X → ℂ} (hh : h ∈ R)
    (hf : clearAt R h f) (hg : clearAt R h g) : clearAt R h (f+g) := by
  obtain ⟨m,e⟩ := hf
  obtain ⟨n,d⟩ := hg
  refine ⟨m+n,?_⟩
  rw [mul_add,pow_add]
  apply R.add_mem
  · rw [mul_comm (h^m),mul_assoc]
    exact R.mul_mem (R.pow_mem hh _) e
  · rw [mul_assoc]
    exact R.mul_mem (R.pow_mem hh _) d

def pivotAlgebra (h : X → ℂ) (hh : h ∈ R) : Subalgebra ℂ (X → ℂ) where
  carrier := {f | clearAt R h f}
  mul_mem' := clear_times R
  add_mem' := clear_plus R hh
  one_mem' := clear_plain R R.one_mem _
  zero_mem' := clear_plain R R.zero_mem _
  algebraMap_mem' c := clear_plain R (R.algebraMap_mem c) _

theorem pivot_inclusion (h : X → ℂ) (hh : h ∈ R) : R ≤ pivotAlgebra R h hh :=
  fun _ e => clear_plain R e _

theorem clear_agree {h f g : X → ℂ} (hh : h ∈ R) (hg : g ∈ pivotAlgebra R h hh)
    (he : ∀ x, h x ≠ 0 → f x = g x) : clearAt R h f := by
  have e : h * f = h * g := by
    funext x
    by_cases k : h x = 0
    · simp [k]
    simp only [Pi.mul_apply,he x k]
  obtain ⟨n,hn⟩ := hg
  refine ⟨n+1,?_⟩
  rw [pow_succ,mul_assoc,e,← mul_assoc,mul_comm (h^n),mul_assoc]
  exact R.mul_mem hh hn

#print axioms XuGap.NativeSchwartz.clearAt
#print axioms XuGap.NativeSchwartz.clear_plain
#print axioms XuGap.NativeSchwartz.clear_times
#print axioms XuGap.NativeSchwartz.clear_plus
#print axioms XuGap.NativeSchwartz.pivotAlgebra
#print axioms XuGap.NativeSchwartz.pivot_inclusion
#print axioms XuGap.NativeSchwartz.clear_agree
end XuGap.NativeSchwartz
