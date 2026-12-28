import D4Bridge.ChartAlgebra

/-! The denominators clearing a fixed function form an ideal. Each admissible pivot lies in its radical. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate Classical
variable {X : Type} (R : Subalgebra ℂ (X → ℂ))

def denominatorIdeal (f : X → ℂ) : Ideal R where
  carrier := {h | (h:X → ℂ) * f ∈ R}
  zero_mem' := by
    change (0 : X → ℂ) * f ∈ R
    simpa using R.zero_mem
  add_mem' := by
    intro a b ha hb
    change ((a:X → ℂ) + b) * f ∈ R
    rw [add_mul]
    exact R.add_mem ha hb
  smul_mem' := by
    intro a b hb
    change ((a:X → ℂ) * b) * f ∈ R
    rw [mul_assoc]
    exact R.mul_mem a.property hb

theorem radical_clear (h : R) (f : X → ℂ) :
    h ∈ (denominatorIdeal R f).radical ↔ clearAt R h f := by
  change (∃ n : ℕ, ((h^n : R) : X → ℂ) * f ∈ R) ↔ _
  simp only [Subalgebra.coe_pow,clearAt]

theorem combine_pivots {h k f : X → ℂ} (hh : h ∈ R) (hk : k ∈ R)
    (e : clearAt R h f) (d : clearAt R k f) : clearAt R (h+k) f := by
  apply (radical_clear R (⟨h,hh⟩ + ⟨k,hk⟩ : R) f).mp
  exact (denominatorIdeal R f).radical.add_mem
    ((radical_clear R ⟨h,hh⟩ f).mpr e) ((radical_clear R ⟨k,hk⟩ f).mpr d)

theorem pivot_factor {h f a : X → ℂ} (ha : a ∈ R) (e : clearAt R h f) :
    clearAt R (a*h) f := by
  obtain ⟨n,d⟩ := e
  exact ⟨n,by rw [mul_pow,mul_assoc]; exact R.mul_mem (R.pow_mem ha _) d⟩

theorem pivot_unity {f : X → ℂ} (e : clearAt R 1 f) : f ∈ R := by
  obtain ⟨n,d⟩ := e
  simpa using d

#print axioms XuGap.NativeSchwartz.denominatorIdeal
#print axioms XuGap.NativeSchwartz.radical_clear
#print axioms XuGap.NativeSchwartz.combine_pivots
#print axioms XuGap.NativeSchwartz.pivot_factor
#print axioms XuGap.NativeSchwartz.pivot_unity
end XuGap.NativeSchwartz
