import D4Bridge.ShearTruncation

/-! Finite sums of field-valued monomials in one complex coordinate and its conjugate. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate Classical
variable {V : Type} [AddCommGroup V] [Module ℂ V]

def shearSeries (V : Type) [AddCommGroup V] [Module ℂ V] : Submodule ℂ (ℂ → V) where
  carrier := {f | ∃ (I : Type) (_ : Fintype I) (p q : I → ℕ) (v : I → V),
    ∀ z : ℂ, f z = ∑ i, (z^(p i) * (conj z)^(q i)) • v i}
  zero_mem' := ⟨Unit,inferInstance,fun _ => 0,fun _ => 0,fun _ => 0,fun z => by simp⟩
  add_mem' := by
    rintro f g ⟨I,i,p,q,u,e⟩ ⟨J,j,a,b,v,h⟩
    refine ⟨I ⊕ J,inferInstance,Sum.elim p a,Sum.elim q b,Sum.elim u v,fun z => ?_⟩
    simp [Fintype.sum_sum_type,e,h]
  smul_mem' := by
    rintro c f ⟨I,i,p,q,u,e⟩
    refine ⟨I,i,p,q,fun j => c • u j,fun z => ?_⟩
    rw [Pi.smul_apply,e,Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _

theorem series_constant (v : V) : (fun _ : ℂ => v) ∈ shearSeries V :=
  ⟨Unit,inferInstance,fun _ => 0,fun _ => 0,fun _ => v,fun z => by simp⟩

theorem series_shift {f : ℂ → V} (h : f ∈ shearSeries V) (a b : ℕ) :
    (fun z => (z^a * (conj z)^b) • f z) ∈ shearSeries V := by
  obtain ⟨I,i,p,q,u,e⟩ := h
  refine ⟨I,i,fun j => a+p j,fun j => b+q j,u,fun z => ?_⟩
  dsimp only
  rw [e,Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul,pow_add,pow_add,mul_mul_mul_comm]

theorem series_terms {f : ℂ → V} (h : f ∈ shearSeries V) :
    ∃ (n : ℕ) (p q : Fin n → ℕ) (v : Fin n → V), ∀ z,
      f z = ∑ i, (z^(p i) * (conj z)^(q i)) • v i := by
  obtain ⟨I,i,p,q,u,e⟩ := h
  let E := (Fintype.equivFin I).symm
  exact ⟨_,p ∘ E,q ∘ E,u ∘ E,fun z => (e z).trans (E.sum_comp
    (fun j => (z^(p j) * (conj z)^(q j)) • u j)).symm⟩

#print axioms XuGap.NativeSchwartz.shearSeries
#print axioms XuGap.NativeSchwartz.series_constant
#print axioms XuGap.NativeSchwartz.series_shift
#print axioms XuGap.NativeSchwartz.series_terms
end XuGap.NativeSchwartz
