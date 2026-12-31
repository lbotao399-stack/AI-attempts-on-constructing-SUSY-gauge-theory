import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Range
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Order.CompactlyGenerated.Basic
namespace OriginalQuarter
open scoped DirectSum BigOperators
noncomputable section
variable {L : Type*} [AddCommGroup L] [Module ℂ L]

/-- A genuinely exhaustive increasing algebraic filtration is the internal
direct sum of its chosen disjoint successive increments. This applies
to the physical quotient plus the independently parity-lifted null
increments, and not to a completed Hilbert direct sum. -/
theorem nested_increments_internal (A B : ℕ→Submodule ℂ L)
    (h0 : B 0=A 0) (hs : ∀n,A (n+1)=A n ⊔ B (n+1))
    (hd : ∀n,Disjoint (A n) (B (n+1)))
    (ht : (⨆n,A n)=⊤) :
    DirectSum.IsInternal B := by
  classical
  have ha : ∀n,(Finset.range (n+1)).sup B=A n := by
    intro n
    induction n with
    | zero => simpa using h0
    | succ n ih =>
      rw [Finset.range_add_one,Finset.sup_insert,ih,sup_comm,←hs]
  have hb : ∀n,(Finset.range (n+1)).SupIndep B := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.range_add_one]
      apply ih.insert
      rw [ha]
      exact (hd n).symm
  have hind : iSupIndep B := by
    rw [iSupIndep_iff_supIndep]
    intro s
    apply (hb (s.sup id)).subset
    intro i hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f:=id) hi))
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hind
  apply top_unique
  rw [←ht]
  apply iSup_le
  intro n
  rw [←ha]
  exact Finset.sup_le (fun i _=>le_iSup B i)

/-- Actual support equality for the canonical algebraic coordinate map,
so the rot_dim hypothesis follows from the genuinely chosen increments. -/
theorem nested_increments_coordinates (A B : ℕ→Submodule ℂ L)
    (h0 : B 0=A 0) (hs : ∀n,A (n+1)=A n ⊔ B (n+1))
    (hd : ∀n,Disjoint (A n) (B (n+1))) (ht : (⨆n,A n)=⊤) :
    ∃e : L≃ₗ[ℂ] (⨁i,B i),∀n x,x∈A n ↔ ∀i,n<i→e x i=0 := by
  classical
  let h := nested_increments_internal A B h0 hs hd ht
  let e := (LinearEquiv.ofBijective (DirectSum.coeLinearMap B) h).symm
  refine ⟨e,?_⟩
  have ha : ∀n,(Finset.range (n+1)).sup B=A n := by
    intro n
    induction n with
    | zero => simpa using h0
    | succ n ih =>
      rw [Finset.range_add_one,Finset.sup_insert,ih,sup_comm,←hs]
  intro n x
  constructor
  · intro hx i hi
    let P : L→ₗ[ℂ] B i := (DirectSum.component ℂ ℕ (fun i=>B i) i).comp e.toLinearMap
    have hle : A n≤LinearMap.ker P := by
      rw [←ha]
      apply Finset.sup_le
      intro j hj y hy
      have hji : j≠i := by
        have hh := Finset.mem_range.mp hj
        omega
      change e y i=0
      exact h.ofBijective_coeLinearMap_of_mem_ne hji hy
    exact hle hx
  · intro hx
    have hsum : (∑i∈(e x).support, DirectSum.lof ℂ ℕ (fun i=>B i) i (e x i))=e x := by
      simp only [DirectSum.lof_eq_of]
      exact DirectSum.sum_support_of (e x)
    have hp : x=∑i∈(e x).support,((e x i : B i):L) := by
      have hsum' := congrArg (DirectSum.coeLinearMap B) hsum
      simp only [map_sum,DirectSum.coeLinearMap_lof] at hsum'
      exact (hsum'.trans (LinearEquiv.symm_apply_apply e x)).symm
    rw [hp]
    apply Submodule.sum_mem
    intro i hi
    have hin : i<n+1 := by
      by_contra H
      have hz := hx i (by omega)
      exact DFinsupp.mem_support_iff.mp hi hz
    have hb : B i≤A n := by
      rw [←ha]
      exact Finset.le_sup (Finset.mem_range.mpr hin)
    exact hb (e x i).property

#print axioms nested_increments_internal
#print axioms nested_increments_coordinates
end
end OriginalQuarter
