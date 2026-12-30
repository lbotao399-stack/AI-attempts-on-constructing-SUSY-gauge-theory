import PlyCore

/-!
# Polynomial dependence of the spinor substitutions
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory GoT.WardLib.UnitaryMean LatticeGap LatticeDag LatticeDag.RingSplit Module
namespace FrameRotation

open LatticeDag.RingSplit.FreeModel Recon.Free

theorem entry_left (i j : Fin 2) : Pol fun g => (g.1⁻¹).1 i j := by
  have h : Pol fun g => g.1.1 i j :=
    ⟨.X (true,i,j),fun g => by rw [MvPolynomial.eval_X];rfl⟩
  exact h.inv

theorem entry_right (i j : Fin 2) : Pol fun g => (g.2⁻¹).1 i j := by
  have h : Pol fun g => g.2.1 i j :=
    ⟨.X (false,i,j),fun g => by rw [MvPolynomial.eval_X];rfl⟩
  exact h.inv

theorem variable_family (i : Fin 2 ⊕ Fin 2) :
    (fun g => rS g (MvPolynomial.X i)) ∈ families Spin := by
  rcases i with i | i
  · change (fun g => rS g (μ i)) ∈ _
    have h := (families Spin).sum_mem (t := Finset.univ)
      (fun j _ => pure_family (entry_left i j) (μ j))
    simpa only [rS_μ,Finset.sum_apply] using h
  · change (fun g => rS g (μb i)) ∈ _
    have h := (families Spin).sum_mem (t := Finset.univ)
      (fun j _ => pure_family (entry_right i j) (μb j))
    simpa only [rS_μb,Finset.sum_apply] using h

theorem spin_family (p : Spin) : (fun g => rS g p) ∈ families Spin := by
  induction p using MvPolynomial.induction_on with
  | C z =>
    change (fun g => rS g (algebraMap ℂ Spin z)) ∈ _
    simp only [AlgHom.commutes]
    exact const_family _
  | add p q a b =>
    simp only [map_add]
    exact add_mem a b
  | mul_X p i a =>
    simp only [map_mul]
    exact times_family a (variable_family i)

#print axioms FrameRotation.entry_left
#print axioms FrameRotation.entry_right
#print axioms FrameRotation.variable_family
#print axioms FrameRotation.spin_family
end FrameRotation
