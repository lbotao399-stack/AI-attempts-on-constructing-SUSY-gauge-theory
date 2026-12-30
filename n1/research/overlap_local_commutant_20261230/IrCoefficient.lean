import IrFields
import IrAdj
import IrDense
import IrOpposite
import MixAdj

/-!
# Reflect the translated field past the bounded operator only as a form
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
namespace LocalCommutant
variable {T : Theory} {ι : Type} {F : Filter ι} {X : ι → E4}

open SpacetimeMixing

theorem coefficient (s : SYM T) {B : T.H →L[ℂ] T.H} (h : Commutes T B)
    {A D : Module.End ℂ T.U.smooth} (p : A ∈ localPoly T) (e : IsAdj A D) (x : E4) :
    ⟪ContinuousLinearMap.adjoint B (T.Ω : T.H),T.U.trans x (A T.Ω : T.H)⟫_ℂ =
      ⟪(D T.Ω : T.H),T.U.trans (-x) (B T.Ω)⟫_ℂ := by
  have t := h _ (preserved s x p) _ (at_adj e x) _ (omega_mem T) _ (omega_mem T)
  rw [on_vacuum s,on_vacuum s] at t
  rw [ContinuousLinearMap.adjoint_inner_left,Move.inner_trans T.U (-x),neg_neg]
  exact t

theorem invariant : Invariance := by
  intro T s B h x
  apply poly_inner s
  intro A p
  obtain ⟨D,k,e⟩ := polynomial_adj s p
  have j := coefficient s h k e.symm
  have t := opposite T.U s.spectrum _ _ _ _ j (-x)
  rw [j,neg_neg] at t
  have r := j 0
  rw [neg_zero,Move.trans_zero,Move.trans_zero] at r
  exact t.trans r

theorem scalar_vacuum (s : SYM T) {B : T.H →L[ℂ] T.H} (h : Commutes T B) :
    ∃ c : ℂ, B T.Ω = c • (T.Ω : T.H) := by
  obtain ⟨c,p⟩ := Submodule.mem_span_singleton.mp (s.vacuum_unique _ (invariant s B h))
  exact ⟨c,p.symm⟩

#print axioms LocalCommutant.coefficient
#print axioms LocalCommutant.invariant
#print axioms LocalCommutant.scalar_vacuum
end LocalCommutant
