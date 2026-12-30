import HaOrient

/-!
# Right action on raw words and equivariance of the two helicity symbols
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel SourcedLimits Module
namespace LinearJets

open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualU1AdjointAlgebraU01
open LatticeDag.Symmetry

theorem turn_product (u v : SU2) : (turn v).comp (turn u) = turn (u * v) := by
  apply FreeAlgebra.hom_ext
  funext p
  simp only [Function.comp_apply,AlgHom.comp_apply,turn_ι,map_sum,map_smul,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [← Finset.sum_smul]
  have e := congrArg (fun A : Mat3 => A p.2 b) (adjoint_mul u v)
  exact congrArg (fun z : ℂ => z • FreeAlgebra.ι ℂ (p.1,b))
    (show ∑ c, (adjColor u p.2 c : ℂ) * (adjColor v c b : ℂ) = ↑(adjColor (u*v) p.2 b)
      by simpa [adMatrix,Matrix.mul_apply] using e.symm)

def byColour (u : SU2) : Lett →ₗ[ℂ] Lett :=
  LinearMap.pi fun c => ∑ a, (adjColor u a c : ℂ) • LinearMap.proj a

theorem acted (u : SU2) (a : Fin 3) (w : Weyl) :
    byColour u (embedColour a w) = ∑ b, (adjColor u a b : ℂ) • embedColour b w := by
  funext c
  simp [byColour,embedColour,LinearMap.sum_apply,Finset.sum_apply,Pi.single_apply,ite_smul,
    smul_ite,eq_comm]

theorem factor_action (u : SU2) (p : Factor) :
    colour (adjointReal u).transpose (onFactor p) =
      ∑ b, (adjColor u p.2 b : ℂ) • onFactor (p.1,b) := by
  change sub (byColour u) (byColour u) (onFactor p) = _
  rcases p with ⟨(⟨ds,ρ,σ⟩|⟨ds,α⟩),a⟩ <;>
    simp only [onFactor,sub,lift_ev,lift_od,LinearMap.comp_apply,acted,map_sum,map_smul]

theorem symbol_rotation (u : SU2) :
    symbol.comp (turn u) = (colour (adjointReal u).transpose).comp symbol := by
  apply FreeAlgebra.hom_ext
  funext p
  simp only [Function.comp_apply,AlgHom.comp_apply,turn_ι,map_sum,map_smul,symbol,
    FreeAlgebra.lift_ι_apply,factor_action]

theorem fixed_symbol (u : SU2) {n : ℕ} {P : Raw} (h : symbol P ∈ Low n) :
    symbol (turn u P) = symbol P := by
  rw [← AlgHom.comp_apply,symbol_rotation,AlgHom.comp_apply]
  exact (Submodule.mem_iInf _).mp h.2 ⟨_,proper u⟩

#print axioms LinearJets.turn_product
#print axioms LinearJets.byColour
#print axioms LinearJets.acted
#print axioms LinearJets.factor_action
#print axioms LinearJets.symbol_rotation
#print axioms LinearJets.fixed_symbol
end LinearJets
