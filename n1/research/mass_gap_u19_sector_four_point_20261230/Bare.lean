import SectorFourth.Projectors

/-! Identify the projected pair with Xi.plusRaw in the quotient by classical zeros. -/
noncomputable section
namespace SectorFourth
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory GoT GoT.Theory LatticeGap
open scoped InnerProductSpace ComplexConjugate
variable {T : Theory} {D : Decomposition T}
open XuGap.ActualFiniteSU2OverlapU01
open scoped Matrix

def bareForm (p : Bool) : Raw :=
  (1/2:ℂ) • ∑ a, ∑ b, chiralForm p a b • singletRaw a b

theorem bare_form_mem (p : Bool) : bareForm p ∈ polyDim 6 :=
  Submodule.smul_mem _ _ (Submodule.sum_mem _ fun a _ =>
    Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (singletRaw_mem a b))

theorem bare_label (p : Bool) :
    classicalZero.mkQ (bareForm p) = (sourceMass p).val := by
  rw [← chiral_contraction p]
  simp [bareForm,contraction,singlet]

theorem bare_plus : bareForm true = LatticeGap.Xi.plusRaw := by
  simp only [bareForm, LatticeGap.Xi.plusRaw,chiralForm,if_true,singletRaw,
    word,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    Finset.smul_sum]

theorem plus_label : classicalZero.mkQ LatticeGap.Xi.plusRaw = (sourceMass true).val := by
  rw [← bare_plus,bare_label]

#print axioms SectorFourth.bareForm
#print axioms SectorFourth.bare_form_mem
#print axioms SectorFourth.bare_label
#print axioms SectorFourth.bare_plus
#print axioms SectorFourth.plus_label

end SectorFourth
end
