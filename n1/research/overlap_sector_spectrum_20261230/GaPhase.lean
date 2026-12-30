import GaSource
import VaEnd

/-!
# Integer charges, their reflection and the fourth root of unity
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace SectorSymmetry
variable {T : Theory}

variable {M : Submodule ℂ T.L} {ι : Type} {V : ι → T.L} {k : ι → ℤ}
    {γ : Module.End ℂ T.L}

theorem conjugate_phase (m : ℤ) : conj (Complex.I ^ m) = Complex.I ^ (-m) := by
  rw [map_zpow₀,Complex.conj_I,← Complex.inv_I,inv_zpow,zpow_neg]

theorem phase_four (m : ℤ) : (Complex.I ^ m) ^ 4 = 1 := by
  rw [← zpow_natCast,← zpow_mul,mul_comm,zpow_mul,zpow_natCast,Complex.I_pow_four,one_zpow]

theorem weight (r : Charges T M V k γ) {m : ℤ} {X : T.L}
    (h : X ∈ Submodule.span ℂ {Y | ∃ j, k j = m ∧ Y = V j}) :
    X ∈ M ∧ γ X = Complex.I ^ m • X := by
  induction h using Submodule.span_induction with
  | mem X e =>
    obtain ⟨j,u,rfl⟩ := e
    rw [r.span,← u]
    exact ⟨Submodule.subset_span (Set.mem_range_self j),r.phase j⟩
  | zero => exact ⟨M.zero_mem,by rw [map_zero,smul_zero]⟩
  | add x y _ _ i j =>
    exact ⟨M.add_mem i.1 j.1,by rw [map_add,i.2,j.2,smul_add]⟩
  | smul c x _ i =>
    exact ⟨M.smul_mem _ i.1,by rw [map_smul,i.2,smul_comm]⟩

theorem star_label (r : Charges T M V k γ) (i : ι) :
    T.star (V i) ∈ M ∧ γ (T.star (V i)) = T.star (γ (V i)) := by
  have e := weight r (r.reflection i)
  refine ⟨e.1,?_⟩
  rw [e.2,r.phase,map_smulₛₗ,conjugate_phase]

#print axioms SectorSymmetry.conjugate_phase
#print axioms SectorSymmetry.phase_four
#print axioms SectorSymmetry.weight
#print axioms SectorSymmetry.star_label
end SectorSymmetry
