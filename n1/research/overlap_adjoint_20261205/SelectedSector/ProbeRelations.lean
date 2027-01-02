import SelectedSector.Consistency
import XuGap.ProbeWard

/-! A finite truncation per annular seed can be detected without
proposing a fitted coefficient family. The tests only compare actual
separated readings satisfying the same linear relations on that
truncation. The field space itself carries no topology. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 900000

variable {I V : Type} [AddCommGroup V] [Module ℂ V]
    {p : Separated I V} {z : ℕ → I → ℂ}

def ProbeRelations (p : Separated I V) (z : ℕ → I → ℂ) : Prop :=
  ∃ (E : Submodule ℂ V) (_ : FiniteDimensional ℂ E),
    Consistent (fun i => (p.eval i).comp E.subtype) z (nullReadings atTop)

theorem relation_iff :
    ProbeRelations p z ↔
      ∃ (E : Submodule ℂ V) (_ : FiniteDimensional ℂ E) (Y : ℕ → E),
        ∀ i, Tendsto (fun n => z n i - p.eval i (Y n)) atTop (𝓝 0) := by
  constructor
  · rintro ⟨E,hE,h⟩
    letI := hE
    obtain ⟨A⟩ := interpolation_exists (fun i => (p.eval i).comp E.subtype)
    exact ⟨E,hE,fun n => A.apply (z n),h.fit A⟩
  · rintro ⟨E,hE,Y,h⟩
    exact ⟨E,hE,consistent_of_fit Y h⟩

theorem ProbeRelations.scale (h : ProbeRelations p z) {c : ℕ → ℂ} {a : ℂ}
    (hc : Tendsto c atTop (𝓝 a)) :
    ProbeRelations p (fun n i => c n * z n i) := by
  obtain ⟨E,hE,Y,hy⟩ := relation_iff.mp h
  refine relation_iff.mpr ⟨E,hE,fun n => c n • Y n,fun i => ?_⟩
  simpa only [Submodule.coe_smul,map_smul,smul_eq_mul,mul_sub,mul_zero] using hc.mul (hy i)

#print axioms XuGap.SelectedSector.ProbeRelations
#print axioms XuGap.SelectedSector.relation_iff
#print axioms XuGap.SelectedSector.ProbeRelations.scale
end XuGap.SelectedSector
