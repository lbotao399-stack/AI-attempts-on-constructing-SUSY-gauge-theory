import StressReadings.Packet
import StressReadings.Continuity

/-! Testing the full set of admissible pairs without conservation or locality. -/
noncomputable section
open LatticeDag.Sectors
open MeasureTheory Filter Topology Set GoT XuGap LatticeGap LatticeGap.U13
open scoped ContDiff ComplexConjugate InnerProductSpace
namespace StressReadings

set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

variable {T : Theory}
theorem charged_dense : ∃ D ⊆ charged, D.Countable ∧ charged ⊆ closure D := by
  apply dense_part
  apply (compact_separable.prod compact_separable).mono
  rintro p ⟨ρ, τ, r, hh, _, h⟩
  exact ⟨h.1, diamond_cpt hh⟩

theorem measured_continuous (hf : Fields T) (ν : Fin 4) (V : T.L) (v : T.U.smooth) :
    Continuous fun p : Test × Test => (measured T ν V p v : T.H) := by
  have a := pair_cont hf (T.momentumDensity ν) V v
  have b := (pair_cont hf V (T.momentumDensity ν) v).comp continuous_swap
  have c := (field_zero_continuous hf V v).comp ((shifted_continuous ν).comp (show Continuous (Prod.snd : Test × Test → Test) from continuous_snd))
  exact (a.sub b).sub c

theorem measured_closure (hf : Fields T) (ν : Fin 4) (V : T.L) {D : Set (Test × Test)}
    (hz : ∀ p ∈ D, measured T ν V p = 0) {p : Test × Test} (hp : p ∈ closure D) :
    measured T ν V p = 0 := by
  refine LinearMap.ext fun v => Subtype.ext ?_
  have c : IsClosed {q | (measured T ν V q v : T.H) = 0} :=
    isClosed_eq (measured_continuous hf ν V v) continuous_const
  exact closure_minimal (fun q hq => by
      change (measured T ν V q v : T.H) = 0
      rw [hz q hq]; rfl) c hp

theorem measured_span (ν : Fin 4) (p : Test × Test) {B : Set T.L}
    (hz : ∀ V ∈ B, measured T ν V p = 0) {V : T.L} (hV : V ∈ Submodule.span ℂ B) :
    measured T ν V p = 0 := by
  induction hV using Submodule.span_induction with
  | mem b hb => exact hz b hb
  | zero => simp [measured]
  | add V W _ _ x y =>
    simp only [measured] at *
    simp only [map_add, LinearMap.add_apply, mul_add, add_mul, add_sub_add_comm, x, y, add_zero]
  | smul c V _ x =>
    simp only [measured] at *
    simp only [map_smul, LinearMap.smul_apply, mul_smul_comm, smul_mul_assoc, ← smul_sub, x, smul_zero]

theorem measured_iff (hf : Fields T) :
    StressCharge T ↔ ∀ ν (V : T.L), ∀ p ∈ charged, measured T ν V p = 0 := by
  constructor
  · rintro st ν V p ⟨ρ, τ, r, hh, hr, hc⟩
    rw [measured_ad hf, map_sub, sub_eq_zero, ad_apply, ad_apply]
    exact st ν V p.2 p.1 ρ τ r hh hr hc
  · intro hz ν V h f ρ τ r hh hr hc
    have e := hz ν V (f,h) ⟨ρ,τ,r,hh,hr,hc⟩
    rw [measured_ad hf, map_sub, sub_eq_zero, ad_apply, ad_apply] at e
    exact e

#print axioms StressReadings.charged_dense
#print axioms StressReadings.measured_continuous
#print axioms StressReadings.measured_closure
#print axioms StressReadings.measured_span
#print axioms StressReadings.measured_iff

end StressReadings
