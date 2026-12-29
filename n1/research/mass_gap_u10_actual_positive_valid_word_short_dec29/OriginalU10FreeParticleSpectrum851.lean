import XuGap.JointSpectrum
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.WithDensity
namespace XuGap.NativeSchwartz
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal BigOperators
/-- Actual total energy-momentum of a massless positive-particle Fock
component; n+1 distinguishes the nonvacuum sectors. -/
def originalU10FreeParticleMomentum851 (n:ℕ)(p:Fin (n+1)→Spatial):FourMomentum:=
  (∑ i,‖p i‖,∑ i,p i)
theorem originalU10FreeParticleMomentum_measurable851 (n:ℕ):
    Measurable (originalU10FreeParticleMomentum851 n):=by
  unfold originalU10FreeParticleMomentum851
  fun_prop
variable (ν:Measure Spatial) [SigmaFinite ν] [NoAtoms ν]
theorem originalU10FreeParticleEnergy_positive851 (n:ℕ):
    ∀ᵐ p:Fin (n+1)→Spatial ∂Measure.pi (fun _=>ν),0<(originalU10FreeParticleMomentum851 n p).1:=by
  filter_upwards [Measure.ae_eval_ne (fun _:Fin (n+1)=>ν) (0:Fin (n+1)) (0:Spatial)] with p hp
  change 0<∑ i,‖p i‖
  exact (norm_pos_iff.mpr hp).trans_le (Finset.single_le_sum (f:=fun i=>‖p i‖)
    (fun i _=>norm_nonneg _) (Finset.mem_univ 0))

def originalU10FreeZeroSet851:Set FourMomentum:={p|p.1≤0}
theorem originalU10FreeZeroSet_measurable851:MeasurableSet originalU10FreeZeroSet851:=
  measurableSet_le measurable_fst measurable_const

def originalU10FreeParticleMeasure851 (n:ℕ)(f:(Fin (n+1)→Spatial)→ℝ≥0∞):Measure FourMomentum:=
  Measure.map (originalU10FreeParticleMomentum851 n) ((Measure.pi (fun _:Fin (n+1)=>ν)).withDensity f)

/-- No massive or massless positive-particle component contributes to the
zero-energy projection: each particle momentum measure is atomless at 0. -/
theorem originalU10FreeParticleMeasure_zero851 (n:ℕ)(f:(Fin (n+1)→Spatial)→ℝ≥0∞):
    originalU10FreeParticleMeasure851 ν n f originalU10FreeZeroSet851=0:=by
  unfold originalU10FreeParticleMeasure851
  rw [Measure.map_apply (originalU10FreeParticleMomentum_measurable851 n) originalU10FreeZeroSet_measurable851]
  apply withDensity_absolutelyContinuous _ _
  change (Measure.pi (fun _:Fin (n+1)=>ν)) {p| (originalU10FreeParticleMomentum851 n p).1≤0}=0
  simp only [←not_lt] at *
  rw [←ae_iff]
  exact originalU10FreeParticleEnergy_positive851 ν n
#print axioms originalU10FreeParticleMomentum_measurable851
#print axioms originalU10FreeParticleEnergy_positive851
#print axioms originalU10FreeParticleMeasure_zero851
end
end XuGap.NativeSchwartz
