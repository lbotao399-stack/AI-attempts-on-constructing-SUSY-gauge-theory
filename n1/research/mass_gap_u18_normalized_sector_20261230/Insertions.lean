import PhysicalSector.Entire
import LatticeDag.TwistedReal
import LatticeDag.Compact

/-! Fixed source words at complex bare coupling. Only the Wilson weight
depends on the coupling. No invertibility of a fermion matrix is used. -/
noncomputable section
open MeasureTheory GoT LatticeGap LatticeGap.Xi LatticeDag.Energy
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeContinuityU01
open XuGap.ActualU1SourceWellDefinedU01 XuGap.ActualU1AdmittedPolarityU01
namespace PhysicalSector

variable {n : ℕ} [NeZero n]

def integralA (w : Obs n) (β : ℂ) : ℂ :=
  ∫ U : Config n, (∏ x : Site n, ∏ μ : Fin 4, ∏ ν : Fin 4,
    if μ < ν then weightC β (plaquette U x μ ν) else 1) * LatticeGap.berezin U 0 w ∂linkMeasure n

def integralP (w : Obs n) (β : ℂ) : ℂ :=
  ∫ U : Config n, (∏ x : Site n, ∏ μ : Fin 4, ∏ ν : Fin 4,
    if μ < ν then weightC β (plaquette (Magnetic.lift U) (Magnetic.embed x) μ ν) else 1) *
    Magnetic.berezin U 0 w ∂linkMeasure n

theorem integralA_real (w : Obs n) (β : ℝ) :
    integralA w β = ∫ U : Config n, (gaugeDensity β U : ℂ) *
      LatticeGap.berezin U 0 w ∂linkMeasure n := by
  unfold integralA gaugeDensity
  congr 1; ext U; congr 1; push_cast
  refine Finset.prod_congr rfl fun x _ => Finset.prod_congr rfl fun μ _ => Finset.prod_congr rfl fun ν _ => ?_
  split_ifs <;> simp [weight_real]

theorem integralP_real (w : Obs n) (β : ℝ) :
    integralP w β = Magnetic.integral β 0 (fun _ => w) := by
  unfold integralP Magnetic.integral Magnetic.gaugeDensity
  congr 1; ext U; congr 1; push_cast
  refine Finset.prod_congr rfl fun x _ => Finset.prod_congr rfl fun μ _ => Finset.prod_congr rfl fun ν _ => ?_
  split_ifs <;> simp [weight_real]

theorem inserted_derivatives (w : Obs n) :
    Differentiable ℂ (integralA w) ∧ Differentiable ℂ (integralP w) ∧
    ∀ (k : ℕ) (β : ℂ),
      let p (U : Config n) (x : Site n) (μ ν : Fin 4) :=
        plaquette (Magnetic.lift U) (Magnetic.embed x) μ ν
      let a (U : Config n) := coefficient plaquette U ^ k *
        ((∏ x : Site n, ∏ μ : Fin 4, ∏ ν : Fin 4,
          if μ < ν then weightC β (plaquette U x μ ν) else 1) * LatticeGap.berezin U 0 w)
      let b (U : Config n) := coefficient p U ^ k *
        ((∏ x : Site n, ∏ μ : Fin 4, ∏ ν : Fin 4,
          if μ < ν then weightC β (p U x μ ν) else 1) * Magnetic.berezin U 0 w)
      Integrable a (linkMeasure n) ∧ Integrable b (linkMeasure n) ∧
      iteratedDeriv k (integralA w) β = (∫ U, a U ∂linkMeasure n) ∧
      iteratedDeriv k (integralP w) β = (∫ U, b U ∂linkMeasure n) := by
  have ha := LatticeDag.Compact.berezin_continuous 0 0 w
  have hb := LatticeDag.Periodic.berezin_continuous 0 0 w
  simp [gaugeDensity, Magnetic.gaugeDensity, plaquetteWeight, apply_ite Complex.ofReal] at ha hb
  have a := weighted_derivatives plaquette plaquette_continuous (fun U => LatticeGap.berezin U 0 w) ha
  have b := weighted_derivatives
    (fun U x μ ν => plaquette (Magnetic.lift U) (Magnetic.embed x) μ ν)
    (fun x μ ν => (plaquette_continuous (Magnetic.embed x) μ ν).comp LatticeDag.Periodic.lift_continuous)
    (fun U => Magnetic.berezin U 0 w) hb
  exact ⟨a.1, b.1, fun k β =>
    ⟨(a.2 k β).1, (b.2 k β).1, (a.2 k β).2, (b.2 k β).2⟩⟩

/-- The real-coupling integral on P is linear in an arbitrary fixed
noncommutative word, including the identity summand. -/
def insertionP (n : ℕ) [NeZero n] (β : ℝ) : Obs n →ₗ[ℂ] ℂ where
  toFun w := integralP w β
  map_add' v w := by
    letI : IsFiniteMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
    have int (u : Obs n) := (LatticeDag.Periodic.berezin_continuous β 0 u).integrable_of_hasCompactSupport
      (μ := linkMeasure n) (HasCompactSupport.of_compactSpace _)
    simp only [integralP_real, Magnetic.integral, map_add, mul_add]
    exact integral_add (int v) (int w)
  map_smul' c w := by
    simp only [integralP_real, Magnetic.integral, map_smul, RingHom.id_apply, smul_eq_mul]
    simp_rw [mul_left_comm _ c]
    exact integral_const_mul _ _

#print axioms PhysicalSector.integralA
#print axioms PhysicalSector.integralP
#print axioms PhysicalSector.integralA_real
#print axioms PhysicalSector.integralP_real
#print axioms PhysicalSector.inserted_derivatives
#print axioms PhysicalSector.insertionP
end PhysicalSector
