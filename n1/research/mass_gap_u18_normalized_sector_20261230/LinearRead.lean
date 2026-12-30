import PhysicalSector.LeadingJet
import MassLift.Potential

/-! The coefficient after one factor of the common amplitude. One
coordinate is supported on curvatures, the other on gluinos. -/
noncomputable section
open LatticeGap LatticeDag.Symmetry
open scoped ContDiff
namespace PhysicalSector

def gaugeJet (A : Fin 4 → R4 → Fin 3 → ℝ) : Factor → ℂ
  | (.curv ds i j, a) => plainJet ds (fun x =>
      MassLift.complexify (partialD i (A j) x - partialD j (A i) x)) 0 a
  | (.gluino _ _, _) => 0

def weylJet (u : Fin 4 → R4 → Fin 3 → ℂ) : Factor → ℂ
  | (.curv _ _ _, _) => 0
  | (.gluino ds α, a) => plainJet ds (u α) 0 a

theorem stripped_zero (Φ : Smooth) (b : Factor) :
    stripped Φ 0 b = algebraMap ℂ _ (gaugeJet Φ.A b) +
      ExteriorAlgebra.ι ℂ (fun k => weylJet (Φ.ψ k) b) := by
  rcases b with ⟨⟨ds,i,j⟩|⟨ds,α⟩,a⟩
  · have e : curlJet Φ i j 0 = fun x =>
        MassLift.complexify (partialD i (Φ.A j) x - partialD j (Φ.A i) x) := by
      funext x
      rw [curlJet, MassLift.partial_pot, MassLift.partial_pot, map_sub,
        Complex.ofReal_zero, zero_smul, add_zero]
    rw [stripped, scaleField_zero, e, gaugeJet, show
      (fun k => weylJet (Φ.ψ k) (.curv ds i j, a)) = 0 by rfl, map_zero, add_zero]
  · rw [stripped, gaugeJet, map_zero, zero_add]
    simp only [weylJet, scaleField_zero]

theorem plainJet_smooth {v : R4 → Fin 3 → ℂ} (hv : ContDiff ℝ ∞ v) (ds : List (Fin 4)) :
    ContDiff ℝ ∞ (plainJet ds v) := by
  induction ds with
  | nil => exact hv
  | cons i ds ih => exact partialD_smooth i ih

theorem plainJet_add {v w : R4 → Fin 3 → ℂ} (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w)
    (t : ℝ) (ds : List (Fin 4)) :
    plainJet ds (v + t • w) = plainJet ds v + t • plainJet ds w := by
  induction ds with
  | nil => rfl
  | cons i ds ih =>
    change partialD i (plainJet ds (v + t • w)) = _
    have ht : ContDiff ℝ ∞ (t • plainJet ds w) := (plainJet_smooth hw ds).const_smul t
    rw [ih, add_partial (plainJet_smooth hv ds) ht,
      real_partial (plainJet_smooth hw ds)]
    rfl

theorem gaugeJet_add {A B : Fin 4 → R4 → Fin 3 → ℝ} (ha : Maxwell A) (hb : Maxwell B)
    (t : ℝ) (b : Factor) : gaugeJet (A + t • B) b = gaugeJet A b + (t:ℂ) * gaugeJet B b := by
  rcases b with ⟨⟨ds,i,j⟩|⟨ds,α⟩,a⟩
  · let v := fun A : Fin 4 → R4 → Fin 3 → ℝ => fun x =>
      MassLift.complexify (partialD i (A j) x - partialD j (A i) x)
    have d (C) (hc : Maxwell C) : ContDiff ℝ ∞ (v C) :=
      MassLift.complexify.contDiff.comp ((smooth_partial (hc.smooth j) i).sub (smooth_partial (hc.smooth i) j))
    have e : v (A + t • B) = v A + t • v B := by
      funext x
      have ht (k) : ContDiff ℝ ∞ (t • B k) := (hb.smul t).smooth k
      simp only [v, Pi.add_apply, Pi.smul_apply, add_partial (ha.smooth _) (ht _),
        real_partial (hb.smooth _), add_sub_add_comm, ← smul_sub, map_add, map_smul]
    change plainJet ds (v (A + t • B)) 0 a = plainJet ds (v A) 0 a + (t:ℂ) * plainJet ds (v B) 0 a
    rw [e, plainJet_add (d A ha) (d B hb)]
    simp [Complex.real_smul]
  · simp [gaugeJet]

theorem gaugeJet_zero (b : Factor) : gaugeJet 0 b = 0 := by
  have h := gaugeJet_add Maxwell.zero Maxwell.zero 1 b
  simpa using h.symm

#print axioms PhysicalSector.gaugeJet
#print axioms PhysicalSector.weylJet
#print axioms PhysicalSector.stripped_zero
#print axioms PhysicalSector.plainJet_smooth
#print axioms PhysicalSector.plainJet_add
#print axioms PhysicalSector.gaugeJet_add
#print axioms PhysicalSector.gaugeJet_zero
end PhysicalSector
