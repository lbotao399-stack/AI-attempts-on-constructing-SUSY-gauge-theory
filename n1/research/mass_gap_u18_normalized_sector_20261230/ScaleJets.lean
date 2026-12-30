import PhysicalSector.JetPolynomial
import PhysicalSector.GaugeSolutions

/-! Scale the potential and every Grassmann coefficient by the same
real number. Factor one power out of each complete covariant jet. -/
noncomputable section
open LatticeGap LatticeDag.Symmetry XuGap.ActualFiniteSU2OverlapU01
open scoped ContDiff
namespace PhysicalSector

def scaleField (Φ : Smooth) (t : ℝ) : Smooth where
  A := t • Φ.A
  A_smooth μ := (Φ.A_smooth μ).const_smul t
  size := Φ.size
  ψ k α x := (t:ℂ) • Φ.ψ k α x
  ψ_smooth k α := (Φ.ψ_smooth k α).const_smul _

theorem scaleField_free {Φ : Smooth} (hf : Φ.Free) (t : ℝ) : (scaleField Φ t).Free := by
  have a := (free_gauge hf).smul t
  refine ⟨a.radial, a.eq, fun k α x => ?_⟩
  simp only [scaleField, partialD_smul _ (Φ.ψ_smooth _ _)]
  simp_rw [smul_comm _ (t:ℂ), ← Finset.smul_sum, hf.dirac, smul_zero]

theorem scaleField_pot (Φ : Smooth) (t : ℝ) (μ : Fin 4) :
    (scaleField Φ t).pot μ = fun x => (t : ℂ) • Φ.pot μ x := by
  funext x a
  simp [scaleField, Smooth.pot]

def curlJet (Φ : Smooth) (μ ν : Fin 4) (t : ℝ) (x : R4) : Fin 3 → ℂ :=
  partialD μ (Φ.pot ν) x - partialD ν (Φ.pot μ) x + (t:ℂ) • cross (Φ.pot μ x) (Φ.pot ν x)

theorem curlJet_poly (Φ : Smooth) (μ ν : Fin 4) : JetPolynomial (curlJet Φ μ ν) :=
  .add (.fixed ((partialD_smooth μ (pot_smooth Φ ν)).sub (partialD_smooth ν (pot_smooth Φ μ))))
    (.times (.fixed (cross_smooth (pot_smooth Φ μ) (pot_smooth Φ ν))))

theorem scaleField_curvature (Φ : Smooth) (t : ℝ) (μ ν : Fin 4) :
    (scaleField Φ t).curvature μ ν = fun x => (t:ℂ) • curlJet Φ μ ν t x := by
  funext x
  rw [Smooth.curvature, scaleField_pot, scaleField_pot,
    partialD_smul _ (pot_smooth Φ ν), partialD_smul _ (pot_smooth Φ μ),
    cross_smul_left, cross_smul_right, curlJet, smul_add, smul_sub]

theorem JetPolynomial.covariant (Φ : Smooth) {v : ℝ → R4 → Fin 3 → ℂ}
    (hv : JetPolynomial v) (ds : List (Fin 4)) :
    JetPolynomial (fun t => (scaleField Φ t).covs ds (v t)) := by
  induction ds with
  | nil => exact hv
  | cons μ ds ih =>
    change JetPolynomial (fun t x =>
      partialD μ ((scaleField Φ t).covs ds (v t)) x +
      cross ((scaleField Φ t).pot μ x) ((scaleField Φ t).covs ds (v t) x))
    have eq (t : ℝ) (x : R4) : (scaleField Φ t).pot μ x = (t:ℂ) • Φ.pot μ x :=
      congrFun (scaleField_pot Φ t μ) x
    simp_rw [eq, cross_smul_left]
    exact .add (ih.deriv μ) (.times (ih.crossed (pot_smooth Φ μ)))

def plainJet (ds : List (Fin 4)) (v : R4 → Fin 3 → ℂ) : R4 → Fin 3 → ℂ :=
  ds.foldr partialD v

theorem scaleField_zero (Φ : Smooth) (ds : List (Fin 4)) (v : R4 → Fin 3 → ℂ) :
    (scaleField Φ 0).covs ds v = plainJet ds v := by
  induction ds with
  | nil => rfl
  | cons μ ds ih =>
    change (scaleField Φ 0).cov μ ((scaleField Φ 0).covs ds v) = partialD μ (plainJet ds v)
    rw [ih]
    funext x
    rw [Smooth.cov, scaleField_pot, cross_smul_left, Complex.ofReal_zero, zero_smul, add_zero]

#print axioms PhysicalSector.scaleField
#print axioms PhysicalSector.scaleField_free
#print axioms PhysicalSector.scaleField_pot
#print axioms PhysicalSector.curlJet
#print axioms PhysicalSector.curlJet_poly
#print axioms PhysicalSector.scaleField_curvature
#print axioms PhysicalSector.JetPolynomial.covariant
#print axioms PhysicalSector.plainJet
#print axioms PhysicalSector.scaleField_zero
end PhysicalSector
