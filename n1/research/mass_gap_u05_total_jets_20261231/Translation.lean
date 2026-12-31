import LatticeDag.Symmetry
import TotalJets.Directional

/-! # Smooth translated readings -/

noncomputable section
namespace TotalJets
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000

open Filter Topology Function LatticeGap
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.Symmetry
open scoped ContDiff
variable {n : ℕ} {P Q : Raw} {μ ν : Fin 4}
open LatticeGap.Smooth
variable {Φ : Smooth} {x y : R4} {a : Fin 3}
variable {w : R4 → Fin 3 → ℂ}

/-! Move the origin of a smooth gauge potential and all of its gluino coefficients. -/

def center (Φ : Smooth) (x : R4) : Smooth where
  A μ y := Φ.A μ (y+x)
  A_smooth μ := (Φ.A_smooth μ).comp (contDiff_id.add contDiff_const)
  size := Φ.size
  ψ k α y := Φ.ψ k α (y+x)
  ψ_smooth k α := (Φ.ψ_smooth k α).comp (contDiff_id.add contDiff_const)

theorem partial_center (s : ContDiff ℝ ∞ w) (x : R4) (μ : Fin 4) :
    partialD μ (fun y => w (y+x)) = fun y => partialD μ w (y+x) := by
  funext y
  have h : HasFDerivAt (fun z => z+x) (ContinuousLinearMap.id ℝ R4) y :=
    (hasFDerivAt_id y).add_const x
  have d := ((s.differentiable (by simp) (y+x)).hasFDerivAt.comp y h).fderiv
  change (fderiv ℝ (w ∘ fun z => z+x) y) _ = _
  rw [d]
  rfl

theorem center_pot (Φ : Smooth) (x : R4) (μ : Fin 4) :
    (center Φ x).pot μ = fun y => Φ.pot μ (y+x) := rfl

theorem center_curv (Φ : Smooth) (x : R4) (μ ν : Fin 4) :
    (center Φ x).curvature μ ν = fun y => Φ.curvature μ ν (y+x) := by
  unfold Smooth.curvature
  rw [center_pot, center_pot, partial_center (pot_smooth _ _), partial_center (pot_smooth _ _)]

theorem center_covs (Φ : Smooth) (x : R4) (ds : List (Fin 4)) (s : ContDiff ℝ ∞ w) :
    (center Φ x).covs ds (fun y => w (y+x)) = fun y => Φ.covs ds w (y+x) := by
  induction ds with
  | nil => rfl
  | cons μ ds ih =>
    change (center Φ x).cov μ ((center Φ x).covs ds (fun y => w (y+x))) = _
    rw [ih]
    unfold Smooth.cov
    rw [partial_center (covs_smooth Φ ds s)]
    rfl

/-! Value of a raw word at any point in the same Grassmann algebra. -/

def atLetter (Φ : Smooth) (x : R4) : Factor → Grassmann Φ.size
  | (.curv ds ρ σ, a) => algebraMap ℂ _ (Φ.covs ds (Φ.curvature ρ σ) x a)
  | (.gluino ds α, a) => ExteriorAlgebra.ι ℂ fun k => Φ.covs ds (Φ.ψ k α) x a

def atPoint (Φ : Smooth) (x : R4) : Raw →ₐ[ℂ] Grassmann Φ.size :=
  FreeAlgebra.lift ℂ (atLetter Φ x)

theorem atPoint_letter (Φ : Smooth) (x : R4) (p : Factor) :
    atPoint Φ x (FreeAlgebra.ι ℂ p) = atLetter Φ x p :=
  FreeAlgebra.lift_ι_apply _ _

theorem atLetter_center (Φ : Smooth) (x : R4) (p : Factor) :
    (center Φ x).factor p = atLetter Φ x p := by
  obtain ⟨_ | _, a⟩ := p
  · rename_i ds ρ σ
    change algebraMap ℂ (Grassmann Φ.size)
      ((center Φ x).covs ds ((center Φ x).curvature ρ σ) 0 a) = _
    simp only [center_curv, center_covs Φ x ds (curvature_smooth Φ ρ σ), zero_add]
    rfl
  rename_i ds α
  change ExteriorAlgebra.ι ℂ (fun k : Fin Φ.size =>
    (center Φ x).covs ds (fun y => Φ.ψ k α (y+x)) 0 a) = _
  simp only [center_covs Φ x ds (Φ.ψ_smooth _ α), zero_add]
  rfl

theorem atPoint_center (Φ : Smooth) (x : R4) (P : Raw) :
    (center Φ x).value P = atPoint Φ x P := by
  have e : (center Φ x).factor = atLetter Φ x := funext (atLetter_center Φ x)
  change (FreeAlgebra.lift ℂ ((center Φ x).factor)) P = _
  rw [e]
  rfl

theorem atPoint_origin (Φ : Smooth) (P : Raw) : atPoint Φ 0 P = Φ.value P := by
  have e : atLetter Φ 0 = Φ.factor := by apply funext; rintro ⟨_ | _, a⟩ <;> rfl
  unfold atPoint
  rw [e]
  rfl

/-! Component derivatives for fields with arbitrary finite Grassmann size. -/

def direction (μ : Fin 4) : R4 := Pi.single μ 1

theorem component (μ : Fin 4) (x : R4) (a : Fin 3) (s : ContDiff ℝ ∞ w) :
    fderiv ℝ (fun y => w y a) x (direction μ) = partialD μ w x a := by
  have d := fderiv_pi (𝕜 := ℝ) (φ := fun b z => w z b)
    (fun b => ((contDiff_pi.mp s b).differentiable (by simp)) x)
  unfold partialD
  change _ = fderiv ℝ (fun z b => w z b) x _ _
  rw [d]
  rfl

theorem scalar_flow (m : ℕ) (μ : Fin 4) (x : R4) (a : Fin 3) (s : ContDiff ℝ ∞ w) :
    Flow x (direction μ) (fun y => algebraMap ℂ (Grassmann m) (w y a))
      (algebraMap ℂ (Grassmann m) (partialD μ w x a)) := by
  simp only [Algebra.algebraMap_eq_smul_one, ← component μ x a s]
  exact Flow.atom _ _ (contDiff_pi.mp s a)

theorem spinor_flow {m : ℕ} (μ : Fin 4) (x : R4) (a : Fin 3)
    (W : Fin m → R4 → Fin 3 → ℂ) (s : ∀ k, ContDiff ℝ ∞ (W k)) :
    Flow x (direction μ) (fun y => ExteriorAlgebra.ι ℂ fun k => W k y a)
      (ExteriorAlgebra.ι ℂ fun k => partialD μ (W k) x a) := by
  let r := Pi.basisFun ℂ (Fin m)
  have e (u : Fin m → ℂ) : ∑ j, u j • r j = u := r.sum_repr u
  have d := Flow.sum (x := x) (v := direction μ) Finset.univ
    (fun k y => W k y a • r k) (fun k => partialD μ (W k) x a • r k)
    (fun k _ => by
      change Flow x (direction μ) (fun y => W k y a • r k) (partialD μ (W k) x a • r k)
      rw [← component μ x a (s k)]
      exact Flow.atom _ _ (contDiff_pi.mp (s k) a))
  have p (y) : ∑ k, W k y a • r k = fun k => W k y a := e _
  have q : ∑ k, partialD μ (W k) x a • r k = fun k => partialD μ (W k) x a := e _
  simp only [p, q] at d
  exact d.map (ExteriorAlgebra.ι ℂ)

#print axioms TotalJets.center
#print axioms TotalJets.partial_center
#print axioms TotalJets.center_pot
#print axioms TotalJets.center_curv
#print axioms TotalJets.center_covs
#print axioms TotalJets.atLetter
#print axioms TotalJets.atPoint
#print axioms TotalJets.atPoint_letter
#print axioms TotalJets.atLetter_center
#print axioms TotalJets.atPoint_center
#print axioms TotalJets.atPoint_origin
#print axioms TotalJets.direction
#print axioms TotalJets.component
#print axioms TotalJets.scalar_flow
#print axioms TotalJets.spinor_flow

end TotalJets
end
