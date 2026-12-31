import SectorGap.SiteMean
import LatticeDag.SameLimit

/-!
# Scalar coefficients from the finite law

A coefficient is the AP expectation of the raw polynomial in that
slot, evaluated at the zero site. The polynomial may be inhomogeneous.
No limit or positivity hypothesis enters its definition.
-/

noncomputable section
open XuGap.ActualFiniteSU2OverlapU01 LatticeGap LatticeDag LatticeDag.Symmetry
open LatticeDag.Compact LatticeDag.OneMap

namespace SectorGap.SiteMean

def map (n : ℕ) [NeZero n] (a β m : ℝ) : Raw →ₗ[ℂ] ℂ where
  toFun := reading n a β m
  map_add' P Q := by
    let x : Site n := (0,0,0,0)
    have h : (fun U => polyAt a U x (P+Q)) =
        (fun U => polyAt a U x P) + (fun U => polyAt a U x Q) := by
      funext U
      exact map_add (polyAt a U x) P Q
    unfold reading
    rw [h]
    exact expect_add β m (good_poly a x P) (good_poly a x Q)
  map_smul' c P := by
    let x : Site n := (0,0,0,0)
    have h : (fun U => polyAt a U x (c • P)) = c • (fun U => polyAt a U x P) := by
      funext U
      exact map_smul (polyAt a U x) c P
    unfold reading
    rw [h]
    exact expect_smul β m c _

variable {tr : Trajectory} (R : Renormalization tr)

def localMap (tr : Trajectory) (i N : ℕ) :=
  map (tr.size i N) (tr.a N) (tr.β i N) (tr.m i N)

def coeff (i N : ℕ) (V : Label) : List (Fin 4) →₀ ℂ :=
  Finsupp.mapRange (localMap tr i N) (map_zero _) (R.ren i N V)

theorem coeff_apply (i N : ℕ) (V : Label) (γ : List (Fin 4)) :
    coeff R i N V γ = localMap tr i N (R.ren i N V γ) := rfl

theorem supported (i N : ℕ) (V : Label) :
    (coeff R i N V).support ⊆ (R.ren i N V).support := by
  intro γ h
  rw [Finsupp.mem_support_iff] at h ⊢
  intro z
  exact h (by rw [coeff_apply,z,map_zero])

theorem coefficient_site (i N : ℕ) (V : Label) (γ : List (Fin 4)) (x : Site (tr.size i N)) :
    expect (tr.β i N) (tr.m i N) (fun U => polyAt (tr.a N) U x (R.ren i N V γ)) =
      coeff R i N V γ :=
  local_value _ _ _ _ _

theorem odd (h : Covariant R) (V : Label) (e : lpar V = -V) (i N : ℕ) :
    coeff R i N V = 0 := by
  ext γ
  exact Exchange.expect_odd _ _ fun U =>
    Exchange.polyAt_par (ren_par h 1 (V := V) (by simpa [ZMod.val_one] using e) i N γ) _ _ _

theorem reflected (h : Covariant R) (μ : Fin 4) (i N : ℕ) (V : Label) (γ : List (Fin 4)) :
    coeff R i N (lrefl μ V) γ = sign μ γ * star (coeff R i N V γ) := by
  have e : R.ren i N (lrefl μ V) γ = sign μ γ • refl μ (R.ren i N V γ) :=
    congrArg (fun F : Fam => F i N γ) (h.refl μ V)
  rw [coeff_apply,e,map_smul,smul_eq_mul,coeff_apply]
  exact congrArg (sign μ γ * ·)
    (mirror (tr.lattice i N).lower (tr.a N) (tr.β i N) (tr.m i N) μ _)

end SectorGap.SiteMean

#print axioms SectorGap.SiteMean.coeff_apply
#print axioms SectorGap.SiteMean.supported
#print axioms SectorGap.SiteMean.coefficient_site
#print axioms SectorGap.SiteMean.odd
#print axioms SectorGap.SiteMean.reflected
