import LocalBounds.RawProduct
import LocalBounds.LineOrbit
import LocalBounds.FullOrbit
/-! Each of the eight raw pairs moves continuously on every
positive band before taking the time-window limit. No condition
on the spin frame or its relation to the spatial ray is used. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff ENat
namespace XuGap
open Compose Continuum
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 210000
set_option maxRecDepth 5000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e : ℝ}

local notation "OpH" => H →L[ℂ] H
open Displace.Terms UniformGradient
variable {g : Generators m} {Λ : Type*} {F : PointFamily m Λ}
    {q : Charges g F.grade} {ℓ : Fin 4 → Λ} {w : Momentum} {v : ℂ}

theorem Compose.raw_factor_curve (q : Charges g F.grade) (ℓ : Fin 4 → Λ)
    (v : ℂ) (w : Momentum) (j : ℕ) (i : Fin 4) :
    weakCurve ((OpH) × ℝ) (fun r => rawFactor q ℓ v w r j i) := by
  by_cases hi : i = 0
  · subst i
    exact orbit_curve (orbit_plus (site_orbit g q.positive (F.point (ℓ 0)) w j) v)
  simp only [rawFactor,if_neg hi]
  exact curve_extend (orbit_curve (site_orbit g q.positive (F.point (ℓ i)) w j))

theorem Compose.raw_product_continuous (q : Charges g F.grade) (ℓ : Fin 4 → Λ)
    (v : ℂ) (w : Momentum) (he : 0 < e) (i : Fin 8) (j : ℕ) :
    Continuous fun t => cutAt s e (rawProduct q ℓ v w i t j) := by
  let A (r : ℝ) := rawFactor q ℓ v w r j (siteTag i false)
  let B (r : ℝ) := rawFactor q ℓ v w r j (siteTag i true)
  have a : Continuous (fun t => halfDistance (-t)) := by unfold halfDistance; fun_prop
  have lx : Continuous (fun t => s.rightStar he.le (A (halfDistance (-t)))) :=
    (curve_column s he.le (raw_factor_curve q ℓ v w j (siteTag i false))).2.comp a
  have ry : Continuous (fun t => s.right he.le (B (-(halfDistance (-t))))) :=
    (curve_column s he.le (raw_factor_curve q ℓ v w j (siteTag i true))).1.comp a.neg
  simp only [cutAt,dif_pos he]
  change Continuous fun t => s.compress he.le (A (halfDistance (-t)) * B (-(halfDistance (-t))))
  simp_rw [s.product]
  exact (realAdjoint.continuous.comp lx).mul ry

theorem Compose.raw_radial_continuous (q : Charges g F.grade) (ℓ : Fin 4 → Λ)
    (v : ℂ) (w : Momentum) (he : 0 < e) (j : ℕ) :
    Continuous (fun t => cutAt s e (rawM q ℓ v w t j)) ∧
    Continuous (fun t => cutAt s e (rawN q ℓ v w t j)) := by
  have h (i : Fin 8) := raw_product_continuous q ℓ v w he i j
  have a : Continuous (fun t => (halfDistance (-t) : ℂ)) := by unfold halfDistance; fun_prop
  have sub {E : Type} [AddCommGroup E] [Module ℂ E] (L : E →ₗ[ℂ] OpH)
      (x y : E) : L (x-y) = L x - L y := map_sub _ _ _
  have eq (t : ℝ) (i k : Fin 8) :
      cutAt s e (rawProduct q ℓ v w i t j - rawProduct q ℓ v w k t j) =
        cutAt s e (rawProduct q ℓ v w i t j) - cutAt s e (rawProduct q ℓ v w k t j) :=
    sub (cutAt s e) (rawProduct q ℓ v w i t j) (rawProduct q ℓ v w k t j)
  simp only [rawM,rawN,map_smul,map_add,eq]
  exact ⟨a.smul (((h 0).sub (h 1)).add ((h 2).add (h 3))),a.smul ((h 6).sub (h 7))⟩

#print axioms XuGap.Compose.raw_factor_curve
#print axioms XuGap.Compose.raw_product_continuous
#print axioms XuGap.Compose.raw_radial_continuous
end XuGap
