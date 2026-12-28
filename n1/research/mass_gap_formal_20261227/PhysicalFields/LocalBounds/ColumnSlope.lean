import LocalBounds.FlipOrbit
import LocalBounds.FieldColumns
/-! The actual barred charge in the second column intertwines the
whole left action infinitesimally and lowers the right Cartan weight. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose UniformGradient
open Continuum
open Displace.Terms
open scoped Matrix MatrixGroups
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e : ℝ}
    {g : Generators m} {Λ : Type*} {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {F : PointFamily m Λ} {q : Charges g F.grade} {ℓ : Fin 4 → Λ}
    {z : UniformGradient.Z} {w : Momentum} {v : ℂ}
    {M : PointMultiplet q.physical V τ} {R : SU2 →* (V ≃ₗ[ℂ] V)}
    {encode : Hook.S → τ} {read : ℝ → V →ₗ[ℂ] Op H}
variable {i : Λ} {x : V} {B : BoostCover.Tensor 4 0 →ₗ[ℂ] V}

    {label : Bool → V → Λ} {a one : V} {L : Finset UniformGradient.Chart}
    {A : SL2 →* (V ≃ₗ[ℂ] V)} {T : SL2 → H ≃ₗᵢ[ℂ] H}

variable {P : ℂ → SL2} {X : Mat2} (poly : tensorOrbits A)

theorem Compose.fixed_slope (h : dottedTangent P X) (fixed : ∀ r, A r x = x) :
    dottedGenerator poly h x = 0 := by
  have d := generator_change poly h x
  simp only [fixed] at d
  exact change_unique d (change_const _)

theorem Compose.flip_column (c : chargeColumns M A) (h : dottedTangent P X)
    (x : V) :
    dottedGenerator (flip_orbit poly) h (M.bar 1 x) =
      M.bar 1 (dottedGenerator (flip_orbit poly) h x) := by
  have law (u : ℂ) : flipAction A (P u) (M.bar 1 x) =
      (P u : Mat2) 0 1 • M.bar 0 (flipAction A (P u) x) +
      (P u : Mat2) 1 1 • M.bar 1 (flipAction A (P u) x) := by
    rw [flipAction,MonoidHom.comp_apply,c.2]
    change dottedMatrix (flipSpin (P u)) 0 1 • M.bar 0 (A (flipSpin (P u)) x) +
      dottedMatrix (flipSpin (P u)) 1 1 • M.bar 1 (A (flipSpin (P u)) x) = _
    rw [flip_entry,flip_entry]
  have d := generator_change (flip_orbit poly) h (M.bar 1 x)
  simp only [law] at d
  have k := generator_change (flip_orbit poly) h x
  have jet := change_add (change_product (h.2 0 1) (change_map k (M.bar 0)))
    (change_product (h.2 1 1) (change_map k (M.bar 1)))
  simp [h.1,Matrix.one_apply] at jet
  exact change_unique d jet

theorem Compose.h_column (c : chargeColumns M A) (x : V) :
    rightH poly (M.bar 1 x) = M.bar 1 (rightH poly x) - M.bar 1 x := by
  have law (u : ℂ) : A (curveH u) (M.bar 1 x) =
      conj ((curveH u:Mat2) 0 1) • M.bar 0 (A (curveH u) x) +
      conj ((curveH u:Mat2) 1 1) • M.bar 1 (A (curveH u) x) := c.2 _ _ _
  have d := generator_change poly curve_h_tangent (M.bar 1 x)
  simp only [law] at d
  have k := generator_change poly curve_h_tangent x
  have jet := change_add (change_product (jet_star (curve_h_tangent.2 0 1))
      (change_map k (M.bar 0)))
    (change_product (jet_star (curve_h_tangent.2 1 1)) (change_map k (M.bar 1)))
  simp [curve_h_tangent.1,Matrix.one_apply,tangentH] at jet
  refine (change_unique d jet).trans ?_
  change -M.bar 1 x + M.bar 1 (rightH poly x) = _
  rw [add_comm,sub_eq_add_neg]

#print axioms XuGap.Compose.fixed_slope
#print axioms XuGap.Compose.flip_column
#print axioms XuGap.Compose.h_column
end XuGap
