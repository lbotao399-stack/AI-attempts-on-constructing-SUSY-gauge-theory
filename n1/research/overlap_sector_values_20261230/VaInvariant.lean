import VaLorentz
import VaRealForm

/-!
# Polynomiality turns the unitary orbit bound into invariance of each operator
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace SectorValue
variable {T : Theory}

variable {z : T.L →ₗ[ℂ] (T.H →L[ℂ] T.H)} {E : T.H → T.U.smooth}
variable {v w : T.U.smooth}

theorem invariant_pair (r : Rotations T) (p : Projection T E) (q : Values T E z)
    (hv : Fixed T v) (hw : Fixed T w) (V : T.L) (A B : SL2) :
    ⟪(w : T.H),z (T.rot (A,B) V) (v : T.H)⟫_ℂ = ⟪(w : T.H),z V (v : T.H)⟫_ℂ := by
  let l : T.L →ₗ[ℂ] ℂ :=
    { toFun := fun W => ⟪(w : T.H),z W (v : T.H)⟫_ℂ
      map_add' := by intro W U; simp
      map_smul' := by intro c W; simp }
  obtain ⟨f,g⟩ := r.poly V l
  have u (R S : SL2) : ⟪(w : T.H),z (T.rot (R,S) V) (v : T.H)⟫_ℂ =
      f.eval (entries R S) := g R S
  have b (R S : SL2) (m : S.1 = R.1.map conj) :
      ‖f.eval (entries R S)‖ ≤ ‖(w : T.H)‖ * (‖z V‖ * ‖(v : T.H)‖) := by
    rw [← u]
    exact orbit_bound r p q hv hw V R S m
  have id : T.rot (1,1) V = V := by
    change T.rot 1 V = V
    rw [map_one,Module.End.one_apply]
  have t := (u 1 1).trans (bounded_entries f b 1 1)
  rw [id] at t
  exact (u A B).trans ((bounded_entries f b A B).trans t.symm)

theorem invariant_value (r : Rotations T) (p : Projection T E) (q : Values T E z)
    (g : SL2 × SL2) (V : T.L) : z (T.rot g V) = z V := by
  obtain ⟨k,_,h,_⟩ := unit_test
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro w
  rw [fixed_pair p q h,fixed_pair p q h,
    ← value_pair p q (fixed_proj v) (fixed_proj w) h,
    ← value_pair p q (fixed_proj v) (fixed_proj w) h]
  exact invariant_pair r p q (fixed_proj v) (fixed_proj w) V g.1 g.2

theorem rotation : RotationClaim := by
  intro T r E p z q
  have k := invariant_value r p q
  refine ⟨k,?_⟩
  have t : T.nonscalar ≤ LinearMap.ker z := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,V,rfl⟩
    change z (T.rot g V - V) = 0
    rw [map_sub,k,sub_self]
  exact fun _ v => LinearMap.mem_ker.mp (t v)

#print axioms SectorValue.invariant_pair
#print axioms SectorValue.invariant_value
#print axioms SectorValue.rotation
end SectorValue
