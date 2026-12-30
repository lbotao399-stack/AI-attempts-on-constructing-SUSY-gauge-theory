import FdDomainUniform
import FdDomainSymbol
import FdDomainAdjoint

/-!
# First weak Hamiltonian power implies a differentiable spacetime orbit
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue ChiralValues
namespace FieldReconstruction
variable {T : Theory}

theorem orbit_factor (B : T.U.BorelCalculus) {v z : T.H}
    (a : ∀ w : T.U.smooth, ⟪(T.U.energy 1 w : T.H),v⟫_ℂ = ⟪(w : T.H),z⟫_ℂ)
    {t : ℝ} (h : 0 < t) (y : E4) :
    orbitJet B h v y = orbitRatio B (B.read (heat t) z) y := by
  apply ContinuousLinearMap.ext
  intro x
  change T.U.trans y (B.read (slope t x) v) =
    T.U.trans y (B.read (ratio x) (B.read (heat t) z))
  rw [← ratio_read B h v x,graph_warm B h a]
  rfl

theorem weak_deriv (B : T.U.BorelCalculus) {v z : T.H}
    (a : ∀ w : T.U.smooth, ⟪(T.U.energy 1 w : T.H),v⟫_ℂ = ⟪(w : T.H),z⟫_ℂ)
    (y : E4) :
    HasFDerivAt (fun x => T.U.trans x v) (orbitRatio B z y) y := by
  let f (n : ℕ) (x : E4) := T.U.trans x (B.read (heat (1/((n:ℝ)+1))) v)
  refine hasFDerivAt_of_tendstoUniformly (f := f)
    (orbit_ratio_limit B (thermal_sequence B z)) ?_ ?_ y
  · intro n x
    have h : (0 : ℝ) < 1/((n:ℝ)+1) := by positivity
    rw [← orbit_factor B a h]
    exact orbit_deriv B h v x
  · intro x
    exact ((T.U.trans x).continuous.tendsto v).comp (thermal_sequence B v)

theorem weak_next {v z : T.H} (h : WeakPowers T v)
    (a : ∀ w : T.U.smooth, ⟪(T.U.energy 1 w : T.H),v⟫_ℂ = ⟪(w : T.H),z⟫_ℂ) :
    WeakPowers T z := by
  intro k
  obtain ⟨u,g⟩ := h (k+1)
  refine ⟨u,fun w => ?_⟩
  rw [← a,← g]
  simp only [PoincareRep.energy,pow_succ',pow_zero,Module.End.mul_apply,Module.End.one_apply]

theorem weak_regular (B : T.U.BorelCalculus) (n : ℕ) :
    ∀ v : T.H, WeakPowers T v → ContDiff ℝ n (fun x => T.U.trans x v) := by
  induction n with
  | zero => exact fun v _ => contDiff_zero.mpr (T.U.trans_continuous v)
  | succ n ih =>
    intro v h
    obtain ⟨z,a⟩ := h 1
    push_cast
    refine contDiff_succ_iff_fderiv.mpr
      ⟨fun x => (weak_deriv B a x).differentiableAt,by simp,?_⟩
    refine contDiff_clm_apply_iff.mpr fun e => ?_
    simp only [(weak_deriv B a _).fderiv]
    change ContDiff ℝ n (fun x => T.U.trans x (B.read (ratio e) z))
    simp only [← ChiralValues.move_read B (ratio_bdd e)]
    exact ((B.read (ratio e)).restrictScalars ℝ).contDiff.comp (ih z (weak_next h a))

theorem weak_powers : WeakPowersClaim := by
  intro T B v
  constructor
  · exact fun h => contDiff_infty.mpr fun n => weak_regular B n v h
  · intro h k
    let u : T.U.smooth := ⟨v,h⟩
    exact ⟨(T.U.energy k u : T.H),fun w => graph_symm k u w⟩

#print axioms FieldReconstruction.orbit_factor
#print axioms FieldReconstruction.weak_deriv
#print axioms FieldReconstruction.weak_next
#print axioms FieldReconstruction.weak_regular
#print axioms FieldReconstruction.weak_powers
end FieldReconstruction
