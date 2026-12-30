import AtEvent
import AtUnit

/-!
# The fixed subspace of a minimal diagonal summand is one-dimensional
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorSpectrum CyclicSpectrum SectorLInfinity
namespace AtomicSector
variable {T : Theory}

theorem line : LineClaim := by
  intro T s a P p u t
  have l : ∀ v : T.H, P (project T v) = ⟪(u : T.H),v⟫_ℂ • (u : T.H) := by
    have j : (fun v => P (project T v)) = fun v : T.H => ⟪(u : T.H),v⟫_ℂ • (u : T.H) := by
      refine maps s (P.continuous.comp (project T).continuous) (by fun_prop) ?_
      intro A h
      obtain ⟨Z,k⟩ := SectorLimit.lift_exists s a (canonical T) h
      have z := SectorLimit.lift_vac s (canonical T) k
      obtain ⟨_,_,_,m,_⟩ := k
      obtain ⟨c,r,_⟩ := p.scalar Z m.1
      have i : P (project T (A T.Ω)) = (c * (‖P T.Ω‖ : ℂ)) • (u : T.H) := by
        change P (proj T (A T.Ω) : T.H) = _
        rw [← z,← ContinuousLinearMap.mul_apply,r,ContinuousLinearMap.smul_apply,mul_smul]
        exact congrArg (c • ·) t.value
      have e := congrArg (fun v : T.H => ⟪(u : T.H),v⟫_ℂ) i
      dsimp only at e
      change ⟪(u : T.H),P (proj T (A T.Ω) : T.H)⟫_ℂ = _ at e
      rw [← ContinuousLinearMap.adjoint_inner_left,p.herm,t.supported,test_proj t.fixed,
        inner_smul_right,inner_self_eq_norm_sq_to_K,t.norm] at e
      simp at e
      rw [i,e]
    exact congrFun j
  have k : RankOne T P u := by
    intro v hv E e
    rw [proj_unique e,← l]
    change _ = P (proj T v : T.H)
    rw [move_proj s p.test,hv]
  refine ⟨k,fun v hv => ⟨fun w => ⟨_,(self w).symm.trans (k v hv _ (canonical T))⟩,?_⟩⟩
  rintro ⟨c,rfl⟩ x
  rw [map_smul,t.fixed x]

#print axioms AtomicSector.line
end AtomicSector
