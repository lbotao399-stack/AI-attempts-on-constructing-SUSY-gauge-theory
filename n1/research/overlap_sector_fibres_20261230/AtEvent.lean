import AtClaim
import LiEnd

/-!
# A positive singleton gives a nonzero minimal projection and a scalar character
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

theorem event : EventClaim := by
  intro T s X t m i S g μ b r Q q x h
  have a := (measurableSet_singleton x).nullMeasurableSet (μ := μ)
  obtain ⟨d,k⟩ := event_at s b r q a
  have e (B : S) : Q {x} * B = g B x • Q {x} := by
    apply unique_op s b r
    rw [map_mul,show g (g B x • Q {x}) = g B x • g (Q {x}) from g.map_smul' _ _]
    filter_upwards [q _ a] with y u
    rw [ContinuousMap.mul_apply,ContinuousMap.smul_apply,u]
    by_cases z : y = x <;> simp [z]
  have f (B : S) : B * Q {x} = g B x • Q {x} := by
    rw [← e B]
    apply g.injective
    rw [map_mul,map_mul,mul_comm]
  have j : (Q {x}).val.adjoint = (Q {x}).val ∧ (Q {x}).val * (Q {x}).val = (Q {x}).val :=
    ⟨congrArg Subtype.val d,congrArg Subtype.val k⟩
  refine ⟨⟨(b _).mp (Q {x}).2,j.2,j.1,?_,?_⟩,?_,
    fun B => ⟨congrArg Subtype.val (e B),congrArg Subtype.val (f B)⟩⟩
  · intro l
    exact h.ne' ((null_iff s b r q a).mp (Subtype.ext l))
  · intro C c
    let B : S := ⟨C,(b C).mpr c⟩
    exact ⟨g B x,congrArg Subtype.val (e B),congrArg Subtype.val (f B)⟩
  · rw [← square (T := T) (P := fun _ : Unit => (Q {x}).val) (fun _ => j) () T.Ω,
      mass s b r q a,Complex.norm_real,Real.norm_of_nonneg measureReal_nonneg]

#print axioms AtomicSector.event
end AtomicSector
