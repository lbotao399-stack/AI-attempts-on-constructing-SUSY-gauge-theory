import OsSigns
import OsSpace
import OsLimit

/-!
# Vacuum and Hilbert space of the same limiting hierarchy
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection
variable {L : Type} (R : Alphabet L) {h : List L → ℂ} {S : Space (Word R)}

theorem limits : LimitClaim := by
  intro L R D p
  obtain ⟨a,b⟩ := two_limits R p
  exact ⟨a,b,OsReflection.reverse b⟩

theorem vacuum (o : Ordered R h) (a : Realizes (kernel R h) S) : Vacuum R S := by
  letI := S.normed
  letI := S.inner
  have n : ‖vector S (empty R)‖ = 1 := by
    have e : ‖vector S (empty R)‖ ^ 2 = 1 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ),a.2.1]
      simp [kernel,empty,internal,count,phase,reflected,o.unit]
    nlinarith [norm_nonneg (vector S (empty R))]
  refine ⟨n,⟨vector S (empty R),0,?_⟩,?_⟩
  · intro h
    rw [h,norm_zero] at n
    exact zero_ne_one n
  · intro u v d
    rw [a.2.1]
    exact parities R o u v d

theorem space : SpaceClaim := by
  intro L R h o p
  obtain ⟨S,a⟩ := realize p
  exact ⟨S,a,vacuum R o a⟩

theorem reconstruct : ReconstructionClaim := by
  intro L R D p
  exact space R p.ordered (two_limits R p).2

#print axioms OsReflection.limits
#print axioms OsReflection.vacuum
#print axioms OsReflection.space
#print axioms OsReflection.reconstruct
end OsReflection
