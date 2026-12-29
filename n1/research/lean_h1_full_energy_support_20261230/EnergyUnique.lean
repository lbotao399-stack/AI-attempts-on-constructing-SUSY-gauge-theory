import EnergyClaim

/-!
# Uniqueness from the original time coefficient
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace
namespace GoT.Energy

variable {T : Theory}

theorem unique {x : T.H} {μ ν : Measure ℝ} (p : Law T x μ) (q : Law T x ν) :
    μ = ν := by
  letI := p.1
  letI := q.1
  apply Measure.ext_of_charFun
  funext t
  simp only [charFun_apply,show ∀ x : ℝ, ⟪x, t⟫_ℝ = x*t from fun x => by
    rw [real_inner_comm]; rfl]
  exact (p.2 t).symm.trans (q.2 t)

#print axioms GoT.Energy.unique
end GoT.Energy
