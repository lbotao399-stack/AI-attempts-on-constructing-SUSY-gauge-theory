import SectorGap.FitChoice
import Mathlib.Analysis.Convex.Radon
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Data.Complex.FiniteDimensional

/-!
# Fitting all spectator words from at most 2d+1 at a time

Both geometries can occur in a single set of rows. Its cardinality
bound is the real dimension of the complex coefficient space plus one.
There is no cardinality bound on the ambient system of constraints.
-/

noncomputable section
namespace SectorGap.Fit
open Filter Topology Metric Handoff Module

variable {I : Type*} {d : ℕ}

theorem dimension (d : ℕ) : finrank ℝ (Coeff d) = 2*d := by
  simp [Coeff,finrank_pi_fintype,Complex.finrank_real_complex,Nat.mul_comm]

def predictL (w : Row d) : Coeff d →ₗ[ℂ] ℂ :=
  ∑ i, w.2 i • (LinearMap.proj i : Coeff d →ₗ[ℂ] ℂ)

theorem predict_eq (w : Row d) (c : Coeff d) : predictL w c = predict w c := by
  simp [predictL,predict,LinearMap.sum_apply]

theorem convex_error (w : Row d) (b : ℝ) :
    Convex ℝ {c | error w c ≤ b} := by
  have eq : {c | error w c ≤ b} = predictL w ⁻¹' closedBall w.1 b := by
    ext c
    change error w c ≤ b ↔ dist (predictL w c) w.1 ≤ b
    rw [dist_comm,dist_eq_norm,predict_eq,error]
  rw [eq]
  exact (convex_closedBall _ _).linear_preimage _

def Tests (R : ℝ) (cost : I → ℝ) (w : stage → I → Row d) : Prop :=
  ∀ F : Finset I, F.card ≤ 2*d + 1 → ∀ ε > 0,
    Window.Cover fun i N => possible R cost F (w (i,N)) ε

theorem all_iff {R : ℝ} (hR : 0 ≤ R) (cost : I → ℝ)
    {w : stage → I → Row d} {w₀ : I → Row d} (hw : Tendsto w tails (𝓝 w₀)) :
    Tests R cost w ↔
    ∃ c ∈ closedBall (0 : Coeff d) R, ∀ i, error (w₀ i) c ≤ cost i := by
  constructor
  · intro h
    let S (i : I) := closedBall (0 : Coeff d) R ∩ {c | error (w₀ i) c ≤ cost i}
    have conv (i) : Convex ℝ (S i) :=
      (convex_closedBall _ _).inter (convex_error _ _)
    have compact (i) : IsCompact (S i) :=
      (isCompact_closedBall _ _).inter_right
        (isClosed_le (error_cont (w := fun _ => w₀ i) continuous_const continuous_id) continuous_const)
    have some_fit (F : Finset I) (hf : F.card ≤ finrank ℝ (Coeff d) + 1) :
        (⋂ i ∈ F, S i).Nonempty := by
      rw [dimension] at hf
      obtain ⟨c,hc,good⟩ := (possible_limit R cost F hw).mp (h F hf)
      exact ⟨c, Set.mem_iInter₂.mpr fun i hi => ⟨hc,by simpa only [add_zero] using good i hi⟩⟩
    obtain ⟨c,hc⟩ := Convex.helly_theorem_compact' conv compact some_fit
    rcases isEmpty_or_nonempty I with hi | hi
    · exact ⟨0,mem_closedBall_self hR,fun j => (hi.false j).elim⟩
    · exact ⟨c,(Set.mem_iInter.mp hc (Classical.choice hi)).1,fun j => (Set.mem_iInter.mp hc j).2⟩
  · rintro ⟨c,hc,good⟩ F _
    apply (possible_limit R cost F hw).mpr
    exact ⟨c,hc,fun i _ => by rw [add_zero]; exact good i⟩

#print axioms SectorGap.Fit.dimension
#print axioms SectorGap.Fit.predict_eq
#print axioms SectorGap.Fit.convex_error
#print axioms SectorGap.Fit.all_iff
end SectorGap.Fit
