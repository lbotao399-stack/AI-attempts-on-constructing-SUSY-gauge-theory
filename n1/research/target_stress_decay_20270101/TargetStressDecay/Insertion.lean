import TargetStressDecay.Cofinal
import TargetStressDecay.Bands

/-! Canonical heat insertion. The same operator works for every exponent and every way of removing the energy cutoff. -/

namespace TargetStressDecay
open Filter Topology
noncomputable section
variable {R : Type*} [NormedRing R]

def insertion (T : ℝ → R) (L U : R) : R :=
  limUnder atTop fun E => L * T E * U

def Recover (P T : ℝ → R) (L U : R) : Prop :=
  Tendsto (fun E => L * T E * U) atTop (𝓝 (insertion T L U)) ∧
    ∀ E, 0 < E → P E * insertion T L U * P E = L * T E * U

structure Factors (P : ℝ → R) (r : ℝ) (L U : R) : Prop extends Heat P r L U where
  commLeft : ∀ E, 0 < E → P E * L = L * P E
  commRight : ∀ E, 0 < E → U * P E = P E * U

theorem insert [CompleteSpace R] {P T : ℝ → R} {r C : ℝ} {L U : R} {k m : ℕ}
    (cuts : Cuts P) (c : Compress P T) (h : Factors P r L U) (s : 1 ≤ r)
    (a : 0 ≤ C) (bound : ∀ x, 0 < x → ‖T x‖ ≤ C * x^k * (1+x)^m) :
    Recover P T L U ∧ ‖insertion T L U‖ ≤ heatCost C k m / r^k := by
  obtain ⟨Z,z,q⟩ := heat_limit cuts c h.toHeat s a bound
  obtain ⟨w,v⟩ := all_cuts (by linarith : 0 < r) cuts c z h.commLeft h.commRight
  unfold Recover insertion
  rw [w.limUnder_eq]
  exact ⟨⟨w,v⟩,q⟩

variable {ι : Type*} [Fintype ι] [Nonempty ι]

theorem two_heat [CompleteSpace R] {P : ℝ → R} {T : ι → ℝ → R} {m : ℕ}
    (p : Cuts P) (c : ∀ i, Compress P (T i)) (h : Rapid (height T) m) (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r, 1 ≤ r → ∀ L U, Factors P r L U → ∀ i,
      Recover P (T i) L U ∧ ‖insertion (T i) L U‖ ≤ C / r^(5+M) := by
  obtain ⟨A,a,b⟩ := h M
  have t := decay_pos (5+M) m
  refine ⟨heatCost A (5+M) m,by unfold heatCost; positivity,fun r s L U q i => ?_⟩
  exact insert p (c i) q s a (fun x w => (le_height T i x).trans (b x w))

end
end TargetStressDecay

#print axioms TargetStressDecay.insertion
#print axioms TargetStressDecay.Recover
#print axioms TargetStressDecay.Factors
#print axioms TargetStressDecay.insert
#print axioms TargetStressDecay.two_heat
