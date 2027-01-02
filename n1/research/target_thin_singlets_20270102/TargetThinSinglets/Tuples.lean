import TargetThinSinglets.Weave
import TargetThinSinglets.Support

/-! Reassembly of the near part without moving fitted coefficients. -/

namespace TargetThinSinglets
noncomputable section
open Finset Filter MeasureTheory Paper TargetMassCoefficients
open TargetCenteredSusceptibility DoubledMassTarget DoubledMassNativePhase
open DoubledMassNativeJets DoubledMassNativeIntegrability DoubledMassNativeReparam
open TargetBilinearContacts TargetThinOrders TargetThinPolynomials TargetReconstruction
open scoped Matrix.Norms.L2Operator Topology ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ} {Z : Matrix Paper.Field Paper.Field ℂ}
variable {p : ℕ → ℝ} {K : ℕ → ℕ → ℕ+} {β' : ℕ → ℕ → ℝ} {m n : ℕ}
  {F : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ} {X : RawArray p K F}
variable {r : ℕ → Bool → ℂ}
variable {d h : ℝ} {j : ℕ}
open Classical
def cluster (N : ℕ+) (a : ℝ) (hd : 0 < d) (hh : 0 < h) (j : ℕ) : Grassmann N :=
  ∑ t : Fin j → Tile hd hh with ¬ clear t, packet N a t

theorem remainder_read (X : RawArray p K F) (hc : IsCutoff c)
    (hp : 0 < p m) (hh : 0 < h) (n : ℕ)
    (hz : Blocks (F m n)) (hr : recovery (F m n) (r n)) (j : ℕ) :
    remainder X c β' hp hh r j n =
      TargetCenteredSusceptibility.read (K m n) (β' m n) c hc
        (cluster (K m n) (p m / K m n) hp hh j) := by
  unfold remainder part cluster
  rw [map_sum, Finset.sum_filter, ← Equiv.sum_comp (weave hp hh j),
    Fintype.sum_prod_type,Finset.sum_filter]
  refine sum_congr rfl fun t _ => ?_
  by_cases g : clear t
  · have a (u : Fin j → Bool) : apart (weave hp hh j (t,u)) := g
    simp [a,g]
  · have a (u : Fin j → Bool) : ¬ apart (weave hp hh j (t,u)) := g
    simp only [if_pos g,if_pos (a _)]
    exact assembled X hc t n hz hr

end
end TargetThinSinglets

#print axioms TargetThinSinglets.cluster
#print axioms TargetThinSinglets.remainder_read
