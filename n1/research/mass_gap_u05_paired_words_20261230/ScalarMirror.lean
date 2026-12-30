import PairedWords.CoefficientStar

/-! The lattice jet reading has exact conjugation on the translated grid without a box-edge assumption. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT MeasureTheory
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact LatticeDag.ChargeWitness
variable {tr : Trajectory} {k : ℕ}
variable {D : Notes tr} {i : ℕ} {μ : Fin 4} {δ : ℝ} {p q u v w : Word} {A : Set Label}
open scoped ComplexConjugate
variable {𝒰 : Ultrafilter ℕ}
variable {R : ℝ} {V : Label} {f : Test} {v : E4}
open LatticeMove
variable {s : Direction} {N m : ℕ} {z : ScalarMap}
open TwistedVacuum
variable {n : ℕ} [NeZero n]

theorem sample_star (K : TableFamily tr) (D : Notes tr)
    (h : (K i N).Mirror μ V (D.θ μ V)) :
    GridStar (resetScalar D (sampleScalar K)) i N μ V := by
  intro f
  simp only [resetScalar,sampleScalar,h.orders,map_mul,map_sum,map_pow,Complex.conj_ofReal]
  congr 1
  rw [← Equiv.sum_comp (planePerm (μ-1))]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun γ hγ => ?_
  change (K i N).entry (D.θ μ V) (reflect (μ-1) x) γ * profile γ _ (tr.pos i N (reflect (μ-1) x)) = _
  rw [h.entry x γ hγ,derivative_mirror,mul_mul_mul_comm,LatticeDag.Symmetry.sign_sq,one_mul]

#print axioms PairedWords.sample_star

end PairedWords
end
