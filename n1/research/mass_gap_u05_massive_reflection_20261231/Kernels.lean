import MassBridge.CommonLimit

/-! A paired row records insertion on the right and conjugate insertion on the left. The kernel need not be Hermitian at finite cutoff. -/
noncomputable section
namespace MassBridge
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory GoT LatticeGap
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact
open LatticeDag.Exchange PairedWords BoundaryWords LatticeMove
variable {tr : Trajectory} {i N k l : ℕ} {μ : Fin 4} {δ : ℝ}
variable {D : Notes tr} {W : Fin k → Word} {z : Constants}
variable {V : Label} {w : Word}
open LatticeDag.Symmetry LatticeDag.OneMap
variable {R : Renormalization tr} {y : ℕ → ℕ → Label → Test → ℂ}
open XuGap.CommonOS
variable {f g : Fin k → Test}
variable {ρ ε : ℝ} {X : ArrayOf Label} {G : Set Label} {p c : ℕ → ℕ}
variable {H : ℕ → Word → Word → ℂ} {U : Fin l → Word} {a : Fin k → ℂ} {b : Fin l → ℂ}

abbrev ProbePair := (ℕ → Word → ℂ) × (ℕ → Word → ℂ)

def rowPair (H : ℕ → Word → Word → ℂ) (w : Word) : ProbePair :=
  (fun N z => H N z w, fun N z => star (H N w z))

def combination (H : ℕ → Word → Word → ℂ) (W : Fin k → Word) (a : Fin k → ℂ) :=
  ∑ j, a j • rowPair H (W j)

theorem right_sum (H : ℕ → Word → Word → ℂ) (W : Fin k → Word)
    (a : Fin k → ℂ) (N : ℕ) (z : Word) :
    (combination H W a).1 N z = ∑ j, a j * H N z (W j) := by
  simp only [combination,rowPair,Prod.fst_sum,Prod.smul_fst,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul]

theorem left_sum (H : ℕ → Word → Word → ℂ) (W : Fin k → Word)
    (a : Fin k → ℂ) (N : ℕ) (z : Word) :
    star ((combination H W a).2 N z) = ∑ j, star (a j) * H N (W j) z := by
  simp only [combination,rowPair,Prod.snd_sum,Prod.smul_snd,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul,star_sum,star_mul,star_star]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

#print axioms MassBridge.ProbePair
#print axioms MassBridge.rowPair
#print axioms MassBridge.combination
#print axioms MassBridge.right_sum
#print axioms MassBridge.left_sum

end MassBridge
end
