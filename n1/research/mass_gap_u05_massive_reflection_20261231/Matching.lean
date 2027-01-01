import MassBridge.Kernels

/-! Matching the two linear readings preserves every quadratic form, with the same coefficients at every cutoff. -/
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

def mixed (H : ℕ → Word → Word → ℂ) (N : ℕ)
    (W : Fin k → Word) (a : Fin k → ℂ) (U : Fin l → Word) (b : Fin l → ℂ) :=
  ∑ x, ∑ y, star (a x) * b y * H N (W x) (U y)

theorem mixed_right (H : ℕ → Word → Word → ℂ) (N : ℕ)
    (W : Fin k → Word) (a : Fin k → ℂ) (U : Fin l → Word) (b : Fin l → ℂ) :
    mixed H N W a U b = ∑ j, star (a j) * (combination H U b).1 N (W j) := by
  simp only [mixed,right_sum,Finset.mul_sum,mul_assoc]

theorem mixed_left (H : ℕ → Word → Word → ℂ) (N : ℕ)
    (W : Fin k → Word) (a : Fin k → ℂ) (U : Fin l → Word) (b : Fin l → ℂ) :
    mixed H N W a U b = ∑ j, star ((combination H W a).2 N (U j)) * b j := by
  simp only [mixed,left_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem match_quadratic (e : combination H W a = combination H U b) (N : ℕ) :
    quadratic a (fun x y => H N (W x) (W y)) =
      quadratic b (fun x y => H N (U x) (U y)) := by
  change mixed H N W a W a = mixed H N U b U b
  calc
    _ = mixed H N W a U b := by rw [mixed_right,mixed_right H N W a U,e]
    _ = _ := by rw [mixed_left,mixed_left H N U b U,e]

#print axioms MassBridge.mixed
#print axioms MassBridge.mixed_right
#print axioms MassBridge.mixed_left
#print axioms MassBridge.match_quadratic

end MassBridge
end
