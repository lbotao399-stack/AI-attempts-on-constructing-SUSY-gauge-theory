import BoundaryWords.Orders
import PairedWords.MoveOrdered
import PairedWords.MovingSample

/-! The averaged scalar is invariant under each full lattice step inside the support window. This uses the lattice spin seam and the actual integer translation of the ordered measure. -/
noncomputable section
namespace BoundaryWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open LatticeMove PairedWords ThermalWords
variable {tr : Trajectory} {μ : Fin 4} {i N k j d : ℕ}
variable {x v : E4} {φ ψ : Test} {r a : ℝ}
variable {γ : List (Fin 4)} {T : Finset (List (Fin 4))}
variable {M : ℕ → ℝ} {D : Notes tr} {z : Constants}
variable {K : Label → ℕ} {V : Label} {w p q : Word}

theorem scalar_translate (tr : Trajectory) (i N : ℕ) (c : List (Fin 4) →₀ ℂ)
    (d : Fin 4 → ℤ) (e : InBox tr i φ) (g : InBox tr i (shiftT (latticeVec tr N d) φ)) :
    averagedNumber tr i N c (shiftT (latticeVec tr N d) φ) = averagedNumber tr i N c φ := by
  rw [averagedNumber,averagedNumber,← Equiv.sum_comp (shiftSite d)]
  simp only [translated_sample d e g,Finsupp.sum]

theorem integer_step (p : NumberData D z) (i N : ℕ) (d : Fin 4 → ℤ) (w : Word)
    (e : ∀ a ∈ w, InBox tr i a.2)
    (g : ∀ a ∈ w, InBox tr i (shiftT (latticeVec tr N d) a.2)) :
    wordO D.R D.z i N (shiftList (latticeVec tr N d) w) = wordO D.R D.z i N w := by
  apply ordered_translate D.R i N d _ _ e g
  intro a ha
  rw [p.scalar,p.scalar]
  exact scalar_translate tr i N _ d (e a ha) (g a ha)

theorem twice_delta (tr : Trajectory) (μ : Fin 4) (N : ℕ) :
    latticeVec tr N (fun ν => if μ = ν+1 then -1 else 0) = 2 • PairedWords.delta tr μ N := by
  ext ν
  rw [vec_apply,sub_add_cancel,PiLp.smul_apply,PairedWords.delta,normal_apply]
  by_cases e : μ = ν
  · simp [e]
    ring
  · simp [e]

theorem successive_shifts (u v : E4) (φ : Test) : shiftT u (shiftT v φ) = shiftT (u+v) φ := by
  ext x
  change φ (x-u-v) = φ (x-(u+v))
  rw [sub_sub]

#print axioms BoundaryWords.scalar_translate
#print axioms BoundaryWords.integer_step
#print axioms BoundaryWords.twice_delta
#print axioms BoundaryWords.successive_shifts

end BoundaryWords
end
