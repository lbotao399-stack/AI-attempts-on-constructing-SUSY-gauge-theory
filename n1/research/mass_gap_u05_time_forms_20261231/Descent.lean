import TimeForms.Canonical

/-! Transfer the two label conditions and every finite quadratic form modulo the point null space. -/
noncomputable section
namespace TimeForms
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
variable {u v : Word} {p c : ℕ → ℕ} {B : ℕ → Schwinger} {S : Schwinger}
variable {G : Set Label}
open MassBridge
variable {o : FieldNodes.Ops} {P : FieldNodes.Points}
variable {σ : Trajectory} {T : Renormalization σ} {s t M : ℝ}
variable {K : Set ℝ} {f : Fin k → Test} {A : Fin k → Label} {d : Fin k → ℝ}
variable {x : Fin k → E4} {ε : ℝ}
open LatticeDag.ChargeWitness
variable {Q : LatticeGap.Programme} {E : FieldNodes.Euclid Q} {y₀ : E4}
variable {o' : FieldNodes.Ops} {C : ℝ}

theorem agreesMod.involution (e : agreesMod o' o P) (h : FieldNodes.ReflectionClauses S P o') (V : Label) :
    o.star (o.star V) - V ∈ FieldNodes.null P := by
  have q := h.null_star _ (e V)
  rw [map_sub] at q
  have t := (FieldNodes.null P).sub_mem ((FieldNodes.null P).sub_mem (h.star_star V) q)
    (e (o.star V))
  convert t using 1
  abel

theorem replace_bra (a : FieldNodes.PointClauses S P o) (e : agreesMod o' o P)
    (m : Agrees o' D) (r : FieldNodes.Reflected o u v)
    (h : FieldNodes.Ordered (reflW D.θ 0 u ++ w)) :
    FieldNodes.val S (v ++ w) = FieldNodes.val S (reflW D.θ 0 u ++ w) :=
  (equivalent a h (same_suffix (pair_marks e (reflected m u) r) w)).symm

theorem replace_form (a : FieldNodes.PointClauses S P o) (e : agreesMod o' o P)
    (m : Agrees o' D) (h : FieldNodes.ReflectionClauses S P o')
    (c : Fin k → ℂ) (F F' : Fin k → FieldNodes.Wd) (p : ∀ j, FieldNodes.Positive (F j))
    (r : ∀ j, FieldNodes.Reflected o (F j) (F' j)) :
    0 ≤ (FieldNodes.form S c c F' F).re := by
  let G := fun j => reflW D.θ 0 (F j)
  have y : FieldNodes.form S c c F' F = FieldNodes.form S c c G F := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [replace_bra a e m (r i) (time_doubled D (p i) (p j))]
  rw [y]
  exact h.positive k c F G p fun j => reflected m _

#print axioms TimeForms.agreesMod.involution
#print axioms TimeForms.replace_bra
#print axioms TimeForms.replace_form

end TimeForms
end
