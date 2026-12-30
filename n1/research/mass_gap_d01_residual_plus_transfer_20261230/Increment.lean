import MassLift.Perturb

/-! The exact ordered increment at one original slot. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag
open LatticeDag.BoundsSplit
variable {tr : Trajectory} {D : Notes tr}
open LatticeDag.Compact

def Increment (F : Word → ℂ) : Prop :=
  ∀ (u : Word) (v : E4) (p : Mark) (w : Word),
    F (u ++ shiftM v p :: w) = F (u ++ stepMark v p :: w) + F (u ++ p :: w)

theorem increment_rest {F : Word → ℂ} (h : Increment F) (p : Mark) :
    Increment (fun w => F (p :: w)) := by
  intro u v q w
  exact h (p :: u) v q w

theorem increment_slot (u : testLinear D.z) (i N : ℕ) :
    Increment (wordVal D.R D.z i N) := by
  intro a v p w
  let R := D.R
  let A := raw R D.z i N
  have good (t : Word) : (t.map A).prod ∈ Compact.Good _ :=
    good_list _ fun x hx => by
      obtain ⟨q,_,rfl⟩ := List.mem_map.1 hx
      exact raw_good _ _ _ _ q
  have e : A (shiftM v p) = A (stepMark v p) + A p := by
    have eq : shiftT v p.2 = (shiftT v p.2 - p.2) + p.2 := (sub_add_cancel _ _).symm
    change R.smear i N p.1 (shiftT v p.2) - D.z i N p.1 (shiftT v p.2) • 1 =
      A (stepMark v p) + A p
    conv_lhs => rw [eq, smear_add_right, (u i N p.1).map_add, add_smul]
    unfold A raw stepMark
    dsimp only
    abel
  simp only [whole,List.map_append,List.prod_append,List.map_cons,List.prod_cons]
  change expect _ _ ((a.map A).prod * (A (shiftM v p) * (w.map A).prod)) = _
  rw [e,add_mul,mul_add]
  exact expect_add _ _ (good_mul (good a) (good_mul (raw_good _ _ _ _ _) (good w)))
    (good_mul (good a) (good_mul (raw_good _ _ _ _ _) (good w)))

#print axioms MassLift.Increment
#print axioms MassLift.increment_rest
#print axioms MassLift.increment_slot

end MassLift
end
