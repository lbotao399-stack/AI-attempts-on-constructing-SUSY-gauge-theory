import TimeForms.Turns

/-! Site and link shifts are periodic. Observable substitution changes by parity. -/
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
variable {n : ℕ} [NeZero n]

def roll (n : ℕ) [NeZero n] (d : ℤ) : LatticeMove.Move n := LatticeMove.translate (ray d)

theorem cfg_period (d : ℤ) (U : Config n) :
    (roll n (d + n)).cfg U = (roll n d).cfg U := by
  funext l
  simp only [LatticeMove.Move.cfg,roll,ray_period]

theorem sub_period (d : ℤ) (Y : Obs n) :
    (roll n (d + n)).sub Y = twist n ((roll n d).sub Y) := by
  induction Y using FreeAlgebra.induction with
  | grade0 r => simp
  | grade1 j =>
    have he : (roll n (d + n)).slot j = (roll n d).slot j :=
      Prod.ext (ray_period d j.1) rfl
    simp only [LatticeMove.Move.sub,subst,FreeAlgebra.lift_ι_apply,he,map_smul,twist_slot]
    simp only [roll,ray_sign,neg_smul,smul_neg]
  | add a b h g => simp only [map_add,h,g]
  | mul a b h g => simp only [map_mul,h,g]

theorem seam_expect (β m : ℝ) (d : ℤ) (X Y : Config n → Obs n) :
    expect β m (fun U => (roll n (d + n)).sub (X ((roll n (d + n)).cfg U)) *
        (roll n d).sub (Y ((roll n d).cfg U))) = expect β m (fun U => Y U * X U) := by
  rw [← (roll n (d + n)).expect_move β m (fun U => Y U * X U)]
  simp only [cfg_period,map_mul]
  refine Eq.trans ?_ (trace_expect β m (fun U => (roll n (d + n)).sub (X ((roll n d).cfg U)))
    (fun U => (roll n (d + n)).sub (Y ((roll n d).cfg U))))
  congr 1
  funext U
  conv_rhs => enter [2]; rw [sub_period]
  have ht (a : Obs n) : twist n (twist n a) = a := by
    induction a using FreeAlgebra.induction with
    | grade0 r => simp
    | grade1 j => simp only [twist_slot,map_neg,neg_neg]
    | add a b h g => simp only [map_add,h,g]
    | mul a b h g => simp only [map_mul,h,g]
  rw [ht]

#print axioms TimeForms.roll
#print axioms TimeForms.cfg_period
#print axioms TimeForms.sub_period
#print axioms TimeForms.seam_expect

end TimeForms
end
