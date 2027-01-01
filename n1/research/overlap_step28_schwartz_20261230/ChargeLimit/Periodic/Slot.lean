import ChargeLimit.Periodic.Blocks

/-! An operator with one momentum transfer has no volume factor. This includes the zero transfer. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.WindowBound

open Matrix
open FlatGauge (block)
open FiniteDet (copies slot)
variable {N : ℕ+} {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {X : Mat (Lattice N × I) (Lattice N × J)} {K : ℝ}
variable {σ : Equiv.Perm (Lattice N)} {Y : Lattice N → Mat I J}

def transportOp (σ : Equiv.Perm (Lattice N)) : Mat (Lattice N) (Lattice N) :=
  of fun i j => if i = σ j then 1 else 0

lemma transport_norm (σ : Equiv.Perm (Lattice N)) : ‖transportOp σ‖ = 1 := by
  apply Minor.norm_of_unitary
  ext i j
  simp [transportOp,Matrix.mul_apply,one_apply,eq_comm,mul_ite,apply_ite (starRingEnd ℂ)]

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
lemma over_transfer (σ : Equiv.Perm (Lattice N)) (Y : Lattice N → Mat I J) (a : I) (b : J) :
    block (slot σ Y) a b = transportOp σ * diagonal (fun k => Y k a b) := by
  ext i j
  simp [slot,block,mul_diagonal,transportOp,ite_mul]

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
lemma transfer_bound {a : I} {b : J} (hK : 0 ≤ K) (h : ∀ x, ‖Y x a b‖ ≤ K)
    (σ : Equiv.Perm (Lattice N)) : ‖block (slot σ Y) a b‖ ≤ K := by
  rw [over_transfer]
  refine (l2_opNorm_mul _ _).trans ?_
  rw [transport_norm,one_mul,l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg hK).mpr h

theorem slot_bound (σ : Equiv.Perm (Lattice N)) (hK : 0 ≤ K)
    (h : ∀ x a b, ‖Y x a b‖ ≤ K) :
    ‖slot σ Y‖ ≤ (Fintype.card I:ℝ) * (Fintype.card J * K) :=
  blocks_bound fun a b => transfer_bound hK (fun x => h x a b) σ

end ChargeLimit.VectorLoop.WindowBound
