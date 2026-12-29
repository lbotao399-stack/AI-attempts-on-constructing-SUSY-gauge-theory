import ChargeMovement
import ChargeGraph

/-!
# Every graph bound for the global rows follows from SYM
-/
noncomputable section
open GoT
open scoped ContDiff InnerProductSpace
namespace LocalCharge
variable {T : Theory}

theorem commute_momentum (h : SYM T) (q : Row) (μ : Fin 4) :
    Commute (charge T q) (T.U.P μ) := by
  change charge T q * T.U.P μ = T.U.P μ * charge T q
  apply LinearMap.ext
  intro v
  simp only [PoincareRep.P, Module.End.mul_apply, LinearMap.smul_apply, map_smul, commute_gen h]

theorem commute_energy (h : SYM T) (q : Row) (k : ℕ) (v : T.U.smooth) :
    T.U.energy k (charge T q v) = charge T q (T.U.energy k v) := by
  have c : Commute (charge T q) (1 + T.U.P 0) :=
    (Commute.one_right _).add_right (commute_momentum h q 0)
  exact DFunLike.congr_fun (c.pow_right k).eq.symm v

theorem global_energy (h : SYM T) (q : Row) (k : ℕ) (v : T.U.smooth) :
    (graph T).p k (charge T q v) ≤ Real.sqrt T.a * (graph T).p (k+1) v := by
  have eq : T.U.energy (k+1) = T.U.energy 1 * T.U.energy k := by
    rw [PoincareRep.energy, pow_succ', PoincareRep.energy, pow_one]; rfl
  change ‖(T.U.energy k (charge T q v) : T.H)‖ ≤ Real.sqrt T.a * ‖(T.U.energy (k+1) v : T.H)‖
  rw [commute_energy h, eq]
  exact norm_at_one (algebra_of_sym h) q _

#print axioms LocalCharge.commute_momentum
#print axioms LocalCharge.commute_energy
#print axioms LocalCharge.global_energy
end LocalCharge
