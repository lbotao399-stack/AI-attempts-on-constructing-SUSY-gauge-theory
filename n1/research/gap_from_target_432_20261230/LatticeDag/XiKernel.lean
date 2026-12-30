import BalanceGenerator
import GoT.Proof.StaticField

/-! A rotation by `4π` acts trivially on labels. (The rest of the module of the same name in `lattice_gap_dag_20261229` is not used here.) -/

noncomputable section

open Matrix GoT GoT.Theory

namespace LatticeDag.Xi

variable {T : Theory}

theorem par_par (V : T.L) : T.par (T.par V) = V := by
  rw [Theory.par, ← Module.End.mul_apply, ← map_mul]
  have : ((-1, -1) : SL2 × SL2) * (-1, -1) = 1 := by ext <;> simp
  rw [this]; simp

end LatticeDag.Xi
