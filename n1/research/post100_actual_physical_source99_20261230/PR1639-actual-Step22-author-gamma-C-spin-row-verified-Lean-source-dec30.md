Strict PASS exact actual author concrete free spin kernel, OpenAI /root/paper_cold2. Current author27e9295f60f2bcca02b44dc58fb68e3fd0c91de9 Step02 blob05b9b49bd9aad357d41816d2670d6ebcc51a69f3, Symmetry blob1f877ca29e8b6266f3a345859153cde3827a2c0d both exactly match original pinned compiled baseline (local git hash-object verified). Source t06-uv20/donor/Step22AuthorSpinKernelMinimal.lean SHA234197f8a94e7f7533d6ff621306a6359914a5652b349da3386a90b4cd99f4b7, olean6786be849a07c4bd3abc5795a90b69c15025bef41e9bd799dc6673ba37ae665c, log5a49a37e55f00e46703ec548834a988c89d7773e6a39aef292dfa1024210e8ee. Lean4.32.0 commit8c9756b28, import Paper.Symmetry only (actual gamma/C definitions), exact pinned shared project/Mathlib package paths, one thread, --trust=0 -DwarningAsError=true -DmaxHeartbeats=1000000 timeout180s. EXIT0. Axiom reports exactly:
'Paper.author_magnetic_spin_row' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper.author_charge_inverse' depends on axioms: [propext, Classical.choice, Quot.sound]
Actual C inverse is −C; actual explicit row u=(1,0,0,1) gives temporal free spin contraction u^T gamma3 C^-1 u=2. Combined with verified exact free color kernel in companion note 15:39:29, this is a genuine concrete source-matched finite free composite Wick obstruction, NOT native derivation of interacting continuum/sector or full Step22. Failed combined/Target wrapper are NOT receipts. Literal Field.strength per actual Target definition is fermionic; finite strength/source antisymmetry and linear-combination transfer separate.

Source:
```lean
import Paper.Symmetry

namespace Paper
open Matrix Complex
noncomputable section
set_option simprocs false

/-- Exact inverse of the literal author Majorana matrix. -/
theorem author_charge_inverse :
    chargeConj * (-chargeConj) = 1 ∧ (-chargeConj) * chargeConj = 1 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [chargeConj,Matrix.mul_apply,Fin.sum_univ_four,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail,Function.comp_apply]

/-- A concrete row of the literal author's spinor strength labels,
with components 0 and 3. Its same-row time-axis free contraction is
nonzero in the exact author Euclidean gamma/C basis. -/
def magneticSpinRow : Fin 4 → ℂ := ![1,0,0,1]

theorem author_magnetic_spin_row :
    ∑ i : Fin 4, ∑ j : Fin 4,
      magneticSpinRow i * (gamma 3 * (-chargeConj)) i j * magneticSpinRow j = 2 := by
  have K : gamma 3 * (-chargeConj) =
      (!![0,0,0,1;0,0,-1,0;0,-1,0,0;1,0,0,0] : Matrix (Fin 4) (Fin 4) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [gamma,chargeConj,Matrix.mul_apply,Fin.sum_univ_four,Matrix.cons_val_two,
        Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail,Function.comp_apply]
  rw [K]
  norm_num [magneticSpinRow,Fin.sum_univ_four,Matrix.cons_val_two,Matrix.cons_val_three,
    Matrix.vecHead,Matrix.vecTail,Function.comp_apply]



end
end Paper
#print axioms Paper.author_magnetic_spin_row
#print axioms Paper.author_charge_inverse

````