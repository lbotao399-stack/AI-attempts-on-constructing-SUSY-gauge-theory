import ActualOldHistoryPhysicalStationary432
import ActualOldHistoryPhysicalAPColorPrice432

/-! Actual normalized Pauli curvature coordinate compact
bound on every physical SU2 loop. This is the numerical
primitive in the literal measured stationary degree bank.
Source-only, no fake curvature profile. -/
namespace Step17Source.Occupied.Marked
open scoped BigOperators Matrix
open Matrix
noncomputable section

theorem actualOldStationaryUnitaryEntryBound432 {d:ℕ}
    (A:Matrix (Fin d) (Fin d) ℂ)(h:A∈unitaryGroup (Fin d) ℂ)(a b:Fin d):
    ‖A a b‖≤1:=
  entry_norm_bound_of_unitary h a b

theorem actualOldStationaryIPauliUnitary432(a:Fin 3):
    (Complex.I • Paper.pauli a)∈unitaryGroup (Fin 2) ℂ:=by
  rw [mem_unitaryGroup_iff]
  ext i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    simp [Paper.pauli,Matrix.mul_apply,Fin.sum_univ_two,Matrix.star_apply,Matrix.one_apply] <;> ring

theorem actualOldStationaryPaperCurvatureBound432(u:Paper.SU2)(a:Fin 3):
    |actualStationaryPaperCurvature u a|≤1:=by
  let B:= (Complex.I • Paper.pauli a)*u.val
  have hB:B∈unitaryGroup (Fin 2) ℂ:=
    mul_mem (actualOldStationaryIPauliUnitary432 a) (mem_specialUnitaryGroup_iff.mp u.property).1
  have htr:‖Matrix.trace B‖≤2:=by
    unfold Matrix.trace Matrix.diag
    calc
      _≤∑i:Fin 2,‖B i i‖:=norm_sum_le _ _
      _≤∑_:Fin 2,(1:ℝ):=Finset.sum_le_sum(fun i _=>actualOldStationaryUnitaryEntryBound432 B hB i i)
      _=2:=by simp
  have hre:|(Matrix.trace B).re|≤2:=(Complex.abs_re_le_norm _).trans htr
  unfold actualStationaryPaperCurvature
  change |-(1/2:ℝ)*(Matrix.trace B).re|≤1
  rw [abs_mul]
  norm_num
  linarith

theorem actualOldStationaryBasedValueBound432 {N:ℕ+}
    (U:Paper.GaugeField N)(x:Paper.Lattice N)(p:ActualStationaryBasedCurvature)(a:Fin 3)
    (hs:|p.sign|≤1):
    ‖actualStationaryBasedValue U x p a‖≤1:=by
  unfold actualStationaryBasedValue
  rw [norm_mul,Complex.norm_real,Complex.norm_real]
  have hsign:|(p.sign:ℝ)|≤1:=by exact_mod_cast hs
  exact (mul_le_mul hsign (actualOldStationaryPaperCurvatureBound432 _ a) (abs_nonneg _) (by norm_num)).trans (by norm_num)

end
end Step17Source.Occupied.Marked
