import ChargeLimit.CutoffParity
import ChargeLimit.LatticeCompact

/-! The original normalized correlations vanish identically, including
on diagonals, for an odd number of field-strength letters. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped Topology SchwartzMap
namespace ChargeLimit.Finite
open Physical Ordered
variable {k : ℕ} {N : ℕ+} {Z : Matrix Paper.Field Paper.Field ℂ}

def letters (Z : Matrix Paper.Field Paper.Field ℂ) (l : Fin k → Paper.Field)
    (x : Fin k → Lattice N) (U : GaugeField (N*2)) : Grassmann N :=
  (List.ofFn fun j => mixed Z (x j) U (l j)).prod

def wordSign (l : Fin k → Paper.Field) : ℂ := ∏ j, sign (parity (l j))

lemma flip_letters (h : Graded Z) (l : Fin k → Paper.Field) (x : Fin k → Lattice N)
    (U : GaugeField (N*2)) : flip N (letters Z l x U) = wordSign l • letters Z l x U := by
  simp only [letters,wordSign,map_list_prod,List.map_ofFn]
  exact scalar_prod (fun i => flip_mixed h (x i) U (l i))

theorem berezin_odd (h : Graded Z) {l : Fin k → Paper.Field} (ho : wordSign l ≠ 1)
    (x : Fin k → Lattice N) (U : GaugeField (N*2)) (B : FieldOp N) :
    berezin (gaussian B * letters Z l x U) = 0 := by
  have e := flip_berezin (gaussian B * letters Z l x U)
  rw [map_mul,flip_gaussian,flip_letters h,mul_smul_comm,map_smul,smul_eq_mul] at e
  exact (mul_eq_zero.mp ((sub_mul _ _ _).trans
    (by rw [one_mul,e,sub_self]))).resolve_left (sub_ne_zero.mpr ho)

theorem odd_vanishes (h : Graded Z) {l : Fin k → Paper.Field} (ho : wordSign l ≠ 1)
    (a β : ℝ) (c : SU2 → ℝ) (f : Points k → ℂ) :
    latticeCorrelation (N:=N) a β c Z l f = 0 := by
  refine Finset.sum_eq_zero fun x _ => ?_
  have hh : latticeIntegral β c (letters Z l x) = 0 := by
    refine integral_eq_zero_of_ae (Eventually.of_forall fun U => ?_)
    simp only [berezin_odd h ho,mul_zero,Pi.zero_apply]
  change _ * (latticeIntegral β c (letters Z l x) / _) = 0
  rw [hh,zero_div,mul_zero]

theorem table_odd {L : Regulators} (h : L.Converges) {l : Fin k → Paper.Field}
    (ho : wordSign l ≠ 1) (f : 𝓢(Points k,ℂ)) (hf : TimeOrdered f) :
    L.table.get l f = 0 :=
  tendsto_nhds_unique (h.limit l f hf) (tendsto_const_nhds.congr fun m =>
    (odd_vanishes (N:=L.N m) (h.parity m) ho _ _ _ _).symm)

end ChargeLimit.Finite
