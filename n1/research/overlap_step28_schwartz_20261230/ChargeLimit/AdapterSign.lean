import ChargeLimit.AdapterExtract
import ChargeLimit.AdapterWitness

/-! The opposite conversion fails on a positive-density configuration in every spin channel. -/
noncomputable section
open Paper Matrix
open scoped Topology
namespace ChargeLimit.Adapter
open Equation (Edge Mark flow spot turn score coarse)
variable {N : ℕ+} {x : Lattice N} {i : Fin 4} {a : Fin 3}
  {U : GaugeField (N*2)} {β : ℝ} {c : SU2 → ℝ}

theorem match_row (β : ℝ) (hc : IsCutoff c) (x : Lattice N) (α : Fin 4)
    (U : GaugeField (N*2)) :
    schedule β hc x α U =
      row x α (fun i a => ward β (wilsonFamily N β hc) x i a U) := by
  simp only [schedule,Equation.average,original,row,ward,← Finset.sum_add_distrib,
    Finset.smul_sum,← add_smul,smul_smul,Complex.ofReal_mul,Complex.ofReal_div,
    Complex.ofReal_add,Complex.ofReal_ofNat]
  simp only [div_eq_mul_inv,one_mul,mul_assoc]

theorem sign (hc : IsCutoff c) (hb : 0 < β) (x : Lattice N) :
    ∃ U : GaugeField (N*2), 0 < wilsonWeight β c U ∧ Regular (fermionLinks U) ∧
      ∀ α : Fin 4, (4/(β:ℂ):ℂ) • (Equation.linkRow β hc x α U - correction x α U) ≠
        (-2:ℂ) • schedule β hc x α U := by
  obtain ⟨U,hp,hr,hw,_⟩ := witness hc hb x 0 0
  refine ⟨U,hp,hr,fun α => ?_⟩
  rw [normalized,match_row]
  have hn := detected x α (fun i a => ward β (wilsonFamily N β hc) x i a U)
    (i:=0) (a:=0) hw.ne'
  intro h
  have hz := sub_eq_zero.mpr h
  rw [← sub_smul,smul_eq_zero] at hz
  exact hn (hz.resolve_left (by norm_num))

end ChargeLimit.Adapter
