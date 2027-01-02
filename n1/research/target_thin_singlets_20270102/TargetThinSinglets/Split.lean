import TargetThinSinglets.Packets

/-! The exact ordered expansion before taking real parts or norms. -/

namespace TargetThinSinglets
noncomputable section
open Finset Filter MeasureTheory Paper TargetMassCoefficients
open TargetCenteredSusceptibility DoubledMassTarget DoubledMassNativePhase
open DoubledMassNativeJets DoubledMassNativeIntegrability DoubledMassNativeReparam
open TargetBilinearContacts TargetThinOrders TargetThinPolynomials TargetReconstruction
open scoped Matrix.Norms.L2Operator Topology ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ} {Z : Matrix Paper.Field Paper.Field ℂ}
variable {p : ℕ → ℝ} {K : ℕ → ℕ → ℕ+} {β' : ℕ → ℕ → ℝ} {m n : ℕ}
  {F : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ} {X : RawArray p K F}
variable {r : ℕ → Bool → ℂ}
variable {d h : ℝ} {j : ℕ}
def term (X : RawArray p K F) (c : SU2 → ℝ) (β' : ℕ → ℕ → ℝ)
    {m : ℕ} {hp : 0 < p m} {hh : 0 < h} (r : ℕ → Bool → ℂ)
    (v : Fin j → Tag hp hh) (n : ℕ) : ℂ :=
  (∏ i, r n (v i).1 / 2) * X.value c β' m n (patched X v)

theorem expand_sample (X : RawArray p K F) (hc : IsCutoff c) (hp : 0 < p m)
    (hh : 0 < h) (hz : Blocks (F m n)) (hr : recovery (F m n) (r n)) (j : ℕ) :
    sample X c β' hp r j n = ∑ v : Fin j → Tag hp hh, term X c β' r v n := by
  rw [sample,reading X hc hp n hz hr,← smul_eq_mul,← map_smul,← smul_pow,
    ← patch_sum hp hh (K m n) (p m / K m n) hr]
  rw [expand (fun t : Tag hp hh => r n t.1 / 2)
    (fun t => deposit (K m n) (p m / K m n) (F m n) t) j, map_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [map_smul,smul_eq_mul,term,patched_read X hc v n hz]

open scoped Classical in
def part (X : RawArray p K F) (c : SU2 → ℝ) (β' : ℕ → ℕ → ℝ)
    {m : ℕ} (hp : 0 < p m) (hh : 0 < h) (r : ℕ → Bool → ℂ)
    (j : ℕ) (P : (Fin j → Tag hp hh) → Prop) (n : ℕ) : ℂ :=
  ∑ v ∈ univ.filter P, term X c β' r v n

theorem split_sample (X : RawArray p K F) (hc : IsCutoff c) (hp : 0 < p m)
    (hh : 0 < h) (hz : Blocks (F m n)) (hr : recovery (F m n) (r n)) (j : ℕ) :
    sample X c β' hp r j n = part X c β' hp hh r j apart n +
      part X c β' hp hh r j (fun v => ¬ apart v) n := by
  classical
  rw [expand_sample X hc hp hh hz hr j, part, part, sum_filter_add_sum_filter_not]

end
end TargetThinSinglets

#print axioms TargetThinSinglets.term
#print axioms TargetThinSinglets.expand_sample
#print axioms TargetThinSinglets.part
#print axioms TargetThinSinglets.split_sample
