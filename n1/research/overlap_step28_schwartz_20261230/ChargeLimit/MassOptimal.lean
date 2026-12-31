import ChargeLimit.MassIntegral
import ChargeLimit.MinorSmear

/-! A single finite-volume upper bound for the original, massless
expectations. Take the infimum over all positive comparison masses,
including the old Wilson estimate as an endpoint. -/
noncomputable section
open Paper Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace ChargeLimit.MassBound
variable {n : Type} [Fintype n] [DecidableEq n] {N : ℕ+}
open Minor Contact ChargeLimit.Finite Ordered MeasureTheory Filter
open scoped Topology SchwartzMap
variable {β : ℝ} {c : SU2 → ℝ} {U : GaugeField (N*2)} {k : ℕ}

def offer (N : ℕ+) (β : ℝ) (c : SU2 → ℝ) (Z : MatrixZ) (l : Fin k → Paper.Field) (t : ℝ) :=
  ratio N β c (t^2) * bill t⁻¹ Z l

def optimal (N : ℕ+) (β : ℝ) (c : SU2 → ℝ) (Z : MatrixZ) (l : Fin k → Paper.Field) :=
  sInf (offer N β c Z l '' Set.Ioc 0 1)

variable {Z : MatrixZ} {l : Fin k → Paper.Field}

lemma offer_nonneg (N : ℕ+) (β : ℝ) (hc : IsCutoff c) (Z : MatrixZ) (l : Fin k → Paper.Field)
    {t : ℝ} (ht : t ∈ Set.Ioc (0:ℝ) 1) : 0 ≤ offer N β c Z l t :=
  mul_nonneg (zero_le_one.trans (range_ratio N β hc (allowed ht.1 ht.2)).1)
    (bill_nonneg (inv_pos.mpr ht.1).le _ _)

lemma lower {d : ℝ} (hd : ∀ t ∈ Set.Ioc (0:ℝ) 1, d ≤ offer N β c Z l t) :
    d ≤ optimal N β c Z l := by
  apply le_csInf (show (offer N β c Z l '' Set.Ioc 0 1).Nonempty from
    ⟨_,1,⟨zero_lt_one,le_rfl⟩,rfl⟩)
  rintro _ ⟨t,ht,rfl⟩
  exact hd t ht

lemma optimal_nonneg (N : ℕ+) (β : ℝ) (hc : IsCutoff c) (Z : MatrixZ) (l : Fin k → Paper.Field) :
    0 ≤ optimal N β c Z l := lower fun _ => offer_nonneg N β hc Z l

lemma upper (hc : IsCutoff c) {t : ℝ} (ht : t ∈ Set.Ioc (0:ℝ) 1) :
    optimal N β c Z l ≤ offer N β c Z l t := by
  refine csInf_le ⟨0,?_⟩ ⟨t,ht,rfl⟩
  rintro _ ⟨s,hs,rfl⟩
  exact offer_nonneg N β hc Z l hs

theorem improves (N : ℕ+) (β : ℝ) (hc : IsCutoff c) (Z : MatrixZ) (l : Fin k → Paper.Field) :
    optimal N β c Z l ≤ majorant N β c Z l := by
  refine (upper hc (t:=1) ⟨zero_lt_one,le_rfl⟩).trans_eq ?_
  rw [offer,one_pow,inv_one,bill_one,ratio_one,majorant]

theorem labels (β : ℝ) (hc : IsCutoff c) (Z : MatrixZ) (l : Fin k → Paper.Field)
    (x : Fin k → Lattice N) : ‖expectation β c (letters Z l x)‖ ≤ optimal N β c Z l :=
  lower fun _ ht => normalized hc ht.1 ht.2
    (fun _ hu => words (inv_pos.mpr ht.1).le hc hu Z l x)

end ChargeLimit.MassBound
