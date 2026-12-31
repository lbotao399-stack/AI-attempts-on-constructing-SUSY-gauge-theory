import ActualBilinearCorrelation

/-! The actual microscopic two-slot contact coefficient in the original C_o
convention. This explicitly evaluates the ordered auxiliary pair rule appearing
in occupied_words (2)--(3) and Paper.Bilinear.pair_average. We construct its
polynomial representative and do not assume that it equals the complete
occupied/graded source after arbitrary marked integration steps. -/
namespace Step17Source.Bilinear
open Paper Matrix Complex MeasureTheory
noncomputable section

/-- Original-basis pair contraction coefficient: note the reversed q,p order
in the auxiliary Gaussian pair averaging formula. Site/color diagonality is
the actual `Paper.onSpin` convention. -/
def pairContact {N : ℕ+} (p q : Paper.Component N) : ℂ :=
  Paper.onSpin originalCharge q p

/-- The actual one-field centered two-slot coefficient before physical
normalization. This is a polynomial representative of the degree-two
auxiliary average, not a fresh gauge measure or a Wick inverse of D. -/
def pairWithContact {N : ℕ+} (p q : Paper.Component N) : Paper.Grassmann N :=
  Paper.gluino p * Paper.gluino q + pairContact p q • (1 : Paper.Grassmann N)

/-- The exact auxiliary Gaussian contraction on the same site and color:
with C_o (not C_t) in both factors, each chiral pair yields −6. -/
theorem original_contact_six (u : Bool) :
    ∑ α, ∑ β, ∑ _a : Fin 3, (originalCharge * chiralProjector u) α β * originalCharge β α = -6 := by
  have e : ∀ α β, (originalCharge * chiralProjector u) α β =
      !![0,(if u then -1 else 0 : ℂ),0,0;
         (if u then 1 else 0 : ℂ),0,0,0;
         0,0,0,(if u then 0 else 1 : ℂ);
         0,0,(if u then 0 else -1 : ℂ),0] α β := by
    intro α β
    fin_cases α <;> fin_cases β <;> cases u <;>
      simp [originalCharge, chiralProjector, Paper.gammaFive, Matrix.mul_apply,
        Fin.sum_univ_four, Matrix.one_apply] <;> norm_num
  simp only [e]
  cases u <;> simp [Fin.sum_univ_four, originalCharge] <;> norm_num

/-- Exact source-level contact cancellation for either of the two bilinear
labels. No division by the physical vacuum is used in deriving −6. -/
theorem originalCenteredBilinear_pair {N : ℕ+} (x : Paper.Lattice N) (u : Bool) :
    originalCenteredBilinear x u = ∑ α, ∑ β, ∑ a : Fin 3,
      (originalCharge * chiralProjector u) α β • pairWithContact (x,α,a) (x,β,a) := by
  unfold originalCenteredBilinear pairWithContact pairContact
  simp only [smul_add, smul_smul, Finset.sum_add_distrib]
  have hC : ∀ (α β : Fin 4) (a : Fin 3),
      Paper.onSpin (N:=N) originalCharge (x,β,a) (x,α,a) = originalCharge β α := by
    intro α β a
    simp [Paper.onSpin]
  simp only [hC, ← Finset.sum_smul, original_contact_six]
  have hs : (-6:ℂ) • (1:Paper.Grassmann N) = -(6 • (1:Paper.Grassmann N)) := by
    rw [neg_smul, ← Nat.cast_smul_eq_nsmul ℂ]
    norm_num
  rw [hs, sub_eq_add_neg]

/-- A genuinely separated pair of spin sites has no auxiliary local cross
contact (this is not independence of interacting or conditional fields). -/
theorem pairContact_distinct_sites {N : ℕ+} (p q : Paper.Component N) (h : p.1 ≠ q.1) :
    pairContact p q = 0 := by
  simp [pairContact, Paper.onSpin, Ne.symm h]

/-- The concrete degree-one two-field source row, with all original coefficient
phases and explicit contact retained before the integral. -/
def pairSourceRow {N : ℕ+} (Z : Matrix Paper.Field Paper.Field ℂ)
    (x : Paper.Lattice N) (u : Bool) : Paper.Grassmann N :=
  ∑ v : Bool, Z (.bilinear u) (.bilinear v) •
    (∑ α, ∑ β, ∑ a : Fin 3,
      (originalCharge * chiralProjector v) α β • pairWithContact (x,α,a) (x,β,a))

theorem pairSourceRow_eq {N : ℕ+} (Z : Matrix Paper.Field Paper.Field ℂ)
    (x : Paper.Lattice N) (u : Bool) :
    pairSourceRow Z x u = originalRenormalizedBilinear Z x u := by
  unfold pairSourceRow originalRenormalizedBilinear
  simp_rw [← originalCenteredBilinear_pair]

/-- Literal actual degree-one normalized correlation in its correct pair source
form, for ANY test (hence in particular strict-time compact tests at degree 1).
The same Z and integrated denominator are used for both chiral labels. -/
theorem actual_bilinear_onePoint {N : ℕ+} (a β : ℝ) (c : Paper.SU2 → ℝ)
    (Z : Matrix Paper.Field Paper.Field ℂ) (hZ : BilinearBlock Z) (u : Bool)
    (f : (Fin 1 → Paper.Space) → ℂ) :
    Paper.latticeCorrelation (N:=N) a β c Z (fun _ : Fin 1 => .bilinear u) f =
      ∑ x : Fin 1 → Paper.Lattice N, (a:ℂ)^4 * f (fun j => Paper.position a (x j)) *
        (originalIntegral β c (fun _ => pairSourceRow Z (x 0) u) /
          originalIntegral (N:=N) β c (fun _ => 1)) := by
  rw [latticeCorrelation_bilinear_basis a β c Z hZ (fun _ => u)]
  unfold originalBilinearCorrelation
  apply Finset.sum_congr rfl
  intro x hx
  simp only [Nat.mul_one, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
  rw [pairSourceRow_eq]

#print axioms original_contact_six
#print axioms originalCenteredBilinear_pair
#print axioms pairContact_distinct_sites
#print axioms pairSourceRow_eq
#print axioms actual_bilinear_onePoint
end
end Step17Source.Bilinear
