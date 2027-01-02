import XuGap.ActualU03TrajectoryPacket948
import XuGap.PhysicalIntegral

/-!
Source candidate; strict native replay pending. The field data here
is a supplied actual scalar bank, not a proof of its physical generation.
The bound and hol fields are deliberately explicit analytic obligations.
The only free correction is eliminated: it is the trace of the actual
short Hessians per site plus the actual compensated finite gauge read.
-/
noncomputable section
namespace XuGap.ActualU03LiteralScalarBankJan02
open scoped BigOperators
open Set Metric
open XuGap.ActualU03FixedTrajectory948 XuGap.ActualU03Ray948
open XuGap.ActualU03CauchyLine948 XuGap.ActualU03TrajectoryPacket948

structure ScalarRead (V : ℕ) where
  hessian : Fin V → Fin 18 → Fin 18 → ℂ
  residualRead : ℂ
  unitRead : ℂ
  unit_ne : unitRead ≠ 0

def ScalarRead.dloc {V : ℕ} (E : ScalarRead V) : ℂ :=
  (∑ o, ∑ a, E.hessian o a a) / (18 * (V : ℂ))
def ScalarRead.dq {V : ℕ} (E : ScalarRead V) : ℂ :=
  -E.residualRead / E.unitRead
def ScalarRead.delta {V : ℕ} (E : ScalarRead V) : ℂ :=
  E.dloc + E.residualRead / E.unitRead

theorem actual_delta_sign {V : ℕ} (E : ScalarRead V) :
    E.delta = E.dloc - E.dq := by
  unfold ScalarRead.delta ScalarRead.dq
  ring

theorem gauge_zero {V : ℕ} (E : ScalarRead V) :
    E.residualRead + E.dq * E.unitRead = 0 := by
  unfold ScalarRead.dq
  field_simp [E.unit_ne] <;> ring

theorem gauge_unique {V : ℕ} (E : ScalarRead V) (d : ℂ)
    (h : E.residualRead + d * E.unitRead = 0) : d = E.dq := by
  have hz := gauge_zero E
  have hm : (d-E.dq)*E.unitRead=0 := by linear_combination h - hz
  rcases mul_eq_zero.mp hm with h | h
  · exact sub_eq_zero.mp h
  · exact False.elim (E.unit_ne h)

theorem actual_compensated_log {V : ℕ} (E : ScalarRead V)
    (u β S R c : ℂ) :
    u-β*S+R = (u+c)-(β-E.delta)*S+(R-c-E.delta*S) := by ring

theorem literal_top_source (r : ActualU1FiniteRegulator)
    (q : ActualU1FiniteSourceRequest r) :
    actualU1SourceFunctional r q =
      Complex.I ^ q.degree *
      OriginalMeasure.Occupied.expectation r
        (OriginalMeasure.Occupied.weighted r
          (OriginalMeasure.Occupied.restored r)) q (fun _ => 1) Set.univ := by
  exact OriginalMeasure.Occupied.original_from_phi r q

variable {N : ℕ}
/-- Source-specific fit receiver. Not a proof of the physical generation;
the actual generated reads, their caps and line differentiability
remain premises to be discharged from the full corrected selected bank. -/
structure PhysicalReadFit (N : ℕ) where
  top : ActualU1FiniteRegulator
  x : ℂ
  m : ℕ → ℂ
  r : ℕ → ℝ
  d : ℕ → ℝ
  volume : ℕ → ℕ
  data : (b : Trial N) → (s : ℕ) → ScalarRead (volume s)
  top_volume : volume N = top.geometry.n ^ 4
  pos : ∀ s, 0 < r s
  mono : ∀ i j : ℕ, i ≤ j → r i ≤ r j
  nonnegD : ∀ j, 0 ≤ d j
  step : ∀ s : Fin (N+1), ∑ j ∈ Finset.range s.val, d j ≤ (r s-r 0)/4
  sum : ∀ s : Fin (N+1), ∑ j ∈ Finset.range s.val, d j/r (j+1) ≤ 1/400
  bound : ∀ j<N, ∀ v∈tailBox j (fun s=>centers x m s.val) (fun s=>r s.val),
      ‖(data v j).delta‖ ≤ d j
  hol : ∀ j<N, ∀ b∈box (fun s=>centers x m s.val) (fun s=>r s.val),
    ∀ b'∈box (fun s=>centers x m s.val) (fun s=>r s.val),
    ∀ t : ℝ, t∈Icc (0:ℝ) 1 → b'≠b →
      DiffContOnCl ℂ (fun z => (data (ray b b' z) j).delta)
        (ball (t:ℂ) (r (j+1)/‖b'-b‖))

def PhysicalReadFit.toOriginal (P : PhysicalReadFit N) : OriginalFit N where
  x := P.x
  m := P.m
  r := P.r
  d := P.d
  delta := fun b s => (P.data b s).delta
  pos := P.pos
  mono := P.mono
  nonnegD := P.nonnegD
  step := P.step
  sum := P.sum
  bound := P.bound
  hol := P.hol

theorem fitted_from_reads (P : PhysicalReadFit N) (δ : ℂ)
    (hδ : ‖δ‖ ≤ P.r 0/8) :
    ∃! b, b ∈ box P.toOriginal.c P.toOriginal.R ∧
      phi P.toOriginal.c δ (fun v s => (P.data v s).delta) b = b := by
  exact actual_fit P.toOriginal δ hδ

end XuGap.ActualU03LiteralScalarBankJan02
end
#print axioms XuGap.ActualU03LiteralScalarBankJan02.actual_delta_sign
#print axioms XuGap.ActualU03LiteralScalarBankJan02.gauge_zero
#print axioms XuGap.ActualU03LiteralScalarBankJan02.gauge_unique
#print axioms XuGap.ActualU03LiteralScalarBankJan02.actual_compensated_log
#print axioms XuGap.ActualU03LiteralScalarBankJan02.literal_top_source
#print axioms XuGap.ActualU03LiteralScalarBankJan02.fitted_from_reads
