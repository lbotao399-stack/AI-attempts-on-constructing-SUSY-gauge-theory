import PressureRatio.Scale

/-! One cutoff subsequence for every fixed tilt and every cutoff shift. The countable extraction extends RealSlopes.real_extract by an independent row index. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open VacuumShare LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift

namespace PressureRatio

variable {X : Model} {u : ℕ → ℝ} {t x H r e : ℝ} {i : ℕ} {c : ℕ → ℕ}

open Recon.Family

abbrev Limits := ℕ → ℕ → ℕ → ℂ → ℂ

def Simultaneous (X : Model) (u : ℕ → ℝ) (c : ℕ → ℕ) (D P : Limits) : Prop :=
  ∀ i, PairLimit (row X (u i)) c (D i) (P i)

theorem extract (g : Input X u) (s : ℕ → ℕ) :
    ∃ c : ℕ → ℕ, StrictMono c ∧ ∃ D P, Simultaneous X u (s ∘ c) D P := by
  obtain ⟨M,hM⟩ := row_sizes g.raw
  let T := ℕ × ℕ × ℕ × Fin 2
  let e : ℕ ≃ T := (@Denumerable.eqv _ (Classical.choice (nonempty_denumerable T))).symm
  let G : T → ℕ → ℂ → ℂ := fun a N =>
    let Y := row X (u a.1)
    ![Y.F a.2.1 (s N + a.2.2.1 * X.K), Y.FP a.2.1 (s N + a.2.2.1 * X.K)] a.2.2.2
  let B : T → ℝ := fun a => Real.exp (M * X.V a.2.1)
  have bd : ∀ a N, DifferentiableOn ℂ (G a N) (Metric.ball 0 X.R) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) X.R, ‖G a N z‖ ≤ B a := by
    rintro ⟨j,i,l,t⟩ N
    obtain ⟨f1,f2,f3⟩ := hM (u j) (g.wt.pos j) (g.wt.small j) i (s N + l * X.K)
    fin_cases t
    · exact ⟨f1, fun z hz => (f3 z hz).1⟩
    · exact ⟨f2, fun z hz => (f3 z hz).2⟩
  obtain ⟨c,hc,h,hh⟩ := montel X.R (fun a => G (e a)) (fun a => B (e a)) g.raw.R fun a N => bd (e a) N
  have k (j i l : ℕ) (t : Fin 2) := hh (e.symm (j,i,l,t))
  simp only [e.apply_symm_apply] at k
  exact ⟨c,hc,fun j i l => h (e.symm (j,i,l,0)),fun j i l => h (e.symm (j,i,l,1)),
    fun j => ⟨fun i l => ⟨(k j i l 0).1,(k j i l 1).1⟩,
      fun i l => (k j i l 0).2,fun i l => (k j i l 1).2⟩⟩

end PressureRatio

#print axioms PressureRatio.extract
