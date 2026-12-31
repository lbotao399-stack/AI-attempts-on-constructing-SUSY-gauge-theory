import ChargeLimit.ShellScale
import ChargeLimit.ShellTransfer

/-! The centered internal Step 25 breaking. The projection, when
used, may be chosen independently at each calibration probe. -/
noncomputable section
open Paper Filter Set
open scoped Topology SchwartzMap
namespace ChargeLimit.Separated
open Ordered
variable {N : ℕ+} {a R δ : ℝ} {k n : ℕ}

open Intrinsic LatticeWard
open Physical (TestFamily)
open Mixing (Runs ratio fitted fitted_ok Together Valid Factors RelativeSmall)
variable {P : Regulators} {B : TestFamily} {b : Runs} {G : ℕ → Cube.Normalizer}

variable {e : Slot B → Option Bool}

def Probes (B : TestFamily) (P : Regulators) :=
  ∀ p : Slot B, Letters P (LatticeWard.first p.label)

def Permit (P : Regulators) (e : Slot B → Option Bool) :=
  ∀ p : Slot B, Allowed P (e p)

def Test (P : Regulators) (hc : IsCutoff P.c) (G : ℕ → Cube.Normalizer)
    (b : Runs) (e : Slot B → Option Bool) :=
  ∀ p : Slot B, Tendsto (fun n =>
    centered P hc (fitted P G b) (Push.linkFactor G b p.1.val) (Push.spinFactor G b p.1.val)
      (e p) p.1.val (Fin.last 1) (LatticeWard.first p.label) p.pair n /
        (Mixing.size (ratio G b p.1.val n) : ℂ)) atTop (𝓝 0)

theorem test_iff (h : P.Scaling) (ha : Valid b) (hm : Moments P 1)
    (hl : Probes B P) (hc : Scales P G) (hp : Permit P e) :
    Test P h.cutoff G b e ↔ Push.Estimate B P h.cutoff G b := by
  rw [Push.estimate_iff,← Equation.test_iff B P h.cutoff G b (Push.linkFactor G b)
    (Push.spinFactor G b)]
  unfold Test Equation.Test
  refine forall_congr' fun p => ?_
  obtain ⟨hu,hv⟩ := factors h ha hc p.1.val
  have he := error h (fitted_ok P G b) (fitted_local P G b) (hp p)
    (paid h hm (hl p) hu hv p.1.val) (Fin.last 1) p.ordered
  exact divide he _ (fun n => by rw [Mixing.norm_size]; exact Mixing.one _)

end ChargeLimit.Separated
