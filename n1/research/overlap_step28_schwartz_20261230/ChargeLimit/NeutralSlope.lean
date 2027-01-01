import ChargeLimit.NeutralPair
import ChargeLimit.NeutralSmear

/-! Only the literal opposite-chirality product and the volume enter
the growth condition. Its denominator is still the full vacuum. -/
noncomputable section
open Paper Filter Set
open scoped Topology SchwartzMap
namespace ChargeLimit.Neutral
open Ordered
variable {N : ℕ+} {a R δ : ℝ} {k n : ℕ}
open Separated (ward Slow smear radius SpaceGap series)
open Susceptibility (Window)

variable {P : Regulators} {l : Fin 1 → Paper.Field} {u v d : ℕ → ℂ} {e : Option Bool}
  {g : 𝓢(Points 2,ℂ)} {K : Set (Points 2)} {α : Fin 4} {r : Fin 2}

open Susceptibility (Volume Bound)
open ScalarMass (pairsCount)

def Opposite (P : Regulators) :=
  Slow P (fun n => ‖reading (P.N n) (P.β n) P.c‖)

def Retained (P : Regulators) :=
  Slow P (fun n => coefficient (P.N n) (P.β n) P.c)

theorem retain (h : P.Scaling) (hw : Window P) (hv : Volume P) (hr : Opposite P) :
    Retained P := by
  have hb := ((Slow.mul hv hv).mul (Slow.constant h (1/2))).add hr
  apply hb.mono (hw.mono fun _ hn => (between _ h.cutoff hn).1)
  filter_upwards [hw] with n hn
  have he := congrArg Complex.re (measurement (P.β n) h.cutoff hn)
  simp [Complex.mul_re] at he
  have h' := Complex.re_le_norm (reading (P.N n) (P.β n) P.c)
  linarith [show 0 ≤ (pairsCount (P.N n):ℝ) by positivity]

theorem from_second (h : P.Scaling) (hw : Window P) (hm : Bound P 2) :
    Retained P :=
  Slow.mono hm (hw.mono fun _ hn => (between _ h.cutoff hn).1)
    (hw.mono fun _ hn => (between _ h.cutoff hn).2)

theorem slow_cost (h : P.Scaling) (hv : Volume P) (hr : Retained P) :
    Slow P (fun n => cost (P.N n) (P.β n) P.c) :=
  (Slow.constant h _).mul (((Slow.constant h 1).add hv).add hr)

end ChargeLimit.Neutral
