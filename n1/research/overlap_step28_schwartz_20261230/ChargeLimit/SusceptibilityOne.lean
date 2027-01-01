import ChargeLimit.SusceptibilityCost
import ChargeLimit.ShellInputs

/-! The scalar test for a two-point breaking has one independent
input on an eventual index window. -/
noncomputable section
open Paper
open scoped Matrix
namespace ChargeLimit.Susceptibility
open ScalarMass (scalar moment pairsCount)
open Center (undo convertRaw delta append)
open Contact (C turn)
variable {N : ℕ+} {j : ℕ} {X : Grassmann N} {p q : Component N}

open ScalarMass (mean)
open Finite (IndexWindow)
variable {κ : SU2 → ℝ} {β : ℝ}

open Filter Ordered
open scoped Topology
open Separated (Slow Moments)
variable {P : Regulators} {k n : ℕ}

def Window (P : Regulators) := ∀ᶠ n in atTop, IndexWindow (P.N n) P.c

def Bound (P : Regulators) (j : ℕ) :=
  Slow P (fun n => mean (P.N n) (P.β n) P.c j)

def Volume (P : Regulators) :=
  Slow P (fun n => (pairsCount (P.N n):ℝ))

theorem volume_of_second (h : P.Scaling) (hw : Window P) (hs : Bound P 2) : Volume P := by
  refine Slow.mono hs (Eventually.of_forall fun n => by positivity) ?_
  exact hw.mono fun n hn => volume (P.β n) h.cutoff hn

theorem two_point (h : P.Scaling) (hw : Window P) : Moments P 1 ↔ Bound P 2 := by
  refine ⟨fun hm => hm 2 (by decide),fun hs j hj => ?_⟩
  have hp := Eventually.of_forall (f:=atTop) (fun n => ScalarMass.mean_nonneg (P.N n) (P.β n) h.cutoff j)
  interval_cases j
  · simp only [ScalarMass.mean_zero _ _ h.cutoff]
    exact Slow.constant h _
  · apply (volume_of_second h hw hs : Slow P _).mono hp
    exact hw.mono fun n hn => (first_mean (P.β n) h.cutoff hn).le
  · exact hs
  apply (Slow.mul hs hs).mono hp
  exact hw.mono fun n hn => upper (P.β n) h.cutoff hn

end ChargeLimit.Susceptibility
