import ChargeLimit.NeutralTransfer
import ChargeLimit.ShellOrders

/-! The single condition on costs can be stated before introducing
the running equation factors. Both residual factors converge. -/
noncomputable section
open Paper Filter Set
open scoped Topology SchwartzMap
namespace ChargeLimit.Neutral
open Ordered
variable {N : ℕ+} {a R δ : ℝ} {k n : ℕ}
open Separated (ward Slow smear radius SpaceGap series)
open Susceptibility (Window)

open Intrinsic LatticeWard
open Physical (TestFamily)
open Mixing (Runs ratio fitted fitted_ok Together Valid Factors RelativeSmall)
variable {P : Regulators} {B : TestFamily} {b : Runs} {G : ℕ → Cube.Normalizer}

open Separated (Probes Scales)

def divisor (G : ℕ → Cube.Normalizer) (b : Runs) (α : Fin 4) (n : ℕ) : ℂ :=
  Mixing.size (ratio G b α n)

def Joint (B : TestFamily) (P : Regulators) (G : ℕ → Cube.Normalizer) (b : Runs) :=
  ∀ p : Slot B, Slow P (share P (LatticeWard.first p.label)
    (Cube.colS G p.1.val) (divisor G b p.1.val))

lemma factors (h : P.Scaling) (ha : Valid b)
    (α : Fin 4) {l : Fin 1 → Paper.Field} {d : ℕ → ℂ}
    (he : Slow P (share P l (Cube.colS G α) d)) :
    Slow P (share P l (Push.linkFactor G b α) d) ∧
    Slow P (share P l (Push.spinFactor G b α) d) := by
  have hi := (Transport.ordered (ha (Cube.side α))).1.inv₀ (by norm_num)
  have hs := scale h he hi
  constructor
  · have ht := scale h (scale h hs (ha (Cube.side α)).q)
      (tendsto_const_nhds (x:= (-2:ℂ)⁻¹))
    unfold Push.linkFactor Mixing.scale
    simpa only [div_eq_mul_inv] using ht
  have ht := scale h hs (tendsto_const_nhds (x:= (-4:ℂ)))
  have eq : Push.spinFactor G b α = fun n =>
      Cube.colS G α n * (Transport.first (b (Cube.side α) n))⁻¹ * (-4:ℂ) := by
    funext n
    rw [Push.spinFactor,Mixing.scale,div_eq_mul_inv,mul_comm (-4)]
  rw [eq]
  exact ht

end ChargeLimit.Neutral
