import ChargeLimit.ShellInputs
import ChargeLimit.ShellLocal
import ChargeLimit.PushFitted

/-! The two Step 25 equation factors only need growth control on the
first current normalization. No bound on the ratio is involved. -/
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

def Scales (P : Regulators) (G : ℕ → Cube.Normalizer) :=
  ∀ α, Slow P fun n => ‖Cube.colS G α n‖

theorem fitted_local (P : Regulators) (G : ℕ → Cube.Normalizer) (b : Runs) (n : ℕ) :
    Local (fitted P G b n) := fun x μ α => clover _ _ _ x μ α

lemma scalar (h : P.Scaling) (ha : Valid b) (hc : Scales P G) (α : Fin 4) :
    Slow P (fun n => ‖Mixing.scale G b α n‖) := by
  have ht := (Transport.ordered (ha (Cube.side α))).1.inv₀ (by norm_num)
  simp only [Mixing.scale,div_eq_mul_inv,norm_mul]
  exact (hc α).mul (Slow.limit h ht.norm)

theorem factors (h : P.Scaling) (ha : Valid b) (hc : Scales P G) (α : Fin 4) :
    Slow P (fun n => ‖Push.linkFactor G b α n‖) ∧
    Slow P (fun n => ‖Push.spinFactor G b α n‖) := by
  have hs := scalar h ha hc α
  simp only [Push.linkFactor,Push.spinFactor,div_eq_mul_inv,norm_mul]
  exact ⟨(hs.mul (Slow.limit h (ha (Cube.side α)).q.norm)).mul (Slow.constant h _),
    (Slow.constant h _).mul hs⟩

end ChargeLimit.Separated
