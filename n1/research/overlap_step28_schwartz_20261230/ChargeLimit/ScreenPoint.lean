import ChargeLimit.ScreenScore
import ChargeLimit.IntrinsicTarget

/-! The same cost on a single spectral table, prior to choosing a mixture. Its dependence on the table is confined to four orders. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.Screen
open Ordered Physical LatticeWard GNS
variable {L : Regulators} {B : TestFamily} {D E : Data}
variable {z y w : ℂ} {R : QuantumTheory} {m : Word → ℂ}

variable {p : Triple}

lemma sector_rows (W : IsWightman R) (hp : 0 < p.2.2) :
    cost B (sector R).moment p = 0 ↔ Ward.Tests (sector R).moment p.1 p.2.1 (p.2.2:ℂ) := by
  rw [cost_zero]
  constructor
  · intro h
    exact (sector_test W B).mpr ⟨(on_vacuum B W _ _).mp (rows_div h),rows_surface hp h⟩
  intro h
  exact all_rows B h p rfl rfl rfl

theorem on_data (hd : WightmanData D) (hp : 0 < p.2.2) :
    cost B D.moment p = 0 ↔ Ward.Tests D.moment p.1 p.2.1 (p.2.2:ℂ) := by
  let W := hd.wightman hd.energy
  have he : D.moment = (sector hd.model).moment := funext fun b => (hd.agrees b.length).moment b
  rw [he]
  exact sector_rows W hp

theorem coincide (h : ∀ k, allows k → Agrees D E k) : Coincide D.moment E.moment :=
  fun b hb => (h b.length hb).moment b

lemma score_congr (h : ∀ k, allows k → Agrees D E k) (B : TestFamily) (p : Triple) :
    cost B D.moment p = cost B E.moment p := by
  have he : test B D.moment p = test B E.moment p :=
    funext fun j => congrArg Complex.ofReal (number_congr (coincide h) p (library B j))
  rw [cost,cost,he]

end ChargeLimit.Screen
