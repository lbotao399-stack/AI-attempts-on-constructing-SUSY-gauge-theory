import ChargeLimit.MixingDetermine
import ChargeLimit.IntrinsicForced

/-! Two calibrated finite responses on each of the fixed countably many separated slots. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology
namespace ChargeLimit.Mixing
open Ordered Physical LatticeWard Intrinsic
variable {L : Regulators} {B : TestFamily} {D : Data}
variable {z y : ℂ} {p : Slot B} {r : ℕ → ℂ}

abbrev Table (B : TestFamily) := Slot B → ℕ → ℂ

structure Columns (D : Data) (S T : Table B) : Prop where
  first : ∀ p, Tendsto (S p) atTop (𝓝 (p.read D 1 0))
  second : ∀ p, Tendsto (T p) atTop (𝓝 (p.read D 0 1))

def Passes (S T : Table B) (r : ℕ → ℂ) :=
  ∀ p, Tendsto (fun n => relative (r n) (S p n) (T p n)) atTop (𝓝 0)

variable {S T : Table B}

theorem Columns.test (h : Columns D S T) (hr : Tendsto r atTop (𝓝 y)) :
    Passes S T r ↔ SilentPairs B D 1 y := by
  unfold Passes SilentPairs
  refine forall_congr' fun p => ?_
  have he := relative_limit hr (h.first p) (h.second p)
  have hx : relative y (p.read D 1 0) (p.read D 0 1) = p.read D 1 y / (size y:ℂ) := by
    rw [relative,p.linear D 1 y,one_mul]
  rw [hx] at he
  constructor
  · intro ht
    exact (div_eq_zero_iff.mp (tendsto_nhds_unique he ht)).resolve_right (nonzero _)
  intro hz
  rwa [hz,zero_div] at he

theorem Columns.active (h : Columns D S T) (ha : Active B D) :
    Passes S T r ↔ Tendsto r atTop (𝓝 (slope B D)) ∧ SilentPairs B D 1 (slope B D) := by
  constructor
  · intro hr
    have hv : Tendsto r atTop (𝓝 (slope B D)) := by
      unfold Active at ha
      unfold Intrinsic.slope Intrinsic.quotient
      rw [dif_pos ha]
      exact determined (h.first _) (h.second _) ha.choose_spec (hr _)
    exact ⟨hv,(h.test hv).mp hr⟩
  exact fun ht => (h.test ht.1).mpr ht.2

end ChargeLimit.Mixing
