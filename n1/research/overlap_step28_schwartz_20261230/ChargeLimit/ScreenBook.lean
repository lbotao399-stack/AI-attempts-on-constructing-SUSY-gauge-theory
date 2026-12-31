import ChargeLimit.ScreenLaw
import ChargeLimit.ScreenClip

/-! One countable list of selected vacuum readings. A separate option denotes the clock. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.Screen
open Ordered Physical LatticeWard GNS
variable {L : Regulators} {B : TestFamily} {D E : Data}
variable {z y w : ℂ} {R : QuantumTheory} {m : Word → ℂ}

abbrev Triple := ℂ × ℂ × ℝ

abbrev Row (B : TestFamily) := {i : B.Insertion // Selected i.2.2}
abbrev Task (B : TestFamily) := Option (Row B)

def number (m : Word → ℂ) (p : Triple) : Task B → ℝ
  | none => Ward.vacuumTest m p.1 p.2.1
  | some i => Ward.error B m p.1 p.2.1 (p.2.2:ℂ) i.val []

lemma select_action {s : Physical.Slot} (h : action s) : Selected s := by
  cases s with
  | div _ => contradiction
  | _ => exact h

lemma all_rows (B : TestFamily) (h : Ward.Tests m z y (w:ℂ)) (p : Triple)
    (hz : p.1 = z) (hy : p.2.1 = y) (hw : (p.2.2:ℂ) = w) (q : Task B) :
    number m p q = 0 := by
  cases q with
  | none => rw [number,hz,hy,h.vacuum]
  | some i => rw [number,hz,hy,hw]; exact (h.counted B).equations i.val []

lemma rows_surface {p : Triple} (hp : 0 < p.2.2) (h : ∀ q : Task B, number m p q = 0) :
    Surface B m p.1 p.2.1 (p.2.2:ℂ) :=
  ⟨Complex.ofReal_ne_zero.mpr hp.ne',h none,
    fun i hi => h (some ⟨i,select_action hi⟩)⟩

lemma rows_div {p : Triple} (h : ∀ q : Task B, number D.moment p q = 0) :
    OnVacuum B D p.1 p.2.1 :=
  fun n f a => h (some ⟨⟨n,f,.div a.val⟩,a.property⟩)

theorem rows_iff (hb : BoundedLimit L) {p : Triple} (hp : 0 < p.2.2) :
    (∀ q : Task B, number L.table.moment p q = 0) ↔
      WardLimit B L p.1 p.2.1 (p.2.2:ℂ) := by
  constructor
  · intro h
    apply (scalar_iff hb).mpr
    exact ⟨(Intrinsic.bounded_iff hb B _ _).mpr ((quiet_iff B hb _ _).mpr
      ((promote B hb _ _).mp (rows_div h))), rows_surface hp h⟩
  intro h
  exact all_rows B ((ward_table B).mp h).2 p rfl rfl rfl

theorem number_congr {t : Word → ℂ} (h : Coincide m t) (p : Triple) (q : Task B) :
    number m p q = number t p q := by
  cases q with
  | none => exact same_clock h _ _
  | some i => exact same_error h p.1 p.2.1 (p.2.2:ℂ) i.val.1 i.val.2.1 i.val.2.2

end ChargeLimit.Screen
