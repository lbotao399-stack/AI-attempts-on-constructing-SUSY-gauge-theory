import ChargeLimit.CloverCurrent
import ChargeLimit.WardAuxiliary
import ChargeLimit.WardFirst

/-! Transfer the actual clover breaking into the word equations.
The functions u and v are common to every insertion and test on
the curve. The limit of neither function is assumed. -/
noncomputable section
open Paper Filter Set MeasureTheory
open scoped SchwartzMap Topology
namespace ChargeLimit.Clover
open Ordered LatticeWard Physical
variable {L : Regulators} {z y : ℂ} {B : TestFamily} {u v : ℕ → ℂ}

def family (L : Regulators) (u v : ℕ → ℂ) : Auxiliary L :=
  fun n => current (u n) (v n)

theorem family_admissible (L : Regulators) (u v : ℕ → ℂ) (n : ℕ) :
    Admissible (family L u v n) := admissible _ _ _

def Aligned (L : Regulators) (z y : ℂ) (u v : ℕ → ℂ) :=
  ComparePairs L (family L u v) z y

theorem orders (h : Aligned L z y u v) (B : TestFamily) (hb : BoundedLimit L)
    {A : ℕ → Coefficients} (ha : Approaches A (euclideanRows z y)) :
    AuxSmall B L hb.converges.cutoff (family L u v) z y ↔
      Restored L hb.converges.cutoff A :=
  ComparePairs.all_orders h B hb (family_admissible _ _ _) ha

theorem transfer (h : Aligned L z y u v) (B : TestFamily) (hb : BoundedLimit L) :
    AuxSmall B L hb.converges.cutoff (family L u v) z y ↔ Quiet B L z y := by
  have ha : Approaches (fun _ => euclideanRows z y) (euclideanRows z y) :=
    fun _ _ _ => tendsto_const_nhds
  exact (ComparePairs.transfer h B hb (family_admissible _ _ _) ha).trans
    ((word_test B hb ha).trans (quiet_iff B hb z y).symm)

def Check (B : TestFamily) (L : Regulators) (z y : ℂ) :=
  ∃ (u v : ℕ → ℂ) (hc : IsCutoff L.c), Aligned L z y u v ∧
    AuxSmall B L hc (family L u v) z y

theorem check_iff (B : TestFamily) (hb : BoundedLimit L) (z y : ℂ) :
    Check B L z y ↔ (∃ u v, Aligned L z y u v) ∧ Quiet B L z y := by
  constructor
  · rintro ⟨u,v,_,h,hs⟩
    exact ⟨⟨u,v,h⟩,(transfer h B hb).mp hs⟩
  rintro ⟨⟨u,v,h⟩,hs⟩
  exact ⟨u,v,hb.converges.cutoff,h,(transfer h B hb).mpr hs⟩

end ChargeLimit.Clover
