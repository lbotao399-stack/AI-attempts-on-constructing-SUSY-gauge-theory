import BareChain

/-!
# Two positive patches on one transported microscopic pair
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
variable {n : ℕ}
open Filter Topology MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 (linkMeasure)
variable {S : MagneticScales} {K : ℕ}
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
local instance (a : Micro S) : NeZero a.side := ⟨(micro_side a).ne'⟩
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
variable {x W R J r C a e : ℝ} {p : PatchChoice}
variable {v : Chosen p S C a r J R e} {w : VacuumTime S C a r W}
variable {b : Micro S} {z : Chain b.side S.n}

def vacuumPriceFloor (S : MagneticScales) : ℝ :=
  (linkMeasure S.n).real (patch 1 ((S.n:ℝ)⁻¹^2)) * vacuumMargin S

def pairPriceFloor (v : Chosen p S C a r J R e) : ℝ :=
  (linkMeasure S.n).real (patch (center v.terminal) ((S.n:ℝ)⁻¹^4)) * margin S

theorem vacuum_price_positive (S : MagneticScales) : 0 < vacuumPriceFloor S :=
  mul_pos (patch_positive _ (pow_pos (inv_pos.mpr (Nat.cast_pos.mpr S.hn)) _)) (vacuum_margin S)

theorem pair_price_positive (v : Chosen p S C a r J R e) : 0 < pairPriceFloor v :=
  mul_pos (patch_positive _ (pow_pos (inv_pos.mpr (Nat.cast_pos.mpr S.hn)) _)) (margin_positive S)

structure Held (v : Chosen p S C a r J R e) (w : VacuumTime S C a r W)
    (b : Micro S) (z : Chain b.side S.n) where
  empty : ∀ V, ∀ t : V ∈ patch 1 ((S.n:ℝ)⁻¹^2),
    Unmarked w t (atTerminal z b.vac V)
  pair : ∀ V, ∀ h : V ∈ patch (center v.terminal) ((S.n:ℝ)⁻¹^4),
    Marked v h (atTerminal z (b.pair (3^p.j)) V)

theorem held_vacuum (H : Held v w b z) : vacuumPriceFloor S ≤ b.vac.compensated := by
  rw [←terminal_original z b.vac]
  exact patch_integral _ _ _ _ (terminal_integrable z b.vac) (terminal_sign z b.vac)
    fun V t => vacuum_lower (H.empty V t)

theorem held_pair (H : Held v w b z) :
    pairPriceFloor v ≤ (b.pair (3^p.j)).compensated := by
  rw [←terminal_original z (b.pair (3^p.j))]
  exact patch_integral _ _ _ _ (terminal_integrable z _) (terminal_sign z _)
    fun V t => marked_lower (H.pair V t)

theorem raw_positive (H : Held v w b z) :
    0 < b.vac.integral ∧ 0 < (b.pair (3^p.j)).integral := by
  have h (c : Column b) (a : 0 < c.compensated) : 0 < c.integral :=
    pos_of_mul_pos_right a (Real.exp_pos (-b.u)).le
  exact ⟨h _ ((vacuum_price_positive S).trans_le (held_vacuum H)),
    h _ ((pair_price_positive v).trans_le (held_pair H))⟩

def Micro.quotient (b : Micro S) (K : ℕ) := (b.pair K).integral / b.vac.integral

theorem micro_quotient (b : Micro S) (K : ℕ) :
    (b.pair K).compensated / b.vac.compensated = b.quotient K :=
  mul_div_mul_left _ _ (Real.exp_pos (-b.u)).ne'

theorem held_ratio (H : Held v w b z) (d : b.vac.compensated ≤ S.upper) :
    lower S (center v.terminal) ≤ b.quotient (3^p.j) := by
  rw [← micro_quotient]
  exact (div_le_div_of_nonneg_left (pair_price_positive v).le
    ((vacuum_price_positive S).trans_le (held_vacuum H)) d).trans
    (div_le_div_of_nonneg_right (held_pair H)
      ((vacuum_price_positive S).trans_le (held_vacuum H)).le)

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.vacuum_price_positive
#print axioms XuGap.MagneticGrid.pair_price_positive
#print axioms XuGap.MagneticGrid.held_vacuum
#print axioms XuGap.MagneticGrid.held_pair
#print axioms XuGap.MagneticGrid.raw_positive
#print axioms XuGap.MagneticGrid.micro_quotient
#print axioms XuGap.MagneticGrid.held_ratio
