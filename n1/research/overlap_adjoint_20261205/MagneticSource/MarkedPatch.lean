import MarkedDelay

/-!
# The native stationary graph at one simultaneous choice of scales
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
open Filter Topology MeasureTheory
open XuGap.ActualNativePhysicalSignMatrix (FullIndex)
open XuGap.ActualFiniteSU2OverlapU01 (linkMeasure)
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
variable {S : MagneticScales} {K : ℕ} {U : Config S.n} {B D : ℝ} {s : Selection}
variable {d : Band U B} {m : ℕ} {Z : Reading d m}
variable {L : List Stencil} {z : Increments S.n} {b e : ℝ}
variable {x W R J r C a : ℝ} {p : PatchChoice}
variable {ε : ℝ → ℝ}

structure Chosen (p : PatchChoice) (S : MagneticScales) (C a r J R e : ℝ) : Prop where
  admitScale : Admitted p S C a r
  length : Fits p.D (totalPrice p.D (connectedPrice p.s C a)) p.s J R S.x e S.n

theorem chosen_eventually (p : PatchChoice) (C a r J R B : ℝ)
    (hC : 0 ≤ C) (hr : 0 < r) (hR : 0 ≤ R)
    (pe : ∀ᶠ x in atTop, 0 ≤ ε x) (he : Tendsto ε atTop (𝓝 0)) :
    ∀ᶠ x : ℝ in atTop, ∀ i : ℕ, ((32*3^i:ℕ):ℝ) ≤ B*blockRadius x →
      ∀ S : MagneticScales, S.x = x → S.n = 32*3^i*3^(periodIndex x i) → S.c ≤ p.c →
        Chosen p S C a r J R (ε x) := by
  have w : 0 ≤ connectedPrice p.s C a := rowPrice_nonneg hC (chart_positive p.s).le
  filter_upwards [admitted_eventually p C a B hr,period_delay B 0,
    eventual_fit p.D _ J R p.s p.p.le (total_price_pos _ _ p.p.le w) hR pe he] with x s u t
  intro i b S hx side hc
  refine ⟨(s i b S hx side hc).1,?_⟩
  rw [hx]
  exact t _ ((terminal_side (u i b)).1.trans_eq (congrArg Nat.cast side.symm))

variable (v : Chosen p S C a r J R e)

def Chosen.terminal (v : Chosen p S C a r J R e) : Terminal S (3^p.j) := v.admitScale.terminal

def Chosen.band (v : Chosen p S C a r J R e)
    (q : U ∈ patch (center v.terminal) ((S.n:ℝ)⁻¹^4)) (k : ℕ)
    (z : ConnectedRows S.n C a) : Band U v.terminal.B :=
  sampledBand k p.p.le (p.loops _ U q) v.admitScale.large.2.1
    (connectedStationary z (s:=p.s) q v.admitScale.large.2.2)

theorem chosen_frame (q : U ∈ patch (center v.terminal) ((S.n:ℝ)⁻¹^4))
    (k : ℕ) (z : ConnectedRows S.n C a) :
    ∃ m, ∃ T : Reading (v.band q k z) m, Nonempty (Ordered T) :=
  native_frames p.p.le (p.loops _ U q) v.admitScale.large.2.1
    (connectedStationary z (s:=p.s) q v.admitScale.large.2.2)
    v.admitScale.large.1 q k

theorem chosen_projection (q : U ∈ patch (center v.terminal) ((S.n:ℝ)⁻¹^4))
    (k : ℕ) (z : ConnectedRows S.n C a) :
    (v.band q k z).A = projectionPrice ∧
    (v.band q k z).F = terminalGraph k U (z.read U) :=
  ⟨rfl,(terminal_graph k p.p.le (p.loops _ U q) v.admitScale.large.2.1
    (connectedStationary z (s:=p.s) q v.admitScale.large.2.2)).symm⟩

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.chosen_eventually
#print axioms XuGap.MagneticGrid.chosen_frame
#print axioms XuGap.MagneticGrid.chosen_projection
