import WilsonPatch.HotEvent
import WilsonPatch.RemovalLimit

/-!
# A common Wilson energy window for the original Pfaffian and marked ratio
-/
noncomputable section
namespace XuGap.MagneticGrid.WilsonPatch
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1550000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 190000
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 (Config Site Link linkMeasure)
open XuGap.ActualNativePhysicalSignMatrix (FullIndex)
variable {S : MagneticScales}
local instance (a : Micro S) : NeZero a.side := ⟨(micro_side a).ne'⟩
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
variable {b : Micro S} {n M : ℕ} [NeZero n] {p : PatchChoice} {K D B β r t : ℝ}
open Real (exp log)



open XuGap.MagneticMixedDerivatives947 (MagCoord)
open XuGap.MagneticFock947
variable {f g : MagCoord → ℝ} {s : Set (Config b.side)}

theorem preserve_window (e : Even b.side) (m : 0 < M) (a : fineTime p M b.side)
    (q : b.β ≤ B*(b.side:ℝ)^2) (t : 2 ≤ b.side) (z : MeasurableSet s)
    (h : ∀ A ∈ s, discarded (commonCost p M B) B b A) : stable p b s := by
  have x := vacuum_budget (b:=b) (p:=p) m a q
  have y := pair_budget (b:=b) (p:=p) m a q
  have g : negligible p b s := by
    constructor
    · have r (U) : ‖pfDensity b U‖ = b.vac.density U := by
        rw [pf_density b e,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (density_nonneg _ _)]
      simp_rw [r]
      exact dominated_window x b.vac le_rfl t q z h
    intro f g i j
    simp_rw [absolute_density e i j]
    exact dominated_window y (absoluteColumn b f g i j) le_rfl t q z h
  refine ⟨x.positive,y.positive,?_,g,fun _ _ i j => both_errors e z g x.positive i j⟩
  rw [outside_denominator e z,Complex.ofReal_re]
  exact (removal_vacuum e g x.positive).2.2

theorem window_boxes (p : PatchChoice) (B : ℝ) :
    ∃ K : ℝ, ∃ J : ℕ, ∀ {S : MagneticScales} (Y : Boxes S) (l j : ℕ), J ≤ j →
      let b := Y.fixed l j
      b.β ≤ B*(b.side:ℝ)^2 → ∀ s : Set (Config b.side), MeasurableSet s →
        (∀ A ∈ s, discarded K B b A) → stable p b s := by
  obtain ⟨M,m,L,g⟩ := onset p 2
  refine ⟨commonCost p M B,L,?_⟩
  intro S Y l j d
  let b := Y.fixed l j
  have r := Y.deeper.id_le j
  have y : L ≤ periodIndex S.x Y.i + Y.k * Y.N j :=
    (d.trans r).trans ((Nat.le_mul_of_pos_left _ Y.kpos).trans (Nat.le_add_left _ _))
  have u : b.side = 32*3^Y.i*3^(periodIndex S.x Y.i + Y.k * Y.N j) := by
    change S.n*(3^Y.k)^(Y.N j) = _
    rw [Y.side,←pow_mul,mul_assoc,←pow_add]
  have a : fineTime p M b.side ∧ 2 ≤ b.side := u.symm ▸ g Y.i _ y
  have e : Even b.side := u.symm ▸ (((by decide : Even 32).mul_right _).mul_right _)
  exact fun q _ z h => preserve_window e m a.1 q a.2 z h

theorem original_window (p : PatchChoice) (B : ℝ) :
    ∃ K : ℝ, ∃ J : ℕ, ∀ {S : MagneticScales} (Y : Boxes S) (l j : ℕ), J ≤ j →
      let b := Y.fixed l j
      b.β ≤ B*(b.side:ℝ)^2 →
        stable p b {A | discarded K B b A} := by
  obtain ⟨K,J,v⟩ := window_boxes p B
  exact ⟨K,J,fun Y l j y q => v Y l j y q _ (discard_measurable _ _ _) (fun _ h => h)⟩

#print axioms XuGap.MagneticGrid.WilsonPatch.preserve_window
#print axioms XuGap.MagneticGrid.WilsonPatch.window_boxes
#print axioms XuGap.MagneticGrid.WilsonPatch.original_window

end XuGap.MagneticGrid.WilsonPatch
