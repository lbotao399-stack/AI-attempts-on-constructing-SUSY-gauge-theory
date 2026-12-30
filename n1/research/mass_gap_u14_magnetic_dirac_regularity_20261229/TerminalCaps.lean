import Regularity.CapGrid

/-!
# Uniform moving-profile estimate for every width of the connected-row graph
-/
noncomputable section
namespace XuGap.MagneticGrid.Regularity
open scoped InnerProductSpace BigOperators ContDiff
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000
open Filter Topology MeasureTheory
open Matrix
open scoped Matrix.L2OpNorm ComplexConjugate
open XuGap.NativePTransitions947
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.MagneticSpin947 (Spin)
open XuGap.ActualFiniteSU2OverlapU01 (gammaSpin SU2 fundamental colorBasis)
open UnitAddTorus
open XuGap.NativePTransitions947 (Vec Shift)
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.NativeGridCells947 (unitMeasure unitCell unitMeasure_probability)


open XuGap.ActualMagneticGraphBound XuGap.ActualMagneticGraphClosure
variable {s : Selection} {x y : CellSpace}

open XuGap.ActualFiniteSU2OverlapU01 (Config Site linkMeasure)
open XuGap.MagneticFock947
variable {n K : ℕ} [NeZero n] {B R δ c D : ℝ} {a b : Vec} {h k : C(UnitBox,ℝ)}

variable {N : ℕ} {p : PatchChoice} {r C : ℝ}

def terminalFloor (p : PatchChoice) (n : ℕ) [NeZero n] (C r : ℝ)
    (h k : C(UnitBox,ℝ)) (R : ℝ) : Prop :=
  ∀ A ∈ patch (reference p.s.ε n) ((n:ℝ)⁻¹^4), ∀ j : ℕ, ∀ z : ConnectedRows n C r,
    let F := terminalGraph j A (z.read A)
    Witness p.s p.c j (3^p.j) A (z.read A) F ∧
    ∀ u v, PairedRead F u v → ∃ t : ℝ, R < t ∧ modeRead h k u v = t

theorem terminal_floor (w : p.late (connectedPrice p.s C r) (chartPrice p.s) n)
    (q : resolvedLower p.s n (totalPrice p.D (connectedPrice p.s C r)) h k R) :
    terminalFloor p n C r h k R := by
  intro A a j z
  let b := connectedStationary z a w.2.2
  refine ⟨chosen_graph w a j b,?_⟩
  rw [terminal_graph j p.p.le (p.loops n A a) w.2.1 b]
  exact q _ w.1 A a (sampledBand j p.p.le (p.loops n A a) w.2.1 b)

theorem terminal_profiles (p : PatchChoice) (C r : ℝ) (z : commonLower h k R) :
    ∃ L : ℕ, ∀ i l : ℕ, L ≤ l → ∀ n : ℕ, ∀ [NeZero n], n = 32*3^i*3^l →
      terminalFloor p n C r h k R := by
  let B := connectedPrice p.s C r
  obtain ⟨N,a⟩ := eventually_atTop.1 ((z.2 p.s).2 (totalPrice p.D B))
  obtain ⟨J,g⟩ := extra_delay p B (chartPrice p.s)
  obtain ⟨H,v⟩ := side_delay N
  refine ⟨max J H,?_⟩
  intro i l t n _ y
  have u : N ≤ n := y.symm ▸ v i l (by omega)
  exact terminal_floor (y.symm ▸ g i l (by omega)) (a _ u)

theorem terminal_caps (q : 0 < c) (m : capBound c N) (p : PatchChoice) (C r : ℝ) :
    ∃ P : ℝ, 0 < P ∧ ∃ L : ℕ,
    ∀ i l : ℕ, L ≤ l → ∀ n : ℕ, ∀ [NeZero n], n = 32*3^i*3^l →
    ∀ δ : ℝ, 0 < δ → δ < 1/2 → P < (n:ℝ)*δ^(N+2) →
    ∀ a ∈ box, ∀ b ∈ box, terminalFloor p n C r (capBox a δ) (capBox b δ) (c*δ^N) := by
  let B := connectedPrice p.s C r
  obtain ⟨P,a,h⟩ := cap_resolution q m p.s (totalPrice p.D B)
  obtain ⟨J,g⟩ := extra_delay p B (chartPrice p.s)
  obtain ⟨H,v⟩ := side_delay (referenceStart p.s)
  refine ⟨P,a,max J H,?_⟩
  intro i l t n _ y δ d f u x hx b hb
  have z : referenceStart p.s ≤ n := y.symm ▸ v i l (by omega)
  exact terminal_floor (y.symm ▸ g i l (by omega)) (h n z δ d f u x hx b hb)

#print axioms XuGap.MagneticGrid.Regularity.terminalFloor
#print axioms XuGap.MagneticGrid.Regularity.terminal_floor
#print axioms XuGap.MagneticGrid.Regularity.terminal_profiles
#print axioms XuGap.MagneticGrid.Regularity.terminal_caps

end XuGap.MagneticGrid.Regularity
