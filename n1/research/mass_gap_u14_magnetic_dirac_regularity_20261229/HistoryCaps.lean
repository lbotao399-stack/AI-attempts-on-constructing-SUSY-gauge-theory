import Regularity.HistoryRead
import Regularity.TerminalCaps

/-!
# Uniform moving caps on the history projector without changing its generated matrix
-/
noncomputable section
namespace XuGap.MagneticGrid.Regularity
open scoped InnerProductSpace BigOperators ContDiff
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000
open Filter Topology MeasureTheory
open Matrix
open XuGap.ActualStationaryHistoryProvider948 XuGap.ActualStationaryCountableNative948
open XuGap.ActualStationaryHistoryNativeBand948
open XuGap.ActualNativePhysicalSignMatrix XuGap.ActualNativePhysicalSignJ
open XuGap.ActualNativeQuaternionicMatrix XuGap.ActualMagneticGraphProjector
open XuGap.ActualMagneticGraphClosure
open XuGap.ActualFiniteSU2OverlapU01 (Config)
variable {Hist Λ : Type*} {n : ℕ} [NeZero n] {W C : ℝ} {A : Config n}
variable {r : OriginalHistory Hist} {p : PatchChoice} {j : ℕ}
local notation "Rows" => Matrix (FullIndex n) (FullIndex n) ℂ


open XuGap.ActualStationaryNativeRosterCtorRead948
open XuGap.ActualStationaryNativeRosterCtor948
open XuGap.ActualStationaryNativeRosterRead948
open XuGap.ActualStationaryNativeRoster948
open XuGap.ActualStationaryGeneratedRoster948
open XuGap.ActualStationaryCountableMarkedEval948
variable {M L R : Type*}
local notation "Index" => FullIndex n

open XuGap.MagneticFock947 XuGap.ActualMagneticGraphBound
variable {x y : CellSpace} {h k : C(UnitBox,ℝ)} {ε : ℝ}

open XuGap.NativePTransitions947 (Vec)
open XuGap.ActualFiniteSU2OverlapU01 (Site)
variable {c V : ℝ} {N : ℕ}

def historyFloor (p : PatchChoice) (r : OriginalHistory Hist) (C : ℝ) (n : ℕ) [NeZero n]
    (Λ : Type*) (h k : C(UnitBox,ℝ)) (V : ℝ) : Prop :=
  p.late (historyPrice r C) C n ∧
  ∀ A ∈ patch (reference p.s.ε n) ((n:ℝ)⁻¹^4), ∀ j : ℕ,
  ∀ z : Hist, r.valid z →
  ∀ rows : NativeRows n Λ (r.terminalCost z) r.a (C*(n:ℝ)⁻¹^2) 1,
  jReal (jMatrix n) (graphC (occupiedNative j (seam A)) rows.raw) →
  let F := terminalGraph j A rows.raw
  Witness p.s p.c j (3^p.j) A rows.raw F ∧
  ∀ u v, PairedRead F u v → ∃ t : ℝ, V < t ∧ modeRead h k u v = t

theorem history_floor (hC : 0 ≤ C) (w : p.late (historyPrice r C) C n)
    (a : resolvedLower p.s n (totalPrice p.D (historyPrice r C)) h k V) :
    historyFloor p r C n Λ h k V := by
  refine ⟨w,?_⟩
  intro A q j z hv rows hG
  obtain ⟨x,b,_,_,_,e⟩ := raw_witness z hv hC w q j rows hG
  refine ⟨x,?_⟩
  rw [e]
  exact a _ w.1 A q b

theorem history_caps (q : 0 < c) (m : capBound c N) (p : PatchChoice) (r : OriginalHistory Hist)
    (hC : 0 ≤ C) (Λ : Type*) :
    ∃ P : ℝ, 0 < P ∧ ∃ L : ℕ,
    ∀ i l : ℕ, L ≤ l → ∀ n : ℕ, ∀ [NeZero n], n = 32*3^i*3^l →
    ∀ δ : ℝ, 0 < δ → δ < 1/2 → P < (n:ℝ)*δ^(N+2) →
    ∀ a ∈ box, ∀ b ∈ box, historyFloor p r C n Λ (capBox a δ) (capBox b δ) (c*δ^N) := by
  let B := historyPrice r C
  obtain ⟨P,a,h⟩ := cap_resolution q m p.s (totalPrice p.D B)
  obtain ⟨J,g⟩ := extra_delay p B C
  obtain ⟨H,v⟩ := side_delay (referenceStart p.s)
  refine ⟨P,a,max J H,?_⟩
  intro i l t n _ y δ d f u x hx b hb
  have z : referenceStart p.s ≤ n := y.symm ▸ v i l (by omega)
  exact history_floor hC (y.symm ▸ g i l (by omega)) (h n z δ d f u x hx b hb)

theorem generated_floor (hC : 0 ≤ C) (q : historyFloor p r C n (L ⊕ R) h k V)
    (u : A ∈ patch (reference p.s.ε n) ((n:ℝ)⁻¹^4)) (j : ℕ)
    {F : Family Index M L 1} {G : Family Index M R 2} {v : M → ℂ}
    (t : generated r C F G v) (g : jReal (jMatrix n) (F.read v + G.read v)) :
    let T := terminalGraph j A (F.read v + G.read v)
    Witness p.s p.c j (3^p.j) A (F.read v + G.read v) T ∧
    ∀ x y, PairedRead T x y → ∃ s : ℝ, V < s ∧ modeRead h k x y = s := by
  obtain ⟨_,_,z,hv,rows,e⟩ := generated_data hC q.1.2.2 t
  rw [←e] at g ⊢
  exact q.2 A u j z hv rows (projected_reality q.1 u j g)

#print axioms XuGap.MagneticGrid.Regularity.historyFloor
#print axioms XuGap.MagneticGrid.Regularity.history_floor
#print axioms XuGap.MagneticGrid.Regularity.history_caps
#print axioms XuGap.MagneticGrid.Regularity.generated_floor

end XuGap.MagneticGrid.Regularity
