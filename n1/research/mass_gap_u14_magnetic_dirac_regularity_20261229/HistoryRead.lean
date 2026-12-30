import Regularity.HistoryLimit
import Regularity.HistoryJets

/-!
# The same proof applies on the sum of both original generated coefficient families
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

def generated (r : OriginalHistory Hist) (C : ℝ)
    (F : Family Index M L 1) (G : Family Index M R 2) (u : M → ℂ) : Prop :=
  ∃ z : Hist, r.valid z ∧
    ∃ d : Index → Index → L ⊕ R → ℕ, ∃ w : Index → Index → L ⊕ R → Bool,
    ∃ rows : NativeRows n (L ⊕ R) (r.terminalCost z) r.a (C*(n:ℝ)⁻¹^2) 1,
      rows.t = nativeTerm F G u d w

theorem generated_data (hC : 0 ≤ C) (g : 2*C ≤ n)
    {F : Family Index M L 1} {G : Family Index M R 2} {u : M → ℂ}
    (a : generated r C F G u) :
    F.absRead u ∧ G.absRead u ∧
    ∃ z : Hist, r.valid z ∧
    ∃ rows : NativeRows n (L ⊕ R) (r.terminalCost z) r.a (C*(n:ℝ)⁻¹^2) 1,
      rows.raw = F.read u + G.read u := by
  obtain ⟨z,hv,d,w,t,e⟩ := a
  have q : 0 ≤ C*(n:ℝ)⁻¹^2 := by positivity
  obtain ⟨f,b⟩ := split_rows r.ha q (history_small g) t e
  exact ⟨f,b,z,hv,t,same_native_rows _ _ _ _ _ t e f b⟩

theorem generated_limit (p : PatchChoice) (r : OriginalHistory Hist)
    (hC : 0 ≤ C) (f : FixedLines p.s x y) (h k : C(UnitBox,ℝ)) (e : 0 < ε) :
    ∃ N : ℕ, ∀ i l : ℕ, N ≤ l → ∀ n : ℕ, ∀ [NeZero n], n = 32*3^i*3^l →
    ∀ A ∈ patch (reference p.s.ε n) ((n:ℝ)⁻¹^4), ∀ j : ℕ,
    ∀ (F : Family (FullIndex n) M L 1) (G : Family (FullIndex n) M R 2) (u : M → ℂ),
      generated r C F G u → jReal (jMatrix n) (F.read u + G.read u) →
      F.absRead u ∧ G.absRead u ∧
      identifies p (historyPrice r C) A j (F.read u + G.read u) h k x y ε := by
  obtain ⟨N,v⟩ := history_identification (Λ:=L ⊕ R) p r hC f h k e
  refine ⟨N,?_⟩
  intro i l a n _ b A q j F G u t g
  obtain ⟨w,v₀⟩ := v i l a n b
  obtain ⟨f₀,g₀,z,hv,rows,x₀⟩ := generated_data hC w.2.2 t
  refine ⟨f₀,g₀,?_⟩
  rw [←x₀] at g ⊢
  exact v₀ A q j z hv rows (projected_reality w q j g)

#print axioms XuGap.MagneticGrid.Regularity.generated
#print axioms XuGap.MagneticGrid.Regularity.generated_data
#print axioms XuGap.MagneticGrid.Regularity.generated_limit

end XuGap.MagneticGrid.Regularity
