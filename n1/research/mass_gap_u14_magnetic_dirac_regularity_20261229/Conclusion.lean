import Regularity.PoleRead
import Regularity.PhysicalChain
import Regularity.Separated

/-!
# The magnetic continuum operator, original history and shrinking separated tests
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


open XuGap.MagneticFock947 XuGap.ActualMagneticGraphBound
variable {x y : CellSpace} {h k : C(UnitBox,ℝ)} {ε : ℝ}

open XuGap.NativePTransitions947 (Vec)
open XuGap.NativeGridCells947 (unitMeasure)

theorem physical_response :
    ∃ c : ℝ, ∃ N : ℕ, 0 < c ∧ 0 < N ∧ capBound c N ∧
    ∀ (p : PatchChoice) (f g : Vec → ℝ), Physical f g →
    ∃ L ρ P : ℝ, 0 < L ∧ 0 < ρ ∧ 0 < P ∧ ∃ M₀ j₀ : ℕ, 0 < M₀ ∧
    ∀ᶠ d : ℝ in atTop, ∀ (S : MagneticScales), S.period = d → ∀ Y : Boxes S,
      onBox p f g L c ρ P N M₀ j₀ Y ∧
      ∀ l j : ℕ, delay N j₀ Y ≤ j →
      let u := Y.fixed l j
      let δ := ρ/d
      let M := inverseRadius P δ M₀ N
      let q := L * price u p M (c*δ^N) / physicalMass f g
      ∀ z : Chain u.side S.n, 0 < q ∧ q ≤ (physicalRatio u z f g).re ∧
        (physicalRatio u z f g).im = 0 := by
  obtain ⟨c,N,h,k,t⟩ := cap_power
  refine ⟨c,N,h,k,t,?_⟩
  intro p f g w
  obtain ⟨L,ρ,P,hL,hρ,hP,M₀,j₀,m,v⟩ := w.ordered p h t
  refine ⟨L,ρ,P,hL,hρ,hP,M₀,j₀,m,?_⟩
  filter_upwards [v] with d b S e Y
  subst d
  have a := b S rfl Y
  exact ⟨a,fun l j x z => chain_floor (fixed_even Y l j) z w (a.2.2.1 l j x).2.2.2⟩

theorem magnetic_kernel (s : Selection) :
    Module.finrank ℂ (classicalSpace s.ε) = 4 ∧
    Module.finrank ℂ (weakSpace s.ε) = 4 ∧
    (∀ X : CellSpace, diracClosure s X 0 ↔ X ∈ continuumSpace s) ∧
    (∀ X : CellSpace, X ∈ continuumSpace s ↔
      ∃! v, Test v ∧ harmonic s.ε v ∧ v =ᵐ[unitMeasure] X) ∧
    (∀ X Y : CellSpace, diracClosure s X Y →
      s.ε/96 * ‖X-limitingProjection s X‖ ≤ ‖Y‖) ∧
    ∀ z : ℂ, ∀ b : ‖z‖ < s.ε/96, z ≠ 0 →
      (∀ X Y : CellSpace, diracClosure s X (z • X - Y) ↔ X = resolventMap b Y) ∧
      ‖z • resolventMap b - limitingProjection s‖ ≤ ‖z‖/(s.ε/96-‖z‖) := by
  refine ⟨(classical_four s).2,(weak_four s).2,?_,projection_regular s,
    fun _ _ h => h.weak.bound,fun z b d => ⟨resolvent_iff b d,residue_rate b d⟩⟩
  intro X
  rw [←maximal_minimal,distribution_zero]

theorem magnetic_read (p : PatchChoice) (r : OriginalHistory Hist) (hC : 0 ≤ C)
    (u : active h) (v : active k) :
    ∃ w : ℝ, 0 < w ∧ (∀ x y, FixedLines p.s x y → continuumPair h k x y = w) ∧
    ∀ ε : ℝ, 0 < ε → ∃ L : ℕ, ∀ i l : ℕ, L ≤ l →
    ∀ n : ℕ, ∀ [NeZero n], n = 32*3^i*3^l →
    ∀ A ∈ patch (reference p.s.ε n) ((n:ℝ)⁻¹^4), ∀ j : ℕ,
    ∀ z : Hist, r.valid z →
    ∀ rows : NativeRows n Λ (r.terminalCost z) r.a (C*(n:ℝ)⁻¹^2) 1,
      jReal (jMatrix n) (graphC (occupiedNative j (seam A)) rows.raw) →
      let F := terminalGraph j A rows.raw
      Witness p.s p.c j (3^p.j) A rows.raw F ∧
      ‖modeProjection F - poleSample p.s n‖ ≤
        (readRate p.s (totalPrice p.D (historyPrice r C))+1)*(n:ℝ)⁻¹ ∧
      ∀ a b, PairedRead F a b → ‖modeRead h k a b - w‖ < ε := by
  obtain ⟨w,t,y⟩ := continuum_value p.s u v
  refine ⟨w,t,y,?_⟩
  intro ε e
  obtain ⟨x,b,f⟩ := lines_exist p.s
  obtain ⟨L,g⟩ := history_identification (Λ:=Λ) p r hC f h k e
  refine ⟨L,?_⟩
  intro i l a n _ d A q j z hv rows hG
  have o := (g i l a n d).2 A q j z hv rows hG
  refine ⟨o.1,o.pole,?_⟩
  rw [←y x b f]
  exact o.2.2

theorem simultaneous :
    ∃ c : ℝ, ∃ N : ℕ, 0 < c ∧ 0 < N ∧ capBound c N ∧
    ∀ (p : PatchChoice) (r : OriginalHistory Hist) (Λ : Type*) (C D w T : ℝ), 0 ≤ C →
    ∀ a ∈ box, ∀ b ∈ box, (a,b) ∈ offPeriods →
    ∃ P : ℝ, 0 < P ∧ ∃ M₀ J : ℕ, 0 < M₀ ∧
    ∀ k : ℕ, 0 < k → ∀ᶠ x : ℝ in atTop,
      let δ := shrinking x k
      let M := inverseRadius P δ M₀ N
      distinctTests a b δ ∧ M₀ ≤ M ∧ P < (M:ℝ)*δ^N ∧ (M:ℝ)*δ^N ≤ P + M₀ + 2 ∧
      ∀ (S : MagneticScales), S.x = x → ∀ (Y : Boxes S),
        ((32*3^Y.i:ℕ):ℝ) ≤ T*blockRadius x →
        ∀ i j : ℕ, J ≤ j → joint p r Λ C D w c N M Y i j a b δ := by
  obtain ⟨c,N,q,t,h⟩ := cap_power
  exact ⟨c,N,q,t,h,fun p r Λ _ D w T b _ ha _ hb z =>
    separated_response q h p r Λ b D w T ha hb z⟩

#print axioms XuGap.MagneticGrid.Regularity.physical_response
#print axioms XuGap.MagneticGrid.Regularity.magnetic_kernel
#print axioms XuGap.MagneticGrid.Regularity.magnetic_read
#print axioms XuGap.MagneticGrid.Regularity.simultaneous

end XuGap.MagneticGrid.Regularity
