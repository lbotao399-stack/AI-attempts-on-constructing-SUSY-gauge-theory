import XuGap.ActualStationaryHistoryRead948

/-! Connect actual varying-depth native row records to the uniform
cutoff receiver with the original independent degree-one/two contraction
radii. No new choice of a fitted graph is made. -/
noncomputable section
namespace XuGap.ActualStationaryHistoryProvider948
open scoped Matrix BigOperators
open Matrix
open XuGap.ActualStationaryCountableNative948 XuGap.ActualStationaryGraphReality948
open XuGap.ActualStationaryHistoryRead948
open XuGap.ActualNativeStationaryGraph XuGap.ActualMagneticGraphBound
open XuGap.ActualNativePhysicalSignMatrix XuGap.ActualNativePhysicalSignJ
open XuGap.ActualNativeQuaternionicMatrix XuGap.ActualMagneticGraphProjector
open XuGap.ActualMagneticGraphClosure XuGap.ActualNativeTorusWeight XuGap.ActualNativePhysicalSignDefect
open XuGap.NativeStationaryGraphHistory947
variable {Hist Λ : Type*}

/-- These are the actual row masses of one selected primary history.
The recurrence and degree-two generation dependence are explicitly
recorded, not inferred from boundedness of an arbitrary terminal matrix. -/
structure OriginalHistory (Hist : Type*) where
  valid : Hist → Prop
  depth : Hist → ℕ
  m1 : Hist → ℕ → ℝ
  m2 : Hist → ℕ → ℝ
  B1 : ℝ
  B2 : ℝ
  hB1 : 0 ≤ B1
  hB2 : 0 ≤ B2
  init1 : ∀ h, valid h → m1 h 0 = 0
  init2 : ∀ h, valid h → m2 h 0 = 0
  step1 : ∀ h, valid h → ∀ t, t < depth h → m1 h (t+1) ≤ B1+(1/2:ℝ)*m1 h t
  step2 : ∀ h, valid h → ∀ t, t < depth h → m1 h t ≤ 2*B1 → m1 h (t+1) ≤ 2*B1 →
    m2 h (t+1) ≤ B2+(1/2:ℝ)*m2 h t
  a : ℝ
  ha : 0 < a

def OriginalHistory.terminalCost (r : OriginalHistory Hist) (h : Hist) :=
  combinedMajorant r.m1 r.m2 r.depth h

def OriginalHistory.ceiling (r : OriginalHistory Hist) := 2*r.B1+2*r.B2

theorem OriginalHistory.terminal_le (r : OriginalHistory Hist) (h : Hist) (hv : r.valid h) :
    r.terminalCost h ≤ r.ceiling :=
  combined_majorant_uniform r.valid r.depth r.m1 r.m2 r.B1 r.B2 r.hB1 r.hB2
    r.init1 r.init2 r.step1 r.step2 h hv

def raiseCeiling {n : ℕ} [NeZero n] {a ε B A A' : ℝ}
    (r : NativeRows n Λ A a ε B) (h : A ≤ A') : NativeRows n Λ A' a ε B where
  z := r.z
  t := r.t
  hr := r.hr
  hc := r.hc
  first := r.first
  second := r.second
  wind := r.wind
  summable := r.summable
  left := fun i => (r.left i).trans h
  right := fun j => (r.right j).trans h

/-- Ceiling change preserves the actual complete row sum definitionally. -/
theorem raiseCeiling_raw {n : ℕ} [NeZero n] {a ε B A A' : ℝ}
    (r : NativeRows n Λ A a ε B) (h : A ≤ A') : (raiseCeiling r h).raw = r.raw := rfl

theorem OriginalHistory.native_read (r : OriginalHistory Hist) (h : Hist) (hv : r.valid h)
    (n : ℕ) [NeZero n] (C : ℝ) (hC : 0 ≤ C) (hsmall : C*(n:ℝ)⁻¹^2 ≤ 1)
    (rows : NativeRows n Λ (r.terminalCost h) r.a (C*(n:ℝ)⁻¹^2) 1)
    (H : M n) (hH : jReal (jMatrix n) H) (hG : jReal (jMatrix n) (graphC H rows.raw)) :
    let G' := spinAverage rows.raw
    let price := r.ceiling*(C+4/(r.a/2)^2)
    jReal (jMatrix n) G' ∧
    rowBound (stationaryWeight n (rootRate r.a)) G' (price*(n:ℝ)⁻¹^2) ∧
    colBound (stationaryWeight n (rootRate r.a)) G' (price*(n:ℝ)⁻¹^2) ∧
    graphC H G' = graphC H rows.raw ∧
    graphF H (graphC H G') = graphF H (graphC H rows.raw) := by
  let rows' := raiseCeiling rows (r.terminal_le h hv)
  have hp : 0 ≤ r.ceiling := by unfold ceiling; linarith [r.hB1,r.hB2]
  exact read_at_cutoff rows' r.ha hp hC hsmall H hH hG

end XuGap.ActualStationaryHistoryProvider948
end

#print axioms XuGap.ActualStationaryHistoryProvider948.OriginalHistory.terminal_le
#print axioms XuGap.ActualStationaryHistoryProvider948.raiseCeiling_raw
#print axioms XuGap.ActualStationaryHistoryProvider948.OriginalHistory.native_read
