import XuGap.WeightedPair
import XuGap.UnitTurn

/-!
# Boost response at a positive inward radius

The scalar can have a vacuum part. Only parity and the four
one-point transformation laws enter here.
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate ENNReal SchwartzMap
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {x : Spatial} {u z : WeylPair} {s a d b : V} {c : ℝ}
    (C : MultipletChart Z F)
variable {C} {y : Spatial} {v : WeylPair} {T : SpinFrame Z u v}
    {s' a' d' b' : V} {p q : Bool} {i j : ℝ}

theorem SpinFrame.component.unit (h : T.component C i a a') :
    T.unitTurn i (C.full a) (C.full a') := by
  intro E
  apply SliceTurn.congr ((h E).slice physicalUnit)
  · intro c _
    simp [MultipletChart.scaledPoint,physicalUnit]
  intro c _
  simp [MultipletChart.scaledPoint,physicalUnit]

theorem SpinFrame.component.inward (h : T.component C i a a')
    (k : T.component C j b b') (f : T.separation x y) (hx : x ≠ 0)
    (sa : SingleParity F p a) (sb : SingleParity F q b)
    (sa' : SingleParity F p a') (sb' : SingleParity F q b') {r : ℝ} (hr : 0 < r) :
    T.unitTurn (i+j) (C.linePair physicalUnit x (-x) a b r)
      (C.linePair physicalUnit y (-y) a' b' r) := by
  have e : T.separation (r • x) (r • y) := by
    intro E
    rw [map_smul,map_smul,map_smul,f E]
  have g := h.pair k e (smul_ne_zero hr.ne' hx) sa sb sa' sb' 0
  intro E
  apply SliceTurn.congr (g physicalUnit E) <;>
    intro c _ <;> simp [MultipletChart.scaledPair,magnify,physicalUnit,
      MultipletChart.linePair,smul_neg]

theorem SpinFrame.inward_turn (f : T.separation x y) (hx : x ≠ 0)
    (hs : T.component C 0 s s') (ha : T.component C (3/2) a a')
    (hd : T.component C (1/2) d d') (hb : T.component C 2 b b')
    (ps : SingleParity F false s) (pa : SingleParity F true a)
    (pd : SingleParity F true d) (pb : SingleParity F false b)
    (ps' : SingleParity F false s') (pa' : SingleParity F true a')
    (pd' : SingleParity F true d') (pb' : SingleParity F false b') (t : ℝ) :
    T.unitTurn 2 (fun c => C.logM x s a d b c t) (fun c => C.logM y s' a' d' b' c t) := by
  have h₁ := hb.inward hs f hx pb ps pb' ps' (Real.exp_pos t)
  have h₂ := hs.inward hb f hx ps pb ps' pb' (Real.exp_pos t)
  have h₃ := hd.inward ha f hx pd pa pd' pa' (Real.exp_pos t)
  have h₄ := ha.inward hd f hx pa pd pa' pd' (Real.exp_pos t)
  norm_num at h₁ h₂ h₃ h₄
  intro E
  exact SliceTurn.scale (SliceTurn.add (SliceTurn.sub (h₁ E) (h₂ E))
    (SliceTurn.add (h₃ E) (h₄ E))) (Real.exp t : ℂ)

#print axioms XuGap.SpinFrame.component.unit
#print axioms XuGap.SpinFrame.component.inward
#print axioms XuGap.SpinFrame.inward_turn

end XuGap
