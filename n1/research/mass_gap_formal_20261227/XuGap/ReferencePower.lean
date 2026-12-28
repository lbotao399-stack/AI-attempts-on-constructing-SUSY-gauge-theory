import XuGap.ChartTrajectory

/-!
# Moving the energy bound into the fixed reference frame

At unit scale the adapted boost is a rotation. Its exact preservation
of the energy symbol moves the bound without comparing powers on
different cutoffs.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
variable (C : MultipletChart Z F) (e : GapScale) {x y : Spatial}


variable {C} {p : Bool} {s f : V} {j : ℝ} {u v : WeylPair}
  {T : SpinFrame Z u v} {m n : ℕ}

theorem SpinFrame.reference_cut (T : SpinFrame Z u v) (E : ℝ) (x : H) :
    (J.input E).includeBand ((Z.action.motion (T.boost physicalUnit).g).W x) =
      Z.action.transform (T.boost physicalUnit).g ((J.input E).includeBand x) := by
  let B := T.boost physicalUnit
  have h (k : Momentum) : (Z.action.momentum B.g (splitPosition k)).1 = k 0 := by
    rw [B.map]
    change boostTime 1 (B.axes k) = _
    rw [boostTime,B.time]
    ring
  have a : energySymbol E ∘ Z.action.momentum B.g = energySymbol E := by
    funext p
    have g : (Z.action.momentum B.g p).1 = p.1 := h (jointVector p)
    simp [Function.comp,energySymbol,g]
  have t := (Z.action.motion B.g).implement _ (energySymbol_bounded E) x
  rw [a] at t
  exact Subtype.ext t

theorem MultipletChart.full_entry (C : MultipletChart Z F) (s : V)
    {E : ℝ} (he : 0 < E) (x y : H) :
    ⟪x,C.full s E y⟫_ℂ =
      C.point s ((J.input E).includeBand x) ((J.input E).includeBand y) := by
  have h := C.point_entry physicalUnit s E he x y
  rw [C.at_unit,show (physicalUnit:ℝ) = 1 from rfl,mul_one] at h
  exact h

theorem SpinFrame.component.reference (h : T.component C j s f)
    {E : ℝ} (he : 0 < E) (x : H) :
    C.full f E ((Z.action.motion (T.boost physicalUnit).g).W x) =
      (Z.action.motion (T.boost physicalUnit).g).W (C.full s E x) := by
  apply ext_inner_left ℂ
  intro y
  obtain ⟨w,rfl⟩ := (Z.action.motion (T.boost physicalUnit).g).W.surjective y
  rw [(Z.action.motion _).W.inner_map_map,C.full_entry _ he,C.full_entry _ he,
    T.reference_cut,T.reference_cut,h physicalUnit]
  simp [boostFactor,physicalUnit]

theorem SpinFrame.component.lowComponent (h : T.component C j s f)
    {d : ℝ} (a : LowComponent C p s d) (hf : C.HasParity p f) :
    LowComponent C p f d := by
  obtain ⟨K,b⟩ := a.low
  refine ⟨hf,a.weight,K,fun E he hu => ?_⟩
  apply ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans (b E he hu))
  intro y
  obtain ⟨x,rfl⟩ := (Z.action.motion (T.boost physicalUnit).g).W.surjective y
  rw [h.reference he,LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map]
  exact (C.full s E).le_of_opNorm_le (b E he hu) x

#print axioms XuGap.SpinFrame.reference_cut
#print axioms XuGap.MultipletChart.full_entry
#print axioms XuGap.SpinFrame.component.reference
#print axioms XuGap.SpinFrame.component.lowComponent

end XuGap
