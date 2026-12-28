import XuGap.MultipletAction
import XuGap.InteriorBands

/-!
# No separate band actions or transfer assumptions for the multiplet
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace
namespace XuGap

variable {H L ι V τ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Group L] [TopologicalSpace L] [AddCommGroup V] [Module ℂ V]
    {S : JointSpectrum H} {X : ContinuumSector S L ι}
    {F : PointMultiplet X.fields.susy V τ} (a : MultipletLabels X F)
    {E : ℝ}

theorem MultipletLabels.on_cut (he : 0 ≤ E) (p : Bool) (v : V) :
    PointLimitOn (X.energy.core he) (fun n => F.smear (a.tests n) p v) (a.part E p v) :=
  a.weak p v E

def MultipletLabels.actions (he : 0 ≤ E) : BandActions F X.energy a.read E where
  part := a.part E
  split _ := rfl
  Q i v p := by
    have h := a.on_cut he (!p) (F.Q i v)
    simp only [F.hQ,Bool.not_not] at h
    exact h.unique ((a.on_cut he p v).undotted (G := X.fields.susy) i p)
  bar i v p := by
    have h := a.on_cut he (!p) (F.bar i v)
    simp only [F.hbar,Bool.not_not] at h
    exact h.unique ((a.on_cut he p v).dotted (G := X.fields.susy) i p)

theorem MultipletLabels.band_actions (E : ℝ) (he : 0 < E) (_ : E ≤ 1/8) :
    Nonempty (BandActions F X.energy a.read E) := ⟨a.actions he.le⟩

theorem MultipletLabels.bands (v : V) :
    OuterBands (S.shellMotion X.ground) (a.read v) :=
  S.outerBands X.ground _ (fun _ _ _ => a.nested v le_rfl)

theorem MultipletLabels.odd {v : V} (hv : ∀ f, F.smear f false v = 0) (he : 0 ≤ E) :
    a.read v E = a.part E true v := by
  have h : PointLimitOn (X.energy.core he) (fun n => F.smear (a.tests n) false v) 0 := by
    intro x y
    simp only [hv,LinearMap.zero_apply,ContinuousLinearMap.zero_apply,inner_zero_right]
    exact tendsto_const_nhds
  rw [(a.actions he).split v]
  change a.part E false v + a.part E true v = _
  rw [(a.on_cut he false v).unique h,zero_add]

theorem MultipletLabels.Q_odd {v : V} (hv : ∀ f, F.smear f false v = 0) (he : 0 ≤ E)
    (i : Fin 2) :
    a.read (F.Q i v) E = bandAct (X.fields.susy.bandQ X.energy i E) true (a.read v E) := by
  let b := a.actions he
  have e : b.part false v = 0 := add_right_cancel
    ((b.split v).symm.trans ((a.odd hv he).trans (zero_add _).symm))
  rw [b.split,b.split,← show (!true) = false from rfl,b.Q]
  simp only [Bool.not_true]
  have k := b.Q i v false
  simp only [Bool.not_false,e,map_zero] at k
  rw [k,e,zero_add,add_zero]

theorem MultipletLabels.bar_odd {v : V} (hv : ∀ f, F.smear f false v = 0) (he : 0 ≤ E)
    (i : Fin 2) :
    a.read (F.bar i v) E = bandAct (X.fields.susy.bandBar X.energy i E) true (a.read v E) := by
  let b := a.actions he
  have e : b.part false v = 0 := add_right_cancel
    ((b.split v).symm.trans ((a.odd hv he).trans (zero_add _).symm))
  rw [b.split,b.split,← show (!true) = false from rfl,b.bar]
  simp only [Bool.not_true]
  have k := b.bar i v false
  simp only [Bool.not_false,e,map_zero] at k
  rw [k,e,zero_add,add_zero]

#print axioms XuGap.MultipletLabels.on_cut
#print axioms XuGap.MultipletLabels.band_actions
#print axioms XuGap.MultipletLabels.bands
#print axioms XuGap.MultipletLabels.odd
#print axioms XuGap.MultipletLabels.Q_odd
#print axioms XuGap.MultipletLabels.bar_odd

end XuGap
