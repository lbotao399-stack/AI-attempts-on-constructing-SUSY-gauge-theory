import PairedWords.Freeze

/-! An explicit finite half-plane form for every continuous finite expansion with upper site and link support. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT MeasureTheory TwistedVacuum
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1AdjointAlgebraU01
open XuGap.ActualU1GaugeContinuityU01 XuGap.ActualU1WilsonFrameU01
open LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact LatticeDag.Exchange
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open LatticeMove
variable {n : ℕ} [NeZero n] {a : Fin 4} (h : EvenBox n)
variable {J K : Type} [Fintype J] [Fintype K] {B C : Config n → Obs n}

omit [NeZero n] in
theorem list_realization {l : List (Slot n)} (hl : confined (upper a) l) :
    ∃ w : List (Mode n a), w.map (highSlot h) = l := by
  induction l with
  | nil => exact ⟨[],rfl⟩
  | cons i l ih =>
    obtain ⟨w,hw⟩ := ih (fun j hj => hl j (by simp [hj]))
    let j : Mode n a := (⟨roll h a i.1,(roll_side h a _).mpr (hl i (by simp))⟩,i.2)
    refine ⟨j :: w,?_⟩
    simp only [List.map_cons,hw,j,highSlot,roll_twice]

theorem express_monomial (a : Fin 4) {f : Config n → ℂ} (hf : Continuous f)
    (w : List (Mode n a)) :
    Express h a (fun U => f (freeze a U) • mon (w.map (highSlot h))) := by
  let P : Basis n a Unit := {
    c := fun _ U => f (freeze a ((chart h a).cfg U))
    slots := fun _ => w
    inside := fun _ => inside_freeze h a f
    cont := fun _ => cont_freeze h a hf }
  refine ⟨Unit,inferInstance,P,fun U => ?_⟩
  simp [P,Basis.value,chart_involution]

theorem express_zero (a : Fin 4) : Express h a (fun _ => (0 : Obs n)) := by
  simpa using express_monomial h a (f := fun _ => 0) continuous_const []

theorem express_fixed {X : Obs n} (hx : X ∈ localized (upper a)) {f : Config n → ℂ}
    (hf : Continuous f) : Express h a (fun U => f (freeze a U) • X) := by
  induction hx using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨l,hl,rfl⟩ := hp
    obtain ⟨w,rfl⟩ := list_realization h hl
    exact express_monomial h a hf w
  | zero => simpa using express_zero (n := n) h a
  | add u v _ _ hu hv => simpa only [smul_add] using hu.add hv
  | smul c x _ hx =>
    have e (U : Config n) : f U • c • x = c • f U • x := smul_comm _ _ _
    simp only [e]
    exact hx.scale c

theorem express_crop (a : Fin 4) (hb : B ∈ Good n) :
    Express h a (fun U => crop a (B (freeze a U))) := by
  induction hb using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨f,hf,X,rfl⟩ := hp
    simp only [map_smul]
    exact express_fixed h (crop_inside a X) hf
  | zero => simpa using express_zero (n := n) h a
  | add u v _ _ hu hv => simpa only [Pi.add_apply,map_add] using hu.add hv
  | smul c x _ hx => simpa only [Pi.smul_apply,map_smul] using hx.scale c

theorem express (hb : B ∈ Good n) (hy : ∀ U, B U ∈ localized (upper a))
    (hc : ∀ U V, OnLinks (upper a) U V → B U = B V) : Express h a B := by
  have e : (fun U => crop a (B (freeze a U))) = B := by
    funext U
    rw [hc _ U (freeze_agrees a U),crop_eq (hy U)]
  exact e ▸ express_crop h a hb

#print axioms PairedWords.list_realization
#print axioms PairedWords.express_monomial
#print axioms PairedWords.express_zero
#print axioms PairedWords.express_fixed
#print axioms PairedWords.express_crop
#print axioms PairedWords.express

end PairedWords
end
