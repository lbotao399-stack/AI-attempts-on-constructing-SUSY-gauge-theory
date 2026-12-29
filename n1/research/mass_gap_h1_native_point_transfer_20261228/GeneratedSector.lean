import D4Bridge.IntrinsicGrade

/-! Construct the selected sector from compact translations, the tagged Lorentz action and the Stone derivatives. The proof of both grading identities uses cyclicity directly. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

variable {H W Λ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [AddCommGroup W] [Module ℂ W] [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    (F : ContinuumFields J.resolution (Bool × W)) (T : LorentzAction J Λ) (ρ : Λ →* Module.End ℂ W)
    (tag : ∀ i, F.parity i = i.1)
    (dense : Dense (↑(F.generated.map J.resolution.smooth.subtype) : Set H))
    (stable : ∀ t : ℝ, J.U (t • coordinateAxis 0) F.vacuum = F.vacuum)
    (simple : ∀ v : H, (∀ x : Momentum, J.U (splitPosition x) v = v) →
      v ∈ Submodule.span ℂ ({(F.vacuum : H)} : Set H))
    (fixed : ∀ g, (T.motion g).W F.vacuum = F.vacuum)
    (stone : ∀ j, ∀ v : J.resolution.smooth, HasDerivAt (fun t : ℝ => J.U (t • coordinateAxis j) v)
      (Complex.I • (F.susy.P j v : H)) 0)
    (hTrans : ∀ i (f : SpaceTest), HasCompactSupport ⇑f → ∀ y (v : J.resolution.smooth),
      J.translate y ((F.smear i f).act v) =
        (F.smear i (actualTestShift y f)).act (J.translate y v))
    (hCov : ∀ g i (f : SpaceTest), HasCompactSupport ⇑f → ∀ v : J.resolution.smooth,
      T.transform g ((F.smear i f).act v) =
        (F.smear (i.1,ρ g i.2) (actualShapePush (T.position g) f)).act (T.transform g v))

omit [AddCommGroup W] [Module ℂ W] in
include hTrans dense in
theorem generated_translation_grade (ground : J.cut 0 F.vacuum = F.vacuum)
    (p : FourMomentum) :
    Commute F.grade.sign (J.U p) := by
  let y := jointVector p
  let L : Module.End ℂ J.resolution.smooth :=
    { toFun := J.translate y
      map_add' := fun v w => Subtype.ext (map_add (J.U (splitPosition y)) (v:H) (w:H))
      map_smul' := fun c v => Subtype.ext (map_smul (J.U (splitPosition y)) c (v:H)) }
  have eq : splitPosition y = p := actualPresectorSplit_joint p
  have f : L F.vacuum = F.vacuum := Subtype.ext (J.fixed_of_ground ground _)
  have ext (v : J.resolution.smooth) : (L v : H) = J.U p v := by
    change J.U (splitPosition y) v = _
    rw [eq]
  apply ContinuousLinearMap.ext
  exact grade_on_space F L f (fun i t ht => ⟨i,actualTestShift y t,rfl,hTrans i t ht y⟩)
    dense (J.U p) ext

include hCov tag fixed dense in
theorem generated_lorentz_grade (g : Λ) (v : H) :
    F.grade.sign ((T.motion g).W v) = (T.motion g).W (F.grade.sign v) := by
  apply grade_on_space F (moveCore T g) (Subtype.ext (fixed g)) _ dense (T.motion g).W
    (fun _ => rfl) v
  intro i f hf
  exact ⟨(i.1,ρ g i.2),actualShapePush (T.position g) f,by rw [tag,tag],hCov g i f hf⟩

def generatedSector : ContinuumSector J Λ (Bool × W) :=
  let gen := fun j => actualTranslationGenerator_of_derivative J j (F.susy.P j) (stone j)
  let ground := actualPresector_ground_of_fixed J (F.susy.P 0) (gen 0) F.vacuum stable
  let r := IsTranslationGenerator.cutoff (gen 0)
  actualTaggedOriginalSector F T ρ
    (actualGraphCyclic_from_originalHilbert F ground hTrans dense)
    ground (actualPresector_unique_from_invariantSpan J F.vacuum F.normalized simple)
    fixed gen (generated_translation_grade F dense hTrans ground)
    (generated_lorentz_grade F T ρ tag dense fixed hCov)
    (actualPresectorQ_move J F.susy r gen) (actualPresectorBar_move J F.susy r gen) hTrans hCov

#print axioms XuGap.NativeSchwartz.generated_translation_grade
#print axioms XuGap.NativeSchwartz.generated_lorentz_grade
#print axioms XuGap.NativeSchwartz.generatedSector
end XuGap.NativeSchwartz
