import XuGap.TestExpansion
import XuGap.ChiralProduct

/-!
# The first descendant in the actual Euclidean mean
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

variable {C} [MeasurableSpace Λ] {B : SpinKinematics Z.action} {u v z d t : WeylPair}
  {s l a b f : V} {w : Momentum} {g : Λ} {p : Bool} {n : ℕ}
variable {R : PointLorentz C B} (r : RestAxes B u)
variable {I : Type} {P₀ : Separated I V} {P : PointParity R}
  {ρ : SphereLaw} {φ : AngleTest} {L : I → ℝ → SpherePair V}
variable (p₀ : ProbeWard P P₀ L) (src : ScalarSource C s l) (hu : spinRay u 0 = 1)
    (Φ : TestExpansion P₀ (ρ.meanTest L s))
    (U : ∀ i, TestExpansion P₀ (ρ.sumTest L s (F.slotA (conj u) i (conj u))))

include src hu in
theorem ProbeWard.first (ρ : SphereLaw) (j : Fin 2) (i : I) :
    ρ.sumTest L s (F.slotA (conj u) j (conj u)) ()
      ((p₀.charge (oppositeColumn u)).move i) =ᶠ[atTop]
    ρ.meanTest L s () ((p₀.translation j (conj u)).move i) := by
  filter_upwards [(p₀.charge (oppositeColumn u)).tested ρ 1 i,
    (p₀.translation j (conj u)).center ρ 1 i] with t h e
  simp only [SphereLaw.sumTest,SphereLaw.meanTest,pairSum,h,e]
  exact pair_first _ _ _ (P.project_label src.scalar.1) (src.ray_closed _)
    (src.first_slot (oppositeColumn_det hu) _ _)

include p₀ src hu in
def ProbeWard.mean : MeanWard F u Φ.word where
  U i := (U i).word
  Q := (p₀.charge (oppositeColumn u)).move
  T i := (p₀.translation i (conj u)).move
  charge := (p₀.charge (oppositeColumn u)).one
  momentum i := (p₀.translation i (conj u)).one
  separated := p₀.first src hu ρ

variable {W : PointRotation (F.rightHook.q (spinUnit 1))}

theorem ProbeWard.reads (M : MeanInsertion P W s Φ.word)
    (e : ∀ i, ∀ᶠ t in atTop, (U i).word.localSum () t =
      M.coeff t (F.slotA (conj u) i (conj u))) :
    M.reads (p₀.mean src hu Φ U) := by
  filter_upwards [e 0,e 1] with t ht ht'
  change (∑ i, u i • (U i).word.localSum () t) = _
  rw [Fin.sum_univ_two,ht,ht',F.slot_ray,spinEval,map_add,map_smul,map_smul]

#print axioms XuGap.ProbeWard.first
#print axioms XuGap.ProbeWard.reads

end XuGap
