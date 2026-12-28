import XuGap.MeanWard

/-!
# Spin of the Euclidean mean and the projected primitive

Use covariance of the local coefficients of the angular mean.
The finite part is a fixed linear functional, common to both spins.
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


variable {C} {s a d b f w : V} {u v : WeylPair} {p : Bool} {r t c j : ℝ}
    {T : SpinFrame Z u v}
variable {Ω A B I : Type} [MeasurableSpace Ω]
  [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℂ A]
  [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℂ B]
  {D : AngularExpansion Ω A B} {P : Separated I V} {S : DottedSpin V WeylPair}
  {K : UnitGradient D S P (H →L[ℂ] H)} {L : FinitePart} {n m : ℕ} {z : WeylPair}
variable {l : V}
variable {g : DottedFrame S (conj u) (F.rightHook.q (oppositeColumn u))}
  {β : PointBoost (F.rightHook.q (oppositeColumn u))}
  {Φ : AngularWord P Unit}

variable {r₀ : ScalarRoot C s l L S Φ} {a₀ : MeanWard F u Φ}
  {ρ : PointRotation (F.rightHook.q (oppositeColumn u))}


def AngularWord.fieldSum (U : Fin 2 → AngularWord P Unit) (u : WeylPair) (t : ℝ) : V :=
  ∑ i, u i • ∑ k, (U i).c k t • (U i).field () k

def MeanCovariant (U : Fin 2 → AngularWord P Unit) (u : WeylPair)
    (M : Module.End ℂ V) (c : ℂ) :=
  ∀ᶠ t in atTop, M (AngularWord.fieldSum U u t) = c • AngularWord.fieldSum U u t

theorem MeanCovariant.part {U : Fin 2 → AngularWord P Unit} {M : Module.End ℂ V}
    {c : ℂ} (h : MeanCovariant U u M c) (L : FinitePart) :
    M (meanComponent L U u) = c • meanComponent L U u := by
  apply P.detects
  intro i
  have a (N : Module.End ℂ V) :
      L.value (fun t => P.eval i (N (AngularWord.fieldSum U u t))) =
        P.eval i (N (meanComponent L U u)) := by
    let J := (P.eval i).comp N
    have hm := L.sum Finset.univ (fun k t => u k • J ((U k).localSum () t))
      (fun k => u k • J ((U k).part L ())) (fun k => ((U k).local_value L J ()).smul (u k))
    simpa only [AngularWord.fieldSum,meanComponent,AngularWord.localSum,J,
      LinearMap.comp_apply,map_sum,map_smul] using L.scalar hm
  let T := c • LinearMap.id (R := ℂ) (M := V)
  change P.eval i (M _) = P.eval i (T (meanComponent L U u))
  rw [← a M, ← a T]
  apply L.eventual
  filter_upwards [h] with t ht
  rw [ht]
  rfl

#print axioms XuGap.MeanCovariant.part

end XuGap
