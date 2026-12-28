import XuGap.PointRotation

/-!
# Translation of the two-site mean in the physical dotted frame

Move the charges and the two translations at separated points.
Only then take a common scalar finite part and contract with the ray.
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


structure MeanWard (F : PointMultiplet Z.fields.susy V τ)
    (u : WeylPair) (Φ : AngularWord P Unit) where
  U : Fin 2 → AngularWord P Unit
  Q : I → I
  T : Fin 2 → I → I
  charge : ∀ i v, P.eval i (F.rightHook.q (oppositeColumn u) v) = P.eval (Q i) v
  momentum : ∀ i j v, P.eval j (F.rightHook.p i (conj u) v) = P.eval (T i j) v
  separated : ∀ i j, (U i).test () (Q j) =ᶠ[atTop] Φ.test () (T i j)

theorem MeanWard.translation (h : MeanWard F u Φ) (L : FinitePart) :
    F.rightHook.q (oppositeColumn u) (meanComponent L h.U u) =
      F.nullD u (Φ.part L ()) := by
  have hi (i : Fin 2) : F.rightHook.q (oppositeColumn u) ((h.U i).part L ()) =
      F.rightHook.p i (conj u) (Φ.part L ()) :=
    (h.U i).mean_relation L Φ () () _ _ _ _ h.charge (h.momentum i) (h.separated i)
  simp only [PointMultiplet.nullD,meanComponent,map_sum,map_smul,hi,
    LinearMap.sum_apply,LinearMap.smul_apply]

structure ScalarRoot (C : MultipletChart Z F) (s l : V)
    (L : FinitePart) (S : DottedSpin V WeylPair) (Φ : AngularWord P Unit) where
  Y : V
  reference : S.q = F.rightHook.q (spinUnit 1)
  relation : Φ.part L () - (C.mean s)^2 • l = S.q Y
  nonzero : (C.mean s)^2 ≠ 0
  target : S.target (Φ.part L () - (C.mean s)^2 • l) = Φ.part L () - (C.mean s)^2 • l

theorem ScalarRoot.at_frame (h : ScalarRoot C s l L S Φ)
    (g : DottedFrame S (conj u) (F.rightHook.q (oppositeColumn u)))
    (invariant : ∀ v ∈ ({Φ.part L (),l} : Set V), g.act v = v) :
    Φ.part L () - (C.mean s)^2 • l = F.rightHook.q (oppositeColumn u) (g.Y h.Y) := by
  apply g.project_root h.Y _ h.relation h.target
  rw [map_sub,map_smul,invariant _ (by simp : Φ.part L () ∈ ({Φ.part L (),l} : Set V)),
    invariant _ (by simp : l ∈ ({Φ.part L (),l} : Set V))]

#print axioms XuGap.MeanWard.translation
#print axioms XuGap.ScalarRoot.at_frame

end XuGap
