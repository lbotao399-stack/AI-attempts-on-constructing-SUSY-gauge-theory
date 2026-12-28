import XuGap.CollisionSpin

/-!
# The directional local coefficient on the chosen spatial ray

Both terms are evaluated with the same finite part and the same
dotted and undotted translations.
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

variable (h : CollisionSpin r₀ a₀ g β ρ) (src : ScalarSource C s l)
  (G : AngularMotion D K.N (conj u) (F.nullD u) (F.rightHook.q (oppositeColumn u)))

def CollisionSpin.localB : V := h.primitive src + G.primitive L K.w

theorem CollisionSpin.local_split :
    meanComponent L a₀.U u + G.U.part L (D.ev K.w) =
      F.nullD u (S.fundamental r₀.Y (conj u) + K.angular L (conj u)) +
        F.rightHook.q (oppositeColumn u) (h.localB src G) + F.nullD u (g.higher r₀.Y) := by
  have e : G.U.part L (D.ev K.w) = F.nullD u (K.angular L (conj u)) +
      F.rightHook.q (oppositeColumn u) (G.primitive L K.w) :=
    G.displacement L K.w K.L K.hL
  rw [h.identity src,e,CollisionSpin.localB,map_add,map_add]
  abel

theorem CollisionSpin.local_action (hc : 0 < c) (ha : C.HasParity false (h.localB src G)) :
    C.full (meanComponent L a₀.U u + G.U.part L (D.ev K.w)) c =
      J.rayAct u c (C.full (S.fundamental r₀.Y (conj u) + K.angular L (conj u)) c) +
        bandAct (Z.spinBandBar c (conj (oppositeColumn u))) false (C.full (h.localB src G) c) +
        J.rayAct u c (C.full (g.higher r₀.Y) c) := by
  rw [h.local_split src G,map_add,map_add,Pi.add_apply,Pi.add_apply,C.null_momentum hc,
    C.polar_bar ha.1 _ hc.le,C.null_momentum hc]

theorem CollisionSpin.local_field (a : AngularStabilizer G β K.w) (θ : PointAxes C T β) :
    C.HasParity false (h.localB src G) ∧
      ∃ f, C.HasParity false f ∧ T.component C 2 (h.localB src G) f :=
  θ.combine (h.weights src) (G.point_weights L K.w β a.parity a.boost)

#print axioms XuGap.CollisionSpin.local_split
#print axioms XuGap.CollisionSpin.local_action
#print axioms XuGap.CollisionSpin.local_field

end XuGap
