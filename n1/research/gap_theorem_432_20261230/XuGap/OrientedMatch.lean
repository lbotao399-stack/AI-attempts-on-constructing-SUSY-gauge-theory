import XuGap.DottedProducts
import XuGap.NullAngular
import XuGap.OrientedSite
import XuGap.SegmentPrimitive

/-!
# Matching with the same oriented segment in both arguments

Use the actual first slot, displacement, null momentum and dotted
charge, with one choice of the general curl and boost frame.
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

variable [MeasurableSpace Λ] {A₀ : SpinKinematics Z.action} (o : OrientedSite C A₀ x s u)
  {M N : WilsonWord (H →L[ℂ] H)} {i : ℕ}

theorem CollisionSpin.unit_operator (k : K.v = r₀.Y) (hx : x ≠ 0)
    (ls : C.sharedRay a₀.U G.U (D.ev K.w) x s u)
    (a : WilsonAlong J n (K.ray (conj u)) (C.logN x s (F.oneForm (spaceVector x) (conj u))))
    (y : WilsonAlong J m M
      (C.logM x s (F.rayCurrent u) (F.oneForm (spaceVector x) (conj u)) o.primitive))
    (ha : C.HasParity false (h.localB src G)) (hc : 0 < c) :
    C.lineW x s (F.rayCurrent u) 1 c =
      J.rayAct u c (K.physical C L n (conj u) c) +
        bandAct (Z.spinBandBar c (conj (oppositeColumn u))) false
          ((C.full (h.localB src G) + J.restore m (M.integrated L)) c) +
        J.rayAct u c (C.full (g.higher r₀.Y) c) := by
  rw [(o.motion src).initial_cut hx hc L a y (ls.part L hc),h.local_action src G hc ha,
    K.physical_apply,k]
  simp only [Pi.add_apply,map_add]
  abel

include h src in
theorem CollisionSpin.matched (k : K.v = r₀.Y) (hx : x ≠ 0)
    (a : AngularStabilizer G β K.w)
    (ls : C.sharedRay a₀.U G.U (D.ev K.w) x s u)
    (y : WilsonAlong J n (K.ray (conj u)) (C.logN x s (F.oneForm (spaceVector x) (conj u))))
    (θ : PointAxes C o.turn.frame β)
    (j : WilsonAlong J m M
      (C.logM x s (F.rayCurrent u) (F.oneForm (spaceVector x) (conj u)) o.primitive))
    (k' : WilsonAlong J i N (C.logM o.turn.y o.turn.f o.turn.A o.turn.D o.turn.B))
    (p : ∀ j, C.dottedTerm j (g.act (S.component j r₀.Y))) :
    Nonempty (PhysicalMatch C x s u (oppositeColumn u) (K.physical C L n)) := by
  obtain ⟨hp,e⟩ := h.local_field src G a θ
  obtain ⟨q⟩ := o.turn.close L hx j k' e
  exact ⟨⟨_,_,q,g.odd_terms r₀.Y p,
    fun _ hc => h.unit_operator src G o k hx ls y j hp hc⟩⟩

end XuGap
