import XuGap.PolarCharge

/-!
# The two product variations and the common null translation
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

variable {p q : Bool} {u v : V} {b : ℝ}

omit [CompleteSpace H] in
theorem bandAct_translation (P A : H →L[ℂ] H) :
    bandAct (descentPhase • P) false A = translationAction P A := by
  change rotatedAction _ false A = _
  rw [rotatedAction,LinearMap.smul_apply,gradedAction_scalar,smul_smul,descentPhase_sq]
  rfl

theorem MultipletChart.pair_bar (s : x ≠ y) (z : WeylPair)
    (hu : SingleParity F p u) (hv : SingleParity F q v) (hb : 0 < b) :
    bandAct (Z.spinBandBar (b*e) (conj z)) (p ^^ q) (C.pair e s u v b) =
      C.pair e s (F.rightHook.q z u) v b +
        (if p then -C.pair e s u (F.rightHook.q z v) b
          else C.pair e s u (F.rightHook.q z v) b) :=
  C.leibniz e (Z.spin_family (conj z)).2
    (fun _ hd => C.polar_bar hu z hd.le) (fun _ hd => C.polar_bar hv z hd.le) s hb

theorem MultipletChart.pair_Q (s : x ≠ y) (z : WeylPair)
    (hu : SingleParity F p u) (hv : SingleParity F q v) (hb : 0 < b) :
    bandAct (Z.spinBandQ (b*e) z) (p ^^ q) (C.pair e s u v b) =
      C.pair e s (F.leftHook.q z u) v b +
        (if p then -C.pair e s u (F.leftHook.q z v) b
          else C.pair e s u (F.leftHook.q z v) b) :=
  C.leibniz e (Z.spin_family z).1
    (fun _ hd => C.polar_Q hu z hd.le) (fun _ hd => C.polar_Q hv z hd.le) s hb

theorem MultipletChart.pair_ray (s : x ≠ y) (z : WeylPair) (u v : V) (hb : 0 < b) :
    translationAction (J.rayMoment (b*e) z) (C.pair e s u v b) =
      C.pair e s (F.rightHook.direction u z (conj z)) v b +
        C.pair e s u (F.rightHook.direction v z (conj z)) b := by
  have h (w : V) (d : ℝ) (hd : 0 < d) :
      C.full (F.rightHook.direction w z (conj z)) d =
        bandAct (descentPhase • J.rayMoment d z) false (C.full w d) := by
    rw [bandAct_translation,C.ray_action hd.le]
  rw [← bandAct_translation]
  exact C.leibniz e ((Z.ray_family z).scale descentPhase) (h u) (h v) s hb

#print axioms XuGap.bandAct_translation
#print axioms XuGap.MultipletChart.pair_bar
#print axioms XuGap.MultipletChart.pair_Q
#print axioms XuGap.MultipletChart.pair_ray

end XuGap
