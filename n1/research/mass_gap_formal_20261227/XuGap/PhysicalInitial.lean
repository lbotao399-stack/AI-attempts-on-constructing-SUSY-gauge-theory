import XuGap.SegmentIntegral

/-!
# The radial part of the initial condition on a physical energy cut

Integrate outwards from exp(-t) to one. The orientation is fixed by
the physical motion identity, before taking the common finite part.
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

variable {z : WeylPair} {M N : WilsonWord (H →L[ℂ] H)} {m n : ℕ}
  (A : MovingSite F x u z s a d b)

include A in
theorem MovingSite.inward (C : MultipletChart Z F) (hx : x ≠ 0) (hc : 0 < c) (t : ℝ) :
    C.lineW x s a 1 c = C.lineW x s a (Real.exp (-t)) c +
      (J.rayAct u c (∫ w in (-t)..(0:ℝ), C.logN x s d c w) +
        bandAct (Z.spinBandBar c (conj z)) false
          (∫ w in (-t)..(0:ℝ), C.logM x s a d b c w)) := by
  rw [intervalIntegral.integral_symm,intervalIntegral.integral_symm (b := -t),
    map_neg,map_neg,← neg_add,← A.integrated C hx hc]
  abel

include A in
theorem MovingSite.initial_cut (hx : x ≠ 0) (hc : 0 < c) (P : FinitePart)
    (k : WilsonAlong J n N (C.logN x s d))
    (h : WilsonAlong J m M (C.logM x s a d b))
    {W : H →L[ℂ] H}
    (l : P.HasValue (fun t => C.lineW x s a (Real.exp (-t)) c) W) :
    C.lineW x s a 1 c = W +
      (J.rayAct u c (J.restore n (N.integrated P) c) +
        bandAct (Z.spinBandBar c (conj z)) false (J.restore m (M.integrated P) c)) := by
  have t := l.add (((k.radial P hc).map (J.rayAct u c)).add
    ((h.radial P hc).map (bandAct (Z.spinBandBar c (conj z)) false)))
  exact (P.constant _).unique (t.congr (Eventually.of_forall (fun w =>
    (A.inward C hx hc w).symm)))

#print axioms XuGap.MovingSite.inward
#print axioms XuGap.MovingSite.initial_cut

end XuGap
