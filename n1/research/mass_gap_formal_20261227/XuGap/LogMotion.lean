import XuGap.LineVariation
import XuGap.RadialDescent

/-!
# Motion at positive separation in logarithmic units

All three terms are operator-valued functions on the same energy
band. Motion and continuity hold for negative and positive log radius.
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

variable {u z : WeylPair} {s a d b : V}

variable (A : MovingSite F x u z s a d b) {r c : ℝ}

def JointSpectrum.rayAct (J : JointSpectrum H) (u : WeylPair) (c : ℝ) :=
  bandAct (descentPhase • J.rayMoment c u) false

def MultipletChart.logN (x : Spatial) (s d : V) (c t : ℝ) :=
  (Real.exp t : ℂ) • C.lineN x s d (Real.exp t) c

def MultipletChart.logM (x : Spatial) (s a d b : V) (c t : ℝ) :=
  (Real.exp t : ℂ) • C.lineM x s a d b (Real.exp t) c

theorem MultipletChart.line_cont {p q : Bool} (hs : SingleParity F p s)
    (ha : SingleParity F q a) (hx : x ≠ 0) (c : ℝ) :
    Continuous (fun t => C.linePair physicalUnit x (-x) s a (Real.exp t) c) := by
  rw [continuous_iff_continuousAt]
  intro t
  exact (C.opposite_motion hs ha (two_sites (Real.exp_pos t) hx) c).continuousAt.comp
    Real.continuous_exp.continuousAt

theorem MultipletChart.logN_cont {p q : Bool} (hs : SingleParity F p s)
    (hd : SingleParity F q d) (hx : x ≠ 0) (c : ℝ) :
    Continuous (C.logN x s d c) :=
  (Complex.continuous_ofReal.comp Real.continuous_exp).smul
    ((C.line_cont hd hs hx c).sub (C.line_cont hs hd hx c))

include A in
theorem MovingSite.logM_cont (hx : x ≠ 0) (c : ℝ) :
    Continuous (C.logM x s a d b c) :=
  (Complex.continuous_ofReal.comp Real.continuous_exp).smul
    (((C.line_cont A.primitive A.scalar hx c).sub (C.line_cont A.scalar A.primitive hx c)).add
      ((C.line_cont A.velocity A.current hx c).add (C.line_cont A.current A.velocity hx c)))

include A in
theorem MovingSite.outward (hx : x ≠ 0) (hc : 0 < c) (t : ℝ) :
    HasDerivAt (fun w => C.lineW x s a (Real.exp w) c)
      (J.rayAct u c (C.logN x s d c t) +
        bandAct (Z.spinBandBar c (conj z)) false (C.logM x s a d b c t)) t := by
  have h := two_sites (Real.exp_pos t) hx
  have k := (A.slope C h c).scomp t (Real.hasDerivAt_exp t)
  rw [A.displace C h hc] at k
  rw [JointSpectrum.rayAct,MultipletChart.logN,MultipletChart.logM,
    map_smul,map_smul,bandAct_translation,← smul_add,Complex.coe_smul]
  exact k

#print axioms XuGap.MultipletChart.line_cont
#print axioms XuGap.MultipletChart.logN_cont
#print axioms XuGap.MovingSite.logM_cont
#print axioms XuGap.MovingSite.outward

end XuGap
