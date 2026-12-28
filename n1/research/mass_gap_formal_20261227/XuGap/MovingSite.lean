import XuGap.SiteDescent
import XuGap.PairRules

/-!
# Single-point identities used on one spatial line

The displacement x is the positive site velocity, such as w/2.
The spinor z specifies the complementary dotted charge. The
component d is the contraction with x, with no factor of radius.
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

structure MovingSite (F : PointMultiplet Z.fields.susy V τ) (x : Spatial) (u z : WeylPair)
    (s a d b : V) : Prop where
  scalar : SingleParity F false s
  current : SingleParity F true a
  velocity : SingleParity F true d
  primitive : SingleParity F false b
  closed : F.rightHook.q z s = 0
  first : F.rightHook.q z a = F.rightHook.direction s u (conj u)
  along : F.rightHook.q z d = F.speed physicalUnit x s
  curl : F.speed physicalUnit x a =
    F.rightHook.direction d u (conj u) + F.rightHook.q z b

theorem PointMultiplet.opposite (F : PointMultiplet Z.fields.susy V τ)
    (e : GapScale) (x : Spatial) (s : V) :
    F.speed e (-x) s = -F.speed e x s := by
  simp only [PointMultiplet.speed,PointMultiplet.vector,map_neg,smul_neg,PiLp.neg_apply,
    Complex.ofReal_neg,neg_smul,Finset.sum_neg_distrib]

theorem MultipletChart.opposite_motion {p q : Bool}
    (hs : SingleParity F p s) (ha : SingleParity F q a)
    {r : ℝ} (h : r • x ≠ r • (-x)) (c : ℝ) :
    HasDerivAt (fun t => C.linePair physicalUnit x (-x) s a t c)
      (C.pair physicalUnit h (F.speed physicalUnit x s) a c -
       C.pair physicalUnit h s (F.speed physicalUnit x a) c) r := by
  have m := C.line_motion physicalUnit hs ha h c
  rw [F.opposite,map_neg,Pi.neg_apply,← sub_eq_add_neg] at m
  exact m

theorem two_sites {r : ℝ} (hr : 0 < r) (hx : x ≠ 0) :
    r • x ≠ r • (-x) := by
  rw [smul_neg]
  intro h
  have ht : (2:ℝ) • (r • x) = 0 := by rw [two_smul,← eq_neg_iff_add_eq_zero]; exact h
  have k := (smul_eq_zero.mp ht).resolve_left two_ne_zero
  exact hx ((smul_eq_zero.mp k).resolve_left hr.ne')

#print axioms XuGap.PointMultiplet.opposite
#print axioms XuGap.MultipletChart.opposite_motion
#print axioms XuGap.two_sites

end XuGap
