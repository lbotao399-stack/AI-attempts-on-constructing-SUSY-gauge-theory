import XuGap.WardClassRead
import XuGap.WardMixed
import XuGap.WardAxes

/-!
# One actual link and colour, every signed-index class

The unnormalized sector contributions vanish separately. This includes
the deleted-position terms and the follower of the odd equation.
-/

noncomputable section
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
namespace XuGap.Measured

variable (r : XuGap.ActualU1FiniteRegulator) {I : Type}
    (e : Link r.geometry.n) (a : Fin 3)
    (s : External r.geometry.n I) (h : s.Smooth (colorRotation e a))
    {p : List (SourceRow r)} {x : Word r} {g : SourceRow r} {c : r.gaugeConfig → ℂ}
    (l : List I)

theorem one_link_mixed (hp : ∀ f ∈ p, TestPath (colorRotation e a) f)
    (hx : Travels (colorRotation e a) x) (hg : TestPath (colorRotation e a) g)
    (hc : ∀ U, WilsonOpen U → Along (colorRotation e a).flow c U) (j : ℤ) :
    let R := colorRotation e a
    let S := linkSources r s h
    R.generator e ≠ 0 ∧ XuGap.actualU1VacuumDenominator r ≠ 0 ∧
    S.mixed R p x g c l ∧
    (∫ U in liveClass r j, S.rate R (literal p x g) c l U ∂linkMeasure r.geometry.n) = 0 ∧
    (∀ i : Fin l.length, (∫ U in liveClass r j,
      S.rate R (withPrefix p x) (fun V => c V * S.phase g l i V) (l.eraseIdx i.val) U
        ∂linkMeasure r.geometry.n) = 0) ∧
    (∫ U in liveClass r j, S.rate R (follower p x g) c l U ∂linkMeasure r.geometry.n) = 0 :=
  ⟨color_nontrivial e a,actual_partition_ne_zero r,mixed_ward r s h l hp hx hg hc,
    indexed_link_ward r s h l (hx.literal_word hp hg) hc j,
    fun i => indexed_link_ward r s h _ (hx.prefix hp) (scalar_hit r s h l hg hc i) j,
    indexed_link_ward r s h l (hx.follower_word hp hg) hc j⟩

#print axioms XuGap.Measured.one_link_mixed

end XuGap.Measured
