import XuGap.WardMeasuredPath

/-!
# The mixed link and gluino identity with a full exterior prefix

One link derivative acts on the entire weighted read in each term.
The indexed sum deletes positions, even when labels coincide.
-/

noncomputable section
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.OriginalMeasure.Occupied
namespace XuGap.Measured.Sources

variable {r : XuGap.ActualU1FiniteRegulator} {I : Type}
    (s : Sources r I) (R : LinkRotation r.geometry.n)
    (p : List (SourceRow r)) (x : Word r) (g : SourceRow r) (c : r.gaugeConfig → ℂ) (l : List I)

def mixed : Prop :=
  s.balanced R (literal p x g) c l ∧
  (∀ i : Fin l.length, s.balanced R (withPrefix p x)
    (fun V => c V * s.phase g l i V) (l.eraseIdx i.val)) ∧
  s.balanced R (follower p x g) c l

variable {s R p x g c l}

theorem mixed.pointwise (h : s.mixed R p x g c l) (U : r.gaugeConfig) :
    s.rate R (literal p x g) c l U =
      (∑ i : Fin l.length,
        s.rate R (withPrefix p x) (fun V => c V * s.phase g l i V) (l.eraseIdx i.val) U) +
      (-1:ℂ)^p.length * s.rate R (follower p x g) c l U := by
  have hd := h.1.1 U
  simp only [fixed_literal] at hd
  apply hd.unique
  apply HasDerivAt.add
  · apply HasDerivAt.sum
    exact fun i _ => (h.2.1 i).1 U
  · exact (h.2.2.1 U).const_mul _

theorem mixed.on_cut (h : s.mixed R p x g c l) (E : Set r.gaugeConfig) :
    (∫ U in E, s.rate R (literal p x g) c l U ∂linkMeasure r.geometry.n) =
      (∑ i : Fin l.length,
        ∫ U in E, s.rate R (withPrefix p x) (fun V => c V * s.phase g l i V)
          (l.eraseIdx i.val) U ∂linkMeasure r.geometry.n) +
      (-1:ℂ)^p.length *
        (∫ U in E, s.rate R (follower p x g) c l U ∂linkMeasure r.geometry.n) := by
  have hi : ∀ i : Fin l.length, IntegrableOn (s.rate R (withPrefix p x)
      (fun V => c V * s.phase g l i V) (l.eraseIdx i.val)) E (linkMeasure r.geometry.n) :=
    fun i => (h.2.1 i).2.1.integrableOn
  have hj := h.2.2.2.1.integrableOn (s := E)
  simp only [h.pointwise]
  rw [integral_add (integrable_finset_sum _ (fun i _ => hi i)) (hj.const_mul _),
    integral_finset_sum _ (fun i _ => hi i),integral_const_mul]

end XuGap.Measured.Sources
namespace XuGap.Measured

variable (r : XuGap.ActualU1FiniteRegulator) {I : Type} {R : LinkRotation r.geometry.n}
    (s : External r.geometry.n I) (h : s.Smooth R)
    {p : List (SourceRow r)} {x : Word r} {g : SourceRow r} {c : r.gaugeConfig → ℂ} (l : List I)

/-- The three families each have a derivative on every link configuration,
an absolutely integrable rate, and whole-space integral zero. -/
theorem mixed_ward (hp : ∀ f ∈ p, TestPath R f) (hx : Travels R x) (hg : TestPath R g)
    (hc : ∀ U, WilsonOpen U → Along R.flow c U) :
    (linkSources r s h).mixed R p x g c l :=
  ⟨balanced_reading r s h l (hx.literal_word hp hg) hc,
    fun i => balanced_reading r s h _ (hx.prefix hp) (scalar_hit r s h l hg hc i),
    balanced_reading r s h l (hx.follower_word hp hg) hc⟩

#print axioms XuGap.Measured.Sources.mixed
#print axioms XuGap.Measured.Sources.mixed.pointwise
#print axioms XuGap.Measured.Sources.mixed.on_cut
#print axioms XuGap.Measured.mixed_ward

end XuGap.Measured
