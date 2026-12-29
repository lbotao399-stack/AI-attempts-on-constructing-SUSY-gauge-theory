import XuGap.WardMultiplier

/-! # The literal gluino Ward rule at a fixed link and on arbitrary cuts -/

noncomputable section
open scoped Matrix BigOperators
open MeasureTheory Finset XuGap.ActualFiniteSU2OverlapU01
open XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
namespace XuGap.Measured.Sources

variable {r : XuGap.ActualU1FiniteRegulator} {I : Type} (s : Sources r I)
    {x : Word r} {g : SourceRow r} {p : List (SourceRow r)}
    {c : r.gaugeConfig → ℂ}

theorem literal_domain (hp : ∀ f ∈ p, Covered r f)
    (hx : Span (actualDomain r) x) (hg : Covered r g) :
    Span (actualDomain r) (literal p x g) := by
  have t := Span.prefix hp (Span.unit (D := actualDomain r))
  change Span (actualDomain r) (fun U => letters (atLinks p U) * 1) at t
  simp only [mul_one] at t
  exact (Span.dirac hg t).mul_word hx

theorem read_split (p : List (SourceRow r)) (x : Word r) (g : SourceRow r)
    (c : r.gaugeConfig → ℂ) (l : List I) (U : r.gaugeConfig) :
    s.reading (literal p x g) c l U =
      s.reading (fun V => dirac V (g V) (withPrefix p x V)) c l U +
        (-1:ℂ)^p.length * s.reading (follower p x g) c l U := by
  simp only [reading,action,literal_split,Frame.observe_measured,map_add,map_smul,
    smul_eq_mul,mul_add]
  rw [mul_left_comm ((-1:ℂ)^p.length) (c U)]

theorem fixed_literal (p : List (SourceRow r)) (x : Word r) (g : SourceRow r)
    (c : r.gaugeConfig → ℂ) (l : List I) (U : r.gaugeConfig) :
    s.reading (literal p x g) c l U =
      (∑ i : Fin l.length,
        s.reading (withPrefix p x) (fun V => c V * s.phase g l i V) (l.eraseIdx i.val) U) +
      (-1:ℂ)^p.length * s.reading (follower p x g) c l U := by
  rw [read_split,reading_ward]

theorem literal_integrable (hp : ∀ f ∈ p, Covered r f)
    (hx : Span (actualDomain r) x) (hg : Covered r g) (hc : Covered r c)
    (l : List I) (S : Set r.gaugeConfig) :
    IntegrableOn (s.reading (literal p x g) c l) S (linkMeasure r.geometry.n) :=
  s.integrable (literal_domain hp hx hg) hc l S

/-- There is one measured term for each surviving external position.
The sign of the internal deletion is determined by the whole prefix. -/
theorem integrated_literal (hp : ∀ f ∈ p, Covered r f)
    (hx : Span (actualDomain r) x) (hg : Covered r g) (hc : Covered r c)
    (l : List I) (S : Set r.gaugeConfig) :
    s.integral (literal p x g) c l S =
      (∑ i : Fin l.length,
        s.integral (withPrefix p x) (fun V => c V * s.phase g l i V) (l.eraseIdx i.val) S) +
      (-1:ℂ)^p.length * s.integral (follower p x g) c l S := by
  have hpq : Span (actualDomain r) (withPrefix p x) := Span.prefix hp hx
  have hd : Span (actualDomain r) (follower p x g) :=
    Span.prefix hp (Span.delete_dx hg hx)
  have hi : Integrable (s.reading (fun V => dirac V (g V) (withPrefix p x V)) c l)
      ((linkMeasure r.geometry.n).restrict S) :=
    s.integrable (Span.dirac hg hpq) hc l S
  have hj : Integrable (s.reading (follower p x g) c l)
      ((linkMeasure r.geometry.n).restrict S) := s.integrable hd hc l S
  rw [← s.integral_ward hpq hg hc l S]
  unfold integral
  simp only [read_split]
  rw [integral_add hi (hj.const_mul _),integral_const_mul]

#print axioms XuGap.Measured.Sources.literal_domain
#print axioms XuGap.Measured.Sources.read_split
#print axioms XuGap.Measured.Sources.fixed_literal
#print axioms XuGap.Measured.Sources.literal_integrable
#print axioms XuGap.Measured.Sources.integrated_literal

end XuGap.Measured.Sources
