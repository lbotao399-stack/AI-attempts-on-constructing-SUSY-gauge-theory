import XuGap.WeightedRay

/-!
# Recovering a Wilson word without assuming norm measurability

The finite sum uses the original scalar functions at the larger
weight. At short distances only a contraction of the given remainder
is lost.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : JointSpectrum H) {b c : ℝ} {m n : ℕ}
variable {S} {M : ℝ → ℝ → H →L[ℂ] H} {T : ℝ}
variable {A : ShortExpansion S M} (w : WeightedRay A)

theorem WeightedRay.residue :
    ∀ᶠ t in atTop, w.D t - A.sumAt w.k t = S.lower (w.k-A.order) (A.R t) := by
  filter_upwards [A.near,eventually_ge_atTop (0:ℝ)] with t he ht
  have eq : w.D t = S.lower (w.k-A.order) (A.raw t) := by
    apply S.restore_ext w.k
    intro c hc
    rw [w.reads t ht c hc,S.raise_to _ w.le hc]
    exact (he c hc).symm
  rw [eq,A.lower_raw,add_sub_cancel_left]

def WeightedRay.word : WilsonWord (H →L[ℂ] H) where
  n := A.n
  c := A.c
  O i := S.lower (w.k-A.order) (A.O i)
  R t := w.D t - A.sumAt w.k t
  local_c := A.local_c
  local_R t ht := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr
    ((w.local_D t ht).sub (A.sum_int w.k ht))
  measurable := w.meas.sub (A.sum_meas w.k)
  decay := by
    obtain ⟨C,δ,hd,h⟩ := A.decay
    refine ⟨C,δ,hd,?_⟩
    filter_upwards [h,w.residue] with t ht he
    rw [he]
    exact (S.lower_cost _ _).trans ht

theorem WeightedRay.field (t : ℝ) : w.word.field t = w.D t := by
  change A.sumAt w.k t + (w.D t - A.sumAt w.k t) = w.D t
  abel

theorem WeightedRay.along : WilsonAlong S w.k w.word M := by
  intro c hc t ht
  rw [w.field,w.reads t ht c hc]

theorem ShortExpansion.along [CompleteSpace H] (A : ShortExpansion S M) (h : AnnularCuts S M) :
    ∃ k U, WilsonAlong S k U M := by
  obtain ⟨w⟩ := A.weighted h
  exact ⟨w.k,w.word,w.along⟩

#print axioms XuGap.WeightedRay.residue
#print axioms XuGap.WeightedRay.field
#print axioms XuGap.WeightedRay.along
#print axioms XuGap.ShortExpansion.along

end XuGap
