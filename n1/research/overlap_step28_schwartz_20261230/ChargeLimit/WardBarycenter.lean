import ChargeLimit.WardCauchy
import ChargeLimit.MeanRead

/-! All the averaging is done on actual, strictly ordered
two-point readings. No assumptions on averaging analytic
continuations, Wightman moments, or operator-valued maps. -/
noncomputable section
open Paper Filter Set MeasureTheory Complex
open scoped SchwartzMap Topology ContDiff InnerProductSpace
namespace ChargeLimit.LatticeWard
open Ordered
open Physical (partialTest)
variable {T : QuantumTheory} {L : Regulators} {k : ℕ}
open Physical (kin vacuum divCurrent partial_eq partial_compact TestFamily conserved)
open Tubes
variable {D : Data} {a b : Paper.Field} {f g : Test} {z y : ℂ} {α : Fin 4} {t : ℝ}
variable {S : Type} [MeasurableSpace S] {P : Measure S} {R : S → QuantumTheory}

structure Mean (P : Measure S) (c : ℂ) (f : S → ℂ) : Prop where
  integrable : Integrable f P
  eq : c = ∫ s, f s ∂P

lemma Mean.times {u : S → ℂ} {c : ℂ} (h : Mean P c u) (a : ℂ) :
    Mean P (a * c) (fun s => a * u s) :=
  ⟨h.integrable.const_mul _,by rw [integral_const_mul,h.eq]⟩

lemma means {ι : Type} [Fintype ι] {u : ι → S → ℂ} {c : ι → ℂ}
    (h : ∀ i, Mean P (c i) (u i)) :
    Mean P (∑ i, c i) (fun s => ∑ i, u i s) := by
  refine ⟨integrable_finsetSum _ (fun i _ => (h i).integrable),?_⟩
  rw [integral_finsetSum _ (fun i _ => (h i).integrable)]
  exact Finset.sum_congr rfl fun i _ => (h i).eq

lemma pair_mean (ha : Averages P R D 2) (a b : Paper.Field) (ho : PairOrder f g) :
    Mean P (pairAt D a b f g) (fun s => pairAt (sector (R s)) a b f g) := by
  obtain ⟨hi,he⟩ := ha (append (first a) b) _ ho.ordered2
  refine ⟨hi.div_const _,?_⟩
  unfold pairAt
  rw [he,integral_div]
  rfl

lemma mixed_mean (ha : Averages P R D 2) (z y : ℂ) (α : Fin 4)
    (a : Paper.Field) (hf : Late t f) (hg : Early t g) :
    Mean P (mixed D z y α a f g) (fun s => mixed (sector (R s)) z y α a f g) :=
  means fun μ => means fun b =>
    (pair_mean ha a b (before hf (hg.diff μ))).times (mark z y μ α b)

theorem score_mean (ha : Averages P R D 2) (z y : ℂ) (α : Fin 4) (hg : Early t g) :
    Mean P (score D z y α t g) (fun s => score (sector (R s)) z y α t g) :=
  means fun ν => means fun d =>
    (means fun a => (mixed_mean ha z y α a (hg.diff ν).across hg).times
      (conjugation d a)).times (star (mark z y ν α d))

end ChargeLimit.LatticeWard
