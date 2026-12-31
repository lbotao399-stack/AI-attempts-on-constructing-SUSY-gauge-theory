import ChargeLimit.LowerKernel
import ChargeLimit.WordTests

/-! Exact invariance of all five construction checks under a
generating comparison. This includes positive-height Ward limits
and the countably sampled signed products. -/
noncomputable section
open Paper Filter MeasureTheory Set
open scoped Topology InnerProductSpace SchwartzMap
namespace ChargeLimit.Heat
variable {D E : Type} [AddCommGroup D] [Module ℂ D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {G : Entries D} {S : ℝ → Three → D → D} {s t : ℝ}
variable {D₀ : Type} [AddCommGroup D₀] [Module ℂ D₀]
    {G₀ : Entries D₀} {S₀ : ℝ → Three → D₀ → D₀} {j : D₀ → D}

open Ordered Physical Reconstruction Coordinates

structure WordMap (P : WordInput D₀) (Q : WordInput D) (j : D₀ → D) : Prop where
  dense : Generation P.G Q.G j
  shifts : Compatible Q.G P.S Q.S j
  empty : wordNorm Q.G (j P.empty - Q.empty) = 0
  entries : ∀ l, Generation.Agrees j (P.insertions l) (Q.insertions l)

namespace WordMap
variable {P : WordInput D₀} {Q : WordInput D} (h : WordMap P Q j)
include h

theorem kernel {n : ℕ} (l : Fin n → Paper.Field) :
    P.rows.kernel P.endpoint.ends l = Q.rows.kernel Q.endpoint.ends l :=
  funext fun z => h.dense.kernel h.shifts P.evolution Q.evolution h.entries
    P.vacuum Q.vacuum h.empty l z

theorem data : P.rows.data P.endpoint.ends = Q.rows.data Q.endpoint.ends := by
  unfold Rows.data
  simp_rw [h.kernel]

theorem products (L : Regulators) :
    ChosenProducts L P.rows P.endpoint.ends ↔ ChosenProducts L Q.rows Q.endpoint.ends := by
  rw [chosen_products_iff P.endpoint.strong,chosen_products_iff Q.endpoint.strong,
    all_products_iff,all_products_iff]
  refine and_congr_right fun hc => ?_
  rw [reads_iff P.endpoint.strong hc.localLinear,reads_iff Q.endpoint.strong hc.localLinear,h.data]

theorem charts : Charts P.rows P.endpoint ↔ Charts Q.rows Q.endpoint := by
  unfold Charts Rows.chart
  simp_rw [h.kernel]

theorem ward (B : TestFamily) (z y w : ℂ) :
    WardLimits P.rows P.endpoint B z y w ↔ WardLimits Q.rows Q.endpoint B z y w := by
  rw [P.reflected.ward_iff,Q.reflected.ward_iff,h.data]

theorem checks (L : Regulators) (B : TestFamily) (z y w : ℂ) :
    GramChecks L P B z y w ↔ GramChecks L Q B z y w :=
  ⟨fun b => ⟨b.canonical,(h.products _).mp b.products,h.charts.mp b.charts,
      (h.ward ..).mp b.ward,b.short⟩,
   fun b => ⟨b.canonical,(h.products _).mpr b.products,h.charts.mpr b.charts,
      (h.ward ..).mpr b.ward,b.short⟩⟩

end WordMap
end ChargeLimit.Heat
