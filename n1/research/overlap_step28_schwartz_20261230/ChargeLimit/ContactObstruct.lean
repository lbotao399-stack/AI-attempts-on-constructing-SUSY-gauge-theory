import ChargeLimit.ContactClassification

/-! Existence of any convergent diagonal subtraction forces the
original amplitude itself to satisfy both polynomial restrictions. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Contact
variable {N : ℕ+}
open ChargeLimit.Finite

open Filter Ordered
open scoped SchwartzMap Topology
variable {n : ℕ → ℕ+} {u : ℕ → ℝ} {A B : ℕ → ℂ} {F : ℕ → Dual}

theorem Exact.original (h : Exact atTop n u F A) (hs : Cubes.Scaling atTop n u)
    (hc : ∀ f, CauchySeq fun r => subtract F B r f) : Moderate atTop n u A := by
  obtain ⟨w,hw⟩ := cauchySeq_tendsto_of_complete ((h.cauchy_iff hs B).mp hc).2
  refine h.necessary hs fun f => ?_
  obtain ⟨b,hb⟩ := cauchySeq_tendsto_of_complete (hc f)
  have he : Tendsto (fun r => subtract F A r f) atTop (𝓝 (b-w*delta f)) := by
    refine (hb.sub (hw.mul_const (delta f))).congr fun r => ?_
    change (F r f - B r * delta f) - (A r - B r) * delta f = F r f - A r * delta f
    ring
  exact he.cauchySeq.isBounded_range

theorem Exact.admits (h : Exact atTop n u F A) (hs : Cubes.Scaling atTop n u) :
    (∃ B, ∀ f, CauchySeq fun r => subtract F B r f) ↔ Moderate atTop n u A := by
  constructor
  · exact fun ⟨_,hc⟩ => h.original hs hc
  intro ha
  exact ⟨A,(h.cauchy_iff hs _).mpr ⟨ha,by simp [cauchySeq_const]⟩⟩

theorem Exact.unbounded (h : Exact atTop n u F A) (hs : Cubes.Scaling atTop n u)
    (ha : ¬ Moderate atTop n u A) :
    ∃ f, ¬ Bornology.IsBounded (Set.range fun r => subtract F A r f) :=
  not_forall.mp (fun hb => ha (h.necessary hs hb))

end ChargeLimit.Contact
