import ChargeLimit.OneFieldPrior
import ChargeLimit.OneFieldOrder
import ChargeLimit.ScreenClip

/-! The entire replacement for the Ward tests depends only on words of lengths two, three, four and six. The local moment assumptions remain at all orders. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.OneField
open Physical GNS Spectrum Ordered
variable {T : QuantumTheory} {W : SectorBase T} {m : Word → ℂ}
variable {B : TestFamily} {z y w : ℂ}

variable {m' : Word → ℂ}

theorem Prior.congr (he : Screen.Coincide m m') (h : Prior B m z y w) :
    Prior B m' z y w := by
  have hm : Match m m' := fun b hb => he b (.inl hb)
  refine ⟨(hm.samples B).mp h.single,h.nonzero,
    (Screen.same_clock he z y).symm.trans h.clock,fun i => ?_⟩
  exact (Screen.same_error he z y w i.1 i.2.1 i.2.2).symm.trans (h.vacuum i)

theorem transfer (hl : LocalMoments m) (hr : LocalMoments m')
    (he : Screen.Coincide m m') (B : TestFamily) (h : Ward.Tests m z y w) :
    Ward.Tests m' z y w :=
  (prior_iff hr B).mp (((prior_iff hl B).mpr h).congr he)

theorem rigid (hl : LocalMoments m) (hr : LocalMoments m')
    (he : Screen.Coincide m m') :
    Ward.Tests m z y w ↔ Ward.Tests m' z y w := by
  obtain ⟨B⟩ := test_family_exists
  exact ⟨transfer hl hr he B,transfer hr hl (fun b hb => (he b hb).symm) B⟩

theorem clipped (hl : LocalMoments m) (B : TestFamily) :
    Prior B (Screen.clip m) z y w ↔ Ward.Tests m z y w := by
  rw [← prior_iff hl B]
  exact ⟨fun h => h.congr (Screen.clip_eq m),
    fun h => h.congr (fun b hb => (Screen.clip_eq m b hb).symm)⟩

end ChargeLimit.OneField
