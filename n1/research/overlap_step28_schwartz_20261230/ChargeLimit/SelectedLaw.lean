import ChargeLimit.FixedPeriod
import ChargeLimit.LawLimit

/-! One regular aggregate suffices at the outer limit. The bounded
vacuum test gives the underlying law and absolute sample bounds.
The diagonal itself is selected solely from the measured data. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped Topology SchwartzMap
namespace ChargeLimit.Coordinates.Grid
open Physical Ordered GNS
variable {G : Grid} {σ : ℕ → Stage} {D E : Data} {m : Word → ℂ}

lemma Selected.congr (h : G.Selected σ D) (he : ∀ k, Agrees D E k) : G.Selected σ E := by
  refine ⟨h.outer,h.inner,h.scaling,h.bounds,fun p i => ?_⟩
  have ha : target D p i = target E p i := he _ _ _ (local_order _)
  rw [← ha]
  exact h.limits p i

theorem Selected.reproduce (h : G.Selected σ (Tubes.euclidean m)) (hm : LawTests m) :
    (G.curve σ).full.Converges ∧ ∀ k, Agrees (G.curve σ).full.table (Tubes.euclidean m) k := by
  obtain ⟨S,ms,P,M,hp,_,ha,hs⟩ := bounded_law_iff.mpr hm
  haveI := hp
  let A := fun s => Tubes.euclidean (M s)
  have hv : ∀ᵐ s ∂P, WightmanData (A s) := hs.mono fun _ g => g.reconstruct.1
  have hu : ∀ᵐ s ∂P, LocalLinear (A s) := hv.mono fun _ g => g.regular.localLinear
  have hl (k : ℕ) (l : Fin k → Paper.Field) (f : 𝓢(Points k,ℂ)) (hf : TimeOrdered f) :
      MeanValue P (fun s => (A s).get l f) ((Tubes.euclidean m).get l f) :=
    ha.euclidean l (hs.mono fun _ g => g.toSpectralMoments) hf
  have he : ∀ k, Agrees (Tubes.euclidean m) (averageData P A) k :=
    fun k l f hf => (hl k l f hf).mean.symm
  have hc : Absolute P A := fun p => (local_family hu _ _).samples_iff.mpr
    fun f => (hl _ _ _ (local_order f)).integrable
  have ht := (h.congr he).signed hp hc hv
  exact ⟨ht.converges,fun k l f hf =>
    (ht.limits _ _ hf).2.limUnder_eq.trans (hl k l f hf).mean⟩

theorem Selected.aggregate (h : G.Selected σ D) (hr : Ordered.Regular D)
    (hm : LawTests D.moment) :
    BoundedLimit (G.curve σ).full ∧ ∀ k, Agrees (G.curve σ).full.table D k := by
  have he := (agrees_iff hr hm.1.table.1).mpr hm.1.table.2.symm
  obtain ⟨hc,ha⟩ := (h.congr he).reproduce hm
  exact ⟨bounded_reproduction.mpr ⟨hc,_,hm,ha⟩,fun k l f hf =>
    (ha k l f hf).trans (he k l f hf).symm⟩

end ChargeLimit.Coordinates.Grid
