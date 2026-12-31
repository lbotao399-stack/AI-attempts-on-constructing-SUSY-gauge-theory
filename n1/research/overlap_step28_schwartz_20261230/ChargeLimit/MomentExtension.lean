import ChargeLimit.SpectralContinuation
import ChargeLimit.BoundaryUnique
import ChargeLimit.NumericModel

/-! From the scalar Minkowski moments to the ordered Euclidean table.
The equivalence class of the table is uniquely determined. There is no
analyticity or boundary limit premise in this direction. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped Topology SchwartzMap
namespace ChargeLimit.Tubes
open Physical Ordered

variable {m : Word → ℂ}
    (A : ∀ k : ℕ, (Fin k → Paper.Field) → ComplexPoints k → ℂ)

def projected : Data where
  get {k} l f := project l (A k l) f

lemma projection_regular
    (ha : ∀ k l, DifferentiableOn ℂ (A k l) (tube k))
    (hb : ∀ k l, Boundary l m (A k l)) : Ordered.Regular (projected A) ∧
    (projected A).moment = m := by
  have h (k l) : Provides (projected A) l (A k l) := ⟨ha k l,fun _ _ => rfl⟩
  have he (k l) {t : ℝ} (ht : 0 < t) (x : Points k) :
      (projected A).extension l (shifted t x) = A k l (shifted t x) :=
    (h k l).eq (shifted_inside ht x)
  have hl (k l) (f : Fin k → Test) :
      Tendsto ((projected A).smeared l f) (𝓝[>] 0) (𝓝 (m (tuple l f))) := by
    refine ((hb k l).2 f).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [Data.smeared,he k l ht,packet]
  have hm : (projected A).moment = m := by
    funext w
    have := (hl w.length (fun i => (w.get i).1) (fun i => (w.get i).2)).limUnder_eq
    simpa only [Data.moment,tuple,Prod.mk.eta,List.ofFn_get] using this
  refine ⟨⟨fun {k} l => provides_congr _ (h k l) (h k l).eq,?_⟩,hm⟩
  intro k l f
  rw [hm]
  refine ⟨fun t ht => ?_,hl k l f⟩
  simp_rw [he k l ht]
  exact (hb k l).1 f t ht

theorem sector_extension {T : QuantumTheory} (W : SectorBase T) (hs : SpectrumCondition T) :
    ∃ D : Data, Ordered.Regular D ∧ D.moment = vacuumNumber (kinBase W) := by
  choose F ha hb using fun k (l : Fin k → Paper.Field) => spectral_continuation W hs l
  exact ⟨_,projection_regular F ha hb⟩

end ChargeLimit.Tubes

namespace ChargeLimit.GNS
open Physical Ordered

variable {m : Word → ℂ}

theorem FieldNumbers.extension (p : FieldNumbers m)
    (h : Invariant (entry m)) (he : EnergyNumbers (entry m)) :
    ∃ D : Data, Ordered.Regular D ∧ D.moment = m := by
  let Z : Data := ⟨fun _ _ => 0⟩
  let R := hilbert p.positive
  let W := R.prior h Z p
  have hn : vacuumNumber (kinBase W) = m := funext fun w => R.moment h Z _ w
  have hs := Realization.spectrum W (R.canonical h Z p) (hn.symm ▸ he)
  obtain ⟨D,hr,hm⟩ := Tubes.sector_extension W hs
  exact ⟨D,hr,hm.trans hn⟩

theorem FieldNumbers.ordered (p : FieldNumbers m)
    (h : Invariant (entry m)) (he : EnergyNumbers (entry m)) :
    ∃ D : Data, Ordered.Regular D ∧ D.moment = m ∧
      ∀ E : Data, Ordered.Regular E → ((∀ k, Agrees E D k) ↔ E.moment = m) := by
  obtain ⟨D,hr,hm⟩ := p.extension h he
  exact ⟨D,hr,hm,fun E ht => by rw [agrees_iff ht hr,hm]⟩

end ChargeLimit.GNS
