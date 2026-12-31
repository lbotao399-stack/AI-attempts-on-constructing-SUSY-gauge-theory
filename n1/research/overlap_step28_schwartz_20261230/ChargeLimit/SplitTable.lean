import ChargeLimit.SplitMeasure

/-! Exact rank and the ordered Euclidean law of the decomposition. -/
noncomputable section
open Paper MeasureTheory Filter
namespace ChargeLimit.GNS
open Physical Ordered
variable {m : Word → ℂ} {k j : ℕ}

namespace Split
variable (D : Split m k)

lemma injective : Function.Injective (fun i => (D.tables i).key) := by
  intro i j h
  apply D.distinct
  rw [← D.number,← D.number j]
  exact (agrees_iff (D.table i).regular (D.table j).regular).mp (key_eq.mp h)

lemma rank_iff : RankAtMost m j ↔ D.n ≤ j := by
  have ht : ∀ᵐ i ∂D.law, BasicData (D.tables i) :=
    Eventually.of_forall fun i => (D.table i).toBasicData
  rw [D.word_mean.compact.rank_iff ht]
  constructor
  · rintro ⟨U,hU,hj,ha⟩
    let f : Fin D.n → U := fun i => ⟨_,D.ae_iff.mp ha i⟩
    have hi : Function.Injective f := fun _ _ he => D.injective (congrArg Subtype.val he)
    haveI := hU.to_subtype
    simpa only [Nat.card_fin] using (Nat.card_le_card_of_injective f hi).trans hj
  intro h
  let f (i : Fin D.n) := (D.tables i).key
  refine ⟨Set.range f,Set.finite_range f,?_,Eventually.of_forall fun i => Set.mem_range_self i⟩
  exact (Nat.card_le_card_of_surjective (Set.rangeFactorization f) Set.rangeFactorization_surjective).trans
    (by simpa only [Nat.card_fin] using h)

def blend : Data where
  get l f := ∑ i, (D.p i:ℂ) * (D.tables i).get l f

lemma superposition : Superposition D.blend D.tables (fun i => (D.p i:ℂ)) :=
  ⟨fun i => (D.table i).regular,fun _ _ _ => rfl⟩

lemma blend_moment : D.blend.moment = m := by
  funext w
  rw [D.superposition.moment,D.mean w]
  simp only [D.number]

include D in
theorem aggregate : SpectralMoments m := by
  have hs : ∀ᵐ i ∂D.law, CoreNumbers (D.tables i).moment :=
    Eventually.of_forall fun i => (D.table i).numbers
  have h := D.word_mean
  have he := D.blend_moment
  have hf : FieldNumbers m := by
    have hh : WordMean D.law (fun i => (D.tables i).moment) D.blend.moment := by rw [he]; exact h
    rw [← he]
    exact hh.fields D.superposition.regular_sum hs
  exact ⟨hf,D.word_mean.invariant (hs.mono fun _ g => g.invariant),
    D.word_mean.energy (Eventually.of_forall fun i => (D.table i).energy)⟩

theorem tests {E : Data} (r : Ordered.Regular E) (he : E.moment = m) :
    Superposition E D.tables (fun i => (D.p i:ℂ)) := by
  have ha := (agrees_iff r D.superposition.regular_sum).mpr (he.trans D.blend_moment.symm)
  exact ⟨D.superposition.regular,fun {_} l f hf => ha _ l f hf⟩

end Split

theorem split_iff : Nonempty (Split m k) ↔ SpectralMoments m ∧ RankAtMost m k := by
  constructor
  · rintro ⟨D⟩
    exact ⟨D.aggregate,D.rank_iff.mpr D.bound⟩
  rintro ⟨h,hr⟩
  exact h.split hr

end ChargeLimit.GNS
