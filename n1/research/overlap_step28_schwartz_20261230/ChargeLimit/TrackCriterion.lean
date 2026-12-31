import ChargeLimit.TrackThreshold
import ChargeLimit.TrackHeat

/-! The single threshold can be used with arbitrary larger
cutoffs. It can also be chosen simultaneously for a countable
family using the countable intersection lemma. -/
noncomputable section
open Paper Filter MeasureTheory Set
open scoped Topology SchwartzMap
namespace ChargeLimit.Heat.Mesh
open Ordered Coordinates Tubes
variable {k n : ℕ} {Z : Grid} {σ : ℕ → Stage}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {K : Flow E} {A : Rows K} {V : Ends K}

variable {D : Data}

theorem robust_iff (hs : Z.Scaling) (hd : LocalLinear D) :
    Compared Z D ↔ ∃ b : ℕ → ℕ, ∀ σ, Fine b σ → OrderedCurve Z D σ :=
  (compared_iff hs hd).trans Track.threshold_iff

theorem bound_iff :
    Tight Z ↔ ∃ b : ℕ → ℕ, ∀ σ, Fine b σ → (Z.curve σ).full.Bounded :=
  track_iff.symm.trans Track.threshold_iff

theorem ordered_of_products {m : ℕ} (h : AllProducts (Z.curve (tail σ m)).full A V)
    (hv : V.Fixed) : OrderedCurve Z (A.data V) σ := by
  obtain ⟨hc,hr⟩ := all_products_iff.mp h
  intro k j p hp
  apply tendsto_map'_iff.mpr
  rw [← tendsto_add_atTop_iff_nat m,← hr.agrees hv hc.localLinear k j p hp]
  exact hc.limit _ _ hp

theorem robust_heat_iff (hs : Z.Scaling) (hv : V.Fixed) :
    Compared Z (A.data V) ↔ ∃ b : ℕ → ℕ, ∀ σ, Fine b σ →
      ∃ m, AllProducts (Z.curve (tail σ m)).full A V := by
  rw [compared_iff hs (A.localLinear V),← Track.threshold_iff]
  constructor
  · intro h
    refine (h.both (valid hs)).mono ?_
    rintro σ ⟨hp,m,hm⟩
    exact ⟨m,hp.products hv hm⟩
  intro h
  exact h.mono fun _ ht => by obtain ⟨m,hm⟩ := ht; exact ordered_of_products hm hv

theorem Signed.threshold (h : Signed Z A V) (hv : V.Fixed) :
    ∃ b : ℕ → ℕ, ∀ σ, Fine b σ → ∃ m, Selected Z A V (tail σ m) :=
  (h.tracked hv).threshold

theorem Signed.each_period (h : Signed Z A V) (hv : V.Fixed) :
    ∃ u : ℕ → ℕ, StrictMono u ∧ ∃ m, Selected Z A V (fun n => (n+m,u (n+m))) :=
  (h.tracked hv).all_periods

end ChargeLimit.Heat.Mesh
