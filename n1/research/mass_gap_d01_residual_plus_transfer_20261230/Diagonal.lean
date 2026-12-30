import MassLift.Pointwise

/-! Choose the two subsequences for an arbitrary countable family of compact products. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function XuGap.CommonOS

/-- The constant and the order are independent of the large period.
The cutoff threshold may depend on the period and on all the tests. -/
def TestBounds {k : ℕ} (K : Region k) (F : ℕ → ℕ → Tests k → ℂ) : Prop :=
  ∃ (C : ℝ) (s : Orders), ∀ᶠ i in atTop, ∀ f, Fits K f → ∀ᶠ N in atTop,
    ‖F i N f‖ ≤ C * ∏ j, size s (f j)

theorem TestBounds.along {k : ℕ} {K : Region k} {F : ℕ → ℕ → Tests k → ℂ}
    (hb : TestBounds K F) {p c : ℕ → ℕ} (hp : StrictMono p) (hc : StrictMono c) :
    TestBounds K (fun i N => F (p i) (c N)) := by
  obtain ⟨C,s,h⟩ := hb
  exact ⟨C,s,(hp.tendsto_atTop.eventually h).mono fun _ hi f hf =>
    hc.tendsto_atTop.eventually (hi f hf)⟩

variable {J : Type} [Countable J]

/-- No common order for distinct label tuples or distinct compact products. -/
theorem choose_once (k : J → ℕ) (K : ∀ j, Region (k j)) (hk : ∀ j a, IsCompact (K j a))
    (F : ∀ j, ℕ → Tests (k j) → ℂ) :
    ∃ c : ℕ → ℕ, StrictMono c ∧ ∀ j, TestBound (K j) (F j) →
      (∀ᶠ n in atTop, SubSlot (K j) (F j n)) →
      ∀ f, Fits (K j) f → Settles (fun n => F j (c n) f) := by
  classical
  choose u hu using fun j a => sample (K j a) (hk j a)
  let Y := fun n (t : Σ j, Fin (k j) → ℕ) => F t.1 n fun a => u t.1 a (t.2 a)
  obtain ⟨c,hc,h⟩ := diagonal Y
  refine ⟨c,hc,fun j hb hs =>
    all_arguments (hb.along hc) (hc.tendsto_atTop.eventually hs) (hu j) ?_⟩
  intro t
  apply h ⟨j,t⟩
  obtain ⟨C,s,hb⟩ := hb
  exact ⟨_,hb (fun a => u j a (t a)) (fun a => (hu j a).1 (t a))⟩

theorem choose_twice (k : J → ℕ) (K : ∀ j, Region (k j)) (hk : ∀ j a, IsCompact (K j a))
    (F : ∀ j, ℕ → ℕ → Tests (k j) → ℂ) :
    ∃ q c : ℕ → ℕ, StrictMono q ∧ StrictMono c ∧ ∀ j, TestBounds (K j) (F j) →
      (∀ i N, SubSlot (K j) (F j i N)) →
      ∀ f, Fits (K j) f → Iterates (fun i N => F j (q i) (c N) f) := by
  classical
  obtain ⟨c,hc,cut⟩ := choose_once (fun t : J × ℕ => k t.1) (fun t => K t.1)
    (fun t => hk t.1) (fun t => F t.1 t.2)
  let Y := fun j i (f : Tests (k j)) => limUnder atTop (fun N => F j i (c N) f)
  obtain ⟨q,hq,period⟩ := choose_once k K hk Y
  refine ⟨q,c,hq,hc,?_⟩
  intro j hb hs f hf
  obtain ⟨C,s,b⟩ := hb
  have key : ∀ᶠ i in atTop, ∀ g, Fits (K j) g →
      Tendsto (fun N => F j i (c N) g) atTop (𝓝 (Y j i g)) := by
    filter_upwards [b] with i hi g hg
    exact (cut (j,i) ⟨C,s,hi⟩ (Eventually.of_forall (hs i)) g hg).limit
  refine ⟨fun i => Y j (q i) f,
    (hq.tendsto_atTop.eventually key).mono fun _ hi => hi f hf, period j ?_ ?_ f hf⟩
  · refine ⟨C,s,fun g hg => ?_⟩
    filter_upwards [key,b] with i hi bi
    exact le_of_tendsto (hi g hg).norm (hc.tendsto_atTop.eventually (bi g hg))
  · filter_upwards [key] with i hi
    exact subslot_limit hi (Eventually.of_forall fun N => hs i (c N))

#print axioms MassLift.TestBounds
#print axioms MassLift.TestBounds.along
#print axioms MassLift.choose_once
#print axioms MassLift.choose_twice

end MassLift
end
