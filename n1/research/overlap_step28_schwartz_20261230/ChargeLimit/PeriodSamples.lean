import ChargeLimit.PeriodBands
import ChargeLimit.PeriodCut

/-! A fixed countable set of equal-time configurations for each
arity. Sample the real and imaginary parts before the first turn. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace ChargeLimit.Heat.Period
open VacuumSign
open scoped InnerProductSpace
variable {D : Type} [AddCommGroup D] [Module ℂ D]
variable {G : Entries D} {M : ℕ → Entries D} {r : ℕ → D} {i : ℕ → ℕ}
variable {S : ℝ → Three → D → D} {q : Flux.Action D} {χ : Fin 3}
open Gaps
variable {α : ℕ → Type} {n : ℕ} {F : ℕ → Table α} {f : Table α} {W : Legs D}
variable {N : ℕ} {g₄ : Current} {P : ℝ → ℝ} {C L : ℝ}
variable {Y : ℕ → Measurements} {E : ℕ → ℝ} {J : Clock D}

def simultaneous (n : ℕ) := {X : Tuple4 n | Function.Injective X ∧ ∃ t, ∀ j, X j 3 = t}

theorem sample_exists (n : ℕ) :
    ∃ s ⊆ simultaneous n, s.Countable ∧ simultaneous n ⊆ closure s := by
  obtain ⟨t,ht,hd⟩ := TopologicalSpace.exists_countable_dense (simultaneous n)
  refine ⟨Subtype.val '' t,Subtype.coe_image_subset _ _,ht.image Subtype.val,?_⟩
  intro x hx
  exact image_closure_subset_closure_image continuous_subtype_val ⟨⟨x,hx⟩,hd _,rfl⟩

def sample (n : ℕ) := (sample_exists n).choose

lemma sample_inside (n : ℕ) : sample n ⊆ simultaneous n := (sample_exists n).choose_spec.1

instance sample_countable (n : ℕ) : Countable (sample n) :=
  (sample_exists n).choose_spec.2.1.to_subtype

abbrev Ports (α : ℕ → Type) := ∀ n, α n → ↥(sample n) → Bool → Bands
variable {U : ℕ → Ports α}

def SampleTest (M : ℕ → Entries D) (J : Clock D) (N : ℕ)
    (F : ℕ → Table α) (U : ℕ → Ports α) :=
  ∀ n (l : α n) (X : ↥(sample n)),
    BandTest M J N (fun k => (F k n l X).re) (fun k => U k n l X true) ∧
    BandTest M J N (fun k => (F k n l X).im) (fun k => U k n l X false)

lemma flat_extend (h : Separate (collected f))
    (hz : ∀ n (l : α n) (X : ↥(sample n)), f n l X = 0) : SliceZero (collected f) := by
  rintro n _ ⟨l,rfl⟩ X hx t ht
  have hs : sample n ⊆ off n := fun _ hy => (sample_inside n hy).1
  haveI : (𝓝[sample n] X).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
    ((sample_exists n).choose_spec.2.2 (show X ∈ simultaneous n from ⟨hx,t,ht⟩))
  have ha := (h n (f n l) (mem_range_self _) X hx).mono hs
  exact tendsto_nhds_unique ha.tendsto (tendsto_const_nhds.congr'
    (eventually_mem_nhdsWithin.mono fun y hy => (hz n l ⟨y,hy⟩).symm))

theorem ReadsGram.flat (a : ReadsGram M G) (b : ReadsTable F f) (hg : Gram G)
    (h : Measured Y E g₄ P N C L) (hc : Calibration M Y J) (hs : SampleTest M J N F U)
    (hz : flux g₄ P = 0) (hv : Flat.CurrentSides N P) :
    SliceZero (collected f) := by
  apply flat_extend b.regular
  intro n l X
  have ht := b.point l (sample_inside n X.property).1
  refine Flat.Components.vanish ?_ h hz hv
  exact ⟨a.thin hg h hc (hs n l X).1 (Complex.continuous_re.continuousAt.tendsto.comp ht),
    a.thin hg h hc (hs n l X).2 (Complex.continuous_im.continuousAt.tendsto.comp ht)⟩

end ChargeLimit.Heat.Period
