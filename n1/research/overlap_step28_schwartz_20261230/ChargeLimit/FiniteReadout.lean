import ChargeLimit.SmallConstruction

/-! Read a finite combination on one regulator with fixed reconstruction
resolution. The order of quantifiers makes upper bounds hereditary on
all cofinal subsequences. No estimate uniform in the resolution is used. -/
noncomputable section
open Paper Filter
open scoped Topology
namespace ChargeLimit.Reconstruction
open Physical Ordered GNS Reflection Rotation
variable {L : Regulators} {σ : ℕ → ℕ} {P : ∀ k, Patch k}

def approximate (P : ∀ k, Patch k) (D : Data) (t : ℕ) (w : Word) : ℂ :=
  let l := fun i => (w.get i).1
  let f := fun i => (w.get i).2
  Finsupp.linearCombination ℂ ((P w.length).values l D) ((P w.length).weights l f t)

lemma approx_inner (hc : L.Converges) (P : ∀ k, Patch k) (t : ℕ) :
    Tendsto (fun n => approximate P (raw L n) t) atTop (𝓝 (approximate P L.table t)) :=
  tendsto_pi_nhds.mpr fun w => (P w.length).inner_limit _ hc _ t

lemma approx_outer (h : Sampled P L) :
    Tendsto (approximate P L.table) atTop (𝓝 (decoded P L)) := by
  obtain ⟨hc,he⟩ := (sampled_iff P).mp h
  rw [h.decoded_eq]
  refine tendsto_pi_nhds.mpr fun w => ?_
  let l := fun i => (w.get i).1
  let f := fun i => (w.get i).2
  have ht := (P w.length).outer_limit l hc he f
  have hw : Tubes.tuple l f = w := by simp only [l,f,Tubes.tuple,Prod.mk.eta,List.ofFn_get]
  rw [hw] at ht
  exact ht.congr' (Eventually.of_forall fun t => ((P w.length).inner_limit l hc f t).limUnder_eq)

def Ceiling (L : Regulators) (F : Data → ℕ → ℝ) (c : ℝ) : Prop :=
  ∃ᶠ t in atTop, ∀ᶠ n in atTop, F (raw L n) t ≤ c

structure Readout (L : Regulators) (F : Data → ℕ → ℝ) (x : ℝ) : Prop where
  inner : ∀ᶠ t in atTop, Tendsto (fun n => F (raw L n) t) atTop (𝓝 (F L.table t))
  outer : Tendsto (F L.table) atTop (𝓝 x)

variable {F : Data → ℕ → ℝ} {x c : ℝ}

lemma Ceiling.along (h : Ceiling L F c) (hσ : Tendsto σ atTop atTop) :
    Ceiling (L.along σ) F c :=
  h.mono fun _ ht => hσ.eventually ht

lemma Readout.upper (h : Readout L F x) (hu : Ceiling L F c) : x ≤ c :=
  le_of_tendsto_of_frequently h.outer ((hu.and_eventually h.inner).mono fun _ ht =>
    le_of_tendsto ht.2 ht.1)

lemma Readout.below (h : Readout L F x) (hx : x < c) : Ceiling L F c :=
  ((h.outer.eventually (gt_mem_nhds hx)).and h.inner).frequently.mono fun _ ht =>
    ht.2.eventually (ge_mem_nhds ht.1)

lemma Readout.zero_iff (h : Readout L F x) (hx : 0 ≤ x) :
    (∀ r, Ceiling L F (node r)) ↔ x = 0 := by
  constructor
  · intro hs
    have ht : Tendsto node atTop (𝓝 0) := node_tendsto.mono_right nhdsWithin_le_nhds
    exact le_antisymm (ge_of_tendsto ht (Eventually.of_forall fun r => h.upper (hs r))) hx
  exact fun he r => h.below (he.trans_lt (node_pos r))

def evaluate (P : ∀ k, Patch k) (q : (Word → ℂ) → ℝ) (D : Data) (t : ℕ) :=
  q (approximate P D t)

lemma Sampled.readout (h : Sampled P L) {q : (Word → ℂ) → ℝ} (hc : Continuous q) :
    Readout L (evaluate P q) (q (decoded P L)) :=
  ⟨Eventually.of_forall fun t =>
    (hc.tendsto _).comp (approx_inner (sampled_regular h).1 P t),
    (hc.tendsto _).comp (approx_outer h)⟩

end ChargeLimit.Reconstruction
