import ChargeLimit.ReflectionIff
import ChargeLimit.LatticeLinear

/-! Formulation directly on the signed lattice. A negative lower
error and a reality error may vanish at arbitrary rates, separately
for each fixed finite Gram test. -/
noncomputable section
open Paper Filter
open scoped ComplexOrder Topology
namespace ChargeLimit.Reflection
open Physical Ordered Reconstruction
variable {L : Regulators} {u v : Word}

def raw (L : Regulators) (n : ℕ) : Data :=
  ⟨fun l f => L.correlation l f n⟩

lemma osEntry_converges (hc : L.Converges) (hu : Bands u) (hv : Bands v) (ha : Apart u v) :
    Tendsto (fun n => osEntry (raw L n) u v) atTop (𝓝 (osEntry L.table u v)) := by
  induction u generalizing v with
  | nil => exact (hc.limit (fun i => (v.get i).1) _ hv.ordered).div_const _
  | cons e u ih =>
    rcases e with ⟨l,f⟩
    simp only [osEntry]
    exact tendsto_finsetSum _ fun j _ =>
      (ih hu.tail (hv.prepend ha (compact_head hu.compact) j) (ha.next hu j)).const_mul _

def NearlyPositive (z : ℕ → ℂ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, -δ ≤ (z n).re ∧ |(z n).im| ≤ δ

theorem nearly_iff {z : ℕ → ℂ} {a : ℂ} (h : Tendsto z atTop (𝓝 a)) :
    NearlyPositive z ↔ 0 ≤ a := by
  have hr' : Tendsto (fun n => (z n).re) atTop (𝓝 a.re) := (Complex.continuous_re.tendsto _).comp h
  have hi' : Tendsto (fun n => |(z n).im|) atTop (𝓝 |a.im|) :=
    (Complex.continuous_im.abs.tendsto _).comp h
  rw [Complex.nonneg_iff]
  constructor
  · intro hp
    constructor
    · by_contra! ha
      obtain ⟨n,h₁,h₂⟩ := ((hp (-a.re/2) (by linarith)).and
        (hr'.eventually (gt_mem_nhds (show a.re < a.re/2 by linarith)))).exists
      linarith [h₁.1]
    · by_contra ha
      have hx := abs_pos.mpr (Ne.symm ha)
      obtain ⟨n,h₁,h₂⟩ := ((hp (|a.im|/2) (by linarith)).and
        (hi'.eventually (lt_mem_nhds (show |a.im|/2 < |a.im| by linarith)))).exists
      exact (not_lt_of_ge h₁.2) h₂
  rintro ⟨hr,hi⟩ δ hδ
  exact (hr'.eventually (lt_mem_nhds (show -δ < a.re by linarith))).and
    (hi'.eventually (gt_mem_nhds (show |a.im| < δ by simpa [← hi] using hδ)) ) |>.mono
      fun _ hn => ⟨hn.1.le,hn.2.le⟩

def AsymptoticReflection (L : Regulators) : Prop :=
  ∀ {ι : Type} (s : Finset ι) (u : ι → Word) (a : ι → ℂ), (∀ i ∈ s, Past (u i)) →
    NearlyPositive (fun n => form s u a (osEntry (raw L n)))

theorem limit_reflection_iff (hc : L.Converges) :
    AsymptoticReflection L ↔ ReflectionPositive L.table := by
  have ht {ι : Type} (s : Finset ι) (u : ι → Word) (a : ι → ℂ) (h : ∀ i ∈ s, Past (u i)) :
      NearlyPositive (fun n => form s u a (osEntry (raw L n))) ↔
      0 ≤ form s u a (osEntry L.table) := by
    apply nearly_iff
    refine tendsto_finsetSum _ fun i hi => tendsto_finsetSum _ fun j hj => ?_
    exact (osEntry_converges hc (h i hi).bands (h j hj).bands
      ((h i hi).apart (h j hj))).const_mul _
  constructor
  · exact fun hp _ s u a h => (ht s u a h).mp (hp s u a h)
  exact fun hp _ s u a h => (ht s u a h).mpr (hp s u a h)

theorem lattice_positive_iff (hc : L.Converges) (hd : Envelope L.table) :
    AsymptoticReflection L ↔ GNS.Positive (GNS.entry L.table.moment) :=
  (limit_reflection_iff hc).trans (reflection_iff hd)

end ChargeLimit.Reflection
