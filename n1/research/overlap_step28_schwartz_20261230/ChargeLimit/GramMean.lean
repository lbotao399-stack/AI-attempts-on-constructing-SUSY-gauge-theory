import ChargeLimit.CompactDifference

/-! Compact-word averages suffice for every quadratic expression on
the compact polynomial domain. All expansions before the integral
are finite, including the recursion for reflected Majorana labels. -/
noncomputable section
open Paper MeasureTheory
namespace ChargeLimit.GNS
open Physical

lemma compact_support {u : Formal} (hu : u ∈ compactSums) {w : Word} (hw : w ∈ u.support) :
    CompactWord w := by
  by_contra h
  refine (Finsupp.mem_support_iff.mp hw) ?_
  clear hw
  induction hu using Submodule.span_induction with
  | mem _ hv =>
    obtain ⟨v,hh,rfl⟩ := hv
    exact Finsupp.single_eq_of_ne (show w ≠ v by rintro rfl; contradiction)
  | zero => rfl
  | add _ _ _ _ ih ik => rw [Finsupp.add_apply,ih,ik,add_zero]
  | smul z _ _ ih => rw [Finsupp.smul_apply,ih,smul_zero]

variable {S : Type*} [MeasurableSpace S] {P : Measure S}

structure MeanValue (P : Measure S) (a : S → ℂ) (b : ℂ) : Prop where
  integrable : Integrable a P
  mean : (∫ s, a s ∂P) = b

lemma MeanValue.sum {ι : Type*} (I : Finset ι) {a : ι → S → ℂ} {b : ι → ℂ}
    (h : ∀ i ∈ I, MeanValue P (a i) (b i)) :
    MeanValue P (fun s => ∑ i ∈ I, a i s) (∑ i ∈ I, b i) where
  integrable := integrable_finsetSum _ (fun i hi => (h i hi).integrable)
  mean := (integral_finsetSum _ (fun i hi => (h i hi).integrable)).trans
    (Finset.sum_congr rfl fun i hi => (h i hi).mean)

lemma MeanValue.scale {a : S → ℂ} {b : ℂ} (z : ℂ) (h : MeanValue P a b) :
    MeanValue P (fun s => z * a s) (z * b) :=
  ⟨h.integrable.const_mul _,by rw [integral_const_mul,h.mean]⟩

def CompactMean (P : Measure S) (m : S → Word → ℂ) (b : Word → ℂ) : Prop :=
  ∀ w, CompactWord w → MeanValue P (fun s => m s w) (b w)

variable {m : S → Word → ℂ} {b : Word → ℂ}

lemma CompactMean.pair (h : CompactMean P m b)
    {u v : Word} (hu : CompactWord u) (hv : CompactWord v) :
    MeanValue P (fun s => entry (m s) u v) (entry b u v) := by
  induction u generalizing v with
  | nil => exact h v hv
  | cons e w ih =>
    rcases e with ⟨l,f⟩
    simp only [entry]
    apply MeanValue.sum
    intro j _
    apply MeanValue.scale
    apply ih (compact_tail hu)
    intro e he
    rcases List.mem_cons.mp he with rfl|he
    · change IsCompact (tsupport (mirror f))
      rw [mirror_support]
      exact compact_head hu
    · exact hv _ he

theorem CompactMean.form (h : CompactMean P m b)
    {u v : Formal} (hu : u ∈ compactSums) (hv : v ∈ compactSums) :
    MeanValue P (fun s => gram (entry (m s)) u v) (gram (entry b) u v) := by
  unfold gram Finsupp.sum
  exact MeanValue.sum _ fun _ hi => MeanValue.sum _ fun _ hj =>
    MeanValue.scale _ (h.pair (compact_support hu hi) (compact_support hv hj))

end ChargeLimit.GNS
