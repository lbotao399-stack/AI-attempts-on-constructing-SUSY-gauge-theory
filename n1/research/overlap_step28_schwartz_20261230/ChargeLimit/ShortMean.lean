import ChargeLimit.LineCluster

/-! Means of bounded order. The values above that order never enter
the computation of translated Gram sums. -/
noncomputable section
open Paper MeasureTheory
namespace ChargeLimit.GNS
open Physical Physical.CoreDomain

def short (k : ℕ) : Submodule ℂ Formal :=
  Submodule.span ℂ {v | ∃ w : Word, w.length ≤ k ∧ v = ket w}

variable {k l n : ℕ} {u v : Formal} {w : Word}

lemma short_ket (hw : w.length ≤ k) : ket w ∈ short k :=
  Submodule.subset_span ⟨w,hw,rfl⟩

lemma short_support (hu : u ∈ short k) (hw : w ∈ u.support) : w.length ≤ k := by
  by_contra h
  refine Finsupp.mem_support_iff.mp hw ?_
  clear hw
  induction hu using Submodule.span_induction with
  | mem _ hv =>
    obtain ⟨v,hh,rfl⟩ := hv
    exact Finsupp.single_eq_of_ne (show w ≠ v by rintro rfl; contradiction)
  | zero => rfl
  | add _ _ _ _ ih ik => rw [Finsupp.add_apply,ih,ik,add_zero]
  | smul z _ _ ih => rw [Finsupp.smul_apply,ih,smul_zero]

def shiftWord (a : X) (w : Word) : Word := w.map fun e => (e.1,push a 1 e.2)

lemma motion_shift (a : X) (w : Word) : motion a 1 (ket w) = ket (shiftWord a w) := by
  rw [motion_ket]
  induction w with
  | nil => rfl
  | cons e w ih =>
    rcases e with ⟨l,f⟩
    simp [basisMotion,ih,shiftWord,covariance_one,ite_smul]

lemma short_shift (a : X) (hu : u ∈ short k) : motion a 1 u ∈ short k := by
  induction hu using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨w,hw,rfl⟩ := h
    rw [motion_shift]
    exact short_ket (by simpa only [shiftWord,List.length_map] using hw)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ ih ik => rw [map_add]; exact Submodule.add_mem _ ih ik
  | smul z _ _ ih => rw [map_smul]; exact Submodule.smul_mem _ z ih

variable {S : Type*} [MeasurableSpace S] {P : Measure S}
  {m : S → Word → ℂ} {b : Word → ℂ}

def MeanAt (P : Measure S) (m : S → Word → ℂ) (b : Word → ℂ) (n : ℕ) : Prop :=
  ∀ w : Word, CompactWord w → w.length ≤ n → MeanValue P (fun s => m s w) (b w)

lemma MeanAt.pair (h : MeanAt P m b n) {x y : Word}
    (hx : CompactWord x) (hy : CompactWord y) (he : x.length + y.length ≤ n) :
    MeanValue P (fun s => entry (m s) x y) (entry b x y) := by
  induction x generalizing y with
  | nil => exact h y hy (by simpa using he)
  | cons e x ih =>
    rcases e with ⟨r,f⟩
    simp only [entry]
    apply MeanValue.sum
    intro j _
    apply MeanValue.scale
    apply ih (compact_tail hx)
    · intro e he'
      rcases List.mem_cons.mp he' with rfl|he'
      · change IsCompact (tsupport (mirror f))
        rw [mirror_support]
        exact compact_head hx
      · exact hy _ he'
    · simp only [List.length_cons] at he ⊢
      omega

theorem MeanAt.form (h : MeanAt P m b n) (hu : u ∈ compactSums ⊓ short k)
    (hv : v ∈ compactSums ⊓ short l) (he : k + l ≤ n) :
    MeanValue P (fun s => gram (entry (m s)) u v) (gram (entry b) u v) := by
  unfold gram Finsupp.sum
  exact MeanValue.sum _ fun _ hi => MeanValue.sum _ fun _ hj =>
    MeanValue.scale _ (h.pair (compact_support hu.1 hi) (compact_support hv.1 hj)
      ((Nat.add_le_add (short_support hu.2 hi) (short_support hv.2 hj)).trans he))

theorem MeanAt.lineTest (h : MeanAt P m b n) {V : ℕ → Formal} {a : ℕ → X}
    (hv : ∀ i, V i ∈ compactSums ⊓ short k) (he : k+k ≤ n)
    (hc : Separates (fun i d => overlap b (V i) 0 (d • a i))) :
    LineTest P m V a := by
  have hm (i d : ℕ) := h.form
    (u:=motion 0 1 (V i)) (v:=motion (d • a i) 1 (V i))
    ⟨compact_motion _ _ (hv i).1,short_shift _ (hv i).2⟩
    ⟨compact_motion _ _ (hv i).1,short_shift _ (hv i).2⟩ he
  refine ⟨fun i d => (hm i d).integrable.re,?_⟩
  have hx : (fun i d => ∫ s, line m V a i d s ∂P) =
      (fun i d => overlap b (V i) 0 (d • a i)) := by
    funext i d
    exact (integral_re (hm i d).integrable).trans (congrArg Complex.re (hm i d).mean)
  rw [hx]
  exact hc

end ChargeLimit.GNS
