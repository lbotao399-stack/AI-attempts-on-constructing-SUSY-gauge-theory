import XuGap.CommonScheme

/-! # Diagonalize over a spanning family at both steps -/

noncomputable section
open Filter Topology
namespace XuGap.CommonOS

variable {L : Type} [AddCommGroup L] [Module ℂ L] {X : ArrayOf L}
    (B : Set L) [Countable B]

abbrev Tuple (B : Set L) := Σ k, Fin k → B

def Ready (X : ArrayOf L) (c : ℕ → ℕ) : Prop :=
  ∀ i k (V : Fin k → B) (p : Cell k),
    Control (slab p) (fun N => X i N k (fun j => V j)) →
    AtCell X c i k (fun j => V j) p

theorem cutoffs (h : Separate X) :
    ∃ c : ℕ → ℕ, StrictMono c ∧ Ready B X c := by
  let J := ℕ × Tuple B
  obtain ⟨c,hc,ht⟩ := family (fun j : J => j.2.1)
    (fun j N => X j.1 N j.2.1 (fun i => j.2.2 i))
  refine ⟨c,hc,fun i k V p hb f hf => ?_⟩
  have e := ht (i,⟨k,V⟩) p hb (Eventually.of_forall fun N g _ j u _ =>
    h.tests i N k (fun l => V l) g j u) f hf
  exact e.limit

theorem periods (h : Separate X) (hb : Submodule.span ℂ B = ⊤) {c : ℕ → ℕ}
    (ht : ∀ k (V : Fin k → B) (p : Cell k),
      (∀ᶠ i in atTop, AtCell X c i k (fun j => V j) p) ∧
      Control (slab p) (fun i => box X c i k (fun j => V j))) :
    ∃ p, StrictMono p ∧ Both X p c := by
  obtain ⟨p,hp,hs⟩ := family (fun j : Tuple B => j.1)
    (fun j i => box X c i j.1 (fun r => j.2 r))
  refine ⟨p,hp,fun k V f hf => ?_⟩
  obtain ⟨w,hw⟩ := covered hf
  refine by_labels (h.both p c k f) iterates_stable hb (fun W => ?_) V
  obtain ⟨ht₁,ht₂⟩ := ht k W w
  refine ⟨fun i => box X c (p i) k (fun j => W j) f,?_,?_⟩
  · filter_upwards [hp.tendsto_atTop.eventually ht₁] with i hi
    exact hi f hw
  · exact hs ⟨k,W⟩ w ht₂ (ht₁.mono fun _ e => e.sub h) f hw

theorem inner_selection (h : Separate X) (hb : Submodule.span ℂ B = ⊤)
    (ha : FirstBounds X) : ∃ c, StrictMono c ∧ Inner X c := by
  obtain ⟨c,hc,ht⟩ := cutoffs B h
  refine ⟨c,hc,fun i k V f hf => ?_⟩
  obtain ⟨p,hp⟩ := covered hf
  suffices e : Settles (fun N => X i (c N) k V f) from e.limit
  exact by_labels (h.first i c k f) settles_stable hb
    (fun W => ⟨_,ht i k W p (ha i k _ p) f hp⟩) V

theorem period_selection (h : Separate X) (hb : Submodule.span ℂ B = ⊤)
    {c : ℕ → ℕ} (hi : Inner X c) (ha : SecondBounds X c) :
    ∃ p, StrictMono p ∧ Both X p c :=
  periods B h hb (fun k V p => ⟨Eventually.of_forall fun i f hf =>
    hi i k (fun j => V j) f (fits_ordered hf),ha k _ p⟩)

theorem split_selection (h : Separate X) (hb : Submodule.span ℂ B = ⊤)
    (ha : FirstBounds X) (hd : ∀ c, StrictMono c → Inner X c → SecondBounds X c) :
    ∃ c p, StrictMono c ∧ StrictMono p ∧ Inner X c ∧ Both X p c := by
  obtain ⟨c,hc,hi⟩ := inner_selection B h hb ha
  obtain ⟨p,hp,ht⟩ := period_selection B h hb hi (hd c hc hi)
  exact ⟨c,p,hc,hp,hi,ht⟩

theorem double_selection (h : Separate X) (hb : Submodule.span ℂ B = ⊤)
    (ha : DoubleBounds X) : ∃ c p, StrictMono c ∧ StrictMono p ∧ Both X p c := by
  obtain ⟨c,hc,ht⟩ := cutoffs B h
  suffices e : ∃ p, StrictMono p ∧ Both X p c by
    obtain ⟨p,hp,he⟩ := e
    exact ⟨c,p,hc,hp,he⟩
  apply periods B h hb
  intro k V p
  obtain ⟨C,s,he⟩ := ha k (fun j => V j) p
  have hi := he.mono fun i hu => ht i k V p ⟨C,s,hu⟩
  refine ⟨hi,C,s,?_⟩
  filter_upwards [he,hi] with i hu hv
  exact control_limit (X := fun N => X i (c N) k (fun j => V j)) hv
    (hc.tendsto_atTop.eventually hu)

#print axioms XuGap.CommonOS.Tuple
#print axioms XuGap.CommonOS.Ready
#print axioms XuGap.CommonOS.cutoffs
#print axioms XuGap.CommonOS.periods
#print axioms XuGap.CommonOS.inner_selection
#print axioms XuGap.CommonOS.period_selection
#print axioms XuGap.CommonOS.split_selection
#print axioms XuGap.CommonOS.double_selection

end XuGap.CommonOS
