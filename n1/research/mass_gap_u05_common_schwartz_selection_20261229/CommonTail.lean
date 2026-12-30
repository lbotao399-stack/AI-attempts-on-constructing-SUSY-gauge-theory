import XuGap.CommonSplit

/-!
# Field-dependent onset in both stages

For each fixed label tuple and each of the countably many
ordered support regions the cutoff may require large periods.
This gives simultaneous convergence on that region past one
threshold for the tuple. Neither the threshold nor the bounds
have to work for every field at once.
-/

noncomputable section
open LatticeGap GoT Filter Topology
namespace XuGap.CommonOS

variable {tr : Trajectory} (R : Renormalization tr)

def LateBounds : Prop :=
  ∀ (k : ℕ) (V : Fin k → Label) (ρ ε : ℝ), 0 < ε → ∀ᶠ i in atTop,
    ∃ (C : ℝ) (s : Finset (ℕ × ℕ)), ∀ᶠ N in atTop, ∀ f, Admissible ρ ε f →
      ‖R.corr i N V f‖ ≤ C * ∏ j, s.sup (schwartzSeminormFamily ℂ E4 ℂ) (f j)

def LateLimits (c : ℕ → ℕ) : Prop :=
  ∀ k V (p : Cell k), ∀ᶠ i in atTop, AtCell (correlations R) c i k V p

def Late {k : ℕ} (p : Cell k) (X : ℕ → ℕ → Tests k → ℂ) : Prop :=
  ∀ᶠ i in atTop, ∀ f, Fits (slab p) f → Settles (fun N => X i N f)

theorem late_stable {k : ℕ} (p : Cell k) : Stable (Late p) := by
  constructor
  · exact Eventually.of_forall fun _ _ _ => settles_stable.zero
  · intro a b ha hb
    filter_upwards [ha,hb] with i hi hj
    exact fun f hf => settles_stable.add _ _ (hi f hf) (hj f hf)
  · intro c a ha
    filter_upwards [ha] with i hi
    exact fun f hf => settles_stable.scale c _ (hi f hf)

theorem choose_late (h : LateBounds R) :
    ∃ c : ℕ → ℕ, StrictMono c ∧ LateLimits R c := by
  obtain ⟨B,hB,hb⟩ := label_span
  letI := hB.to_subtype
  obtain ⟨c,hc,ht⟩ := cutoffs B (separate_corr R)
  refine ⟨c,hc,?_⟩
  intro k V p
  have hslot : LinearSlots (fun V : Fin k → Label => fun i N (f : Tests k) =>
      R.corr i (c N) V f) :=
    ⟨fun V j v w => funext fun i => funext fun N => funext fun f =>
      corr_add R i (c N) V f j v w,
     fun V j z v => funext fun i => funext fun N => funext fun f =>
      corr_smul R i (c N) V f j z v⟩
  have hB' (W : Fin k → B) :
      Late p (fun i N f => R.corr i (c N) (fun j => W j) f) := by
    obtain ⟨ρ,ε,hε,hp⟩ := slab_implies p
    filter_upwards [h k (fun j => W j) ρ ε hε] with i hi
    obtain ⟨C,s,hs⟩ := hi
    have he : Control (slab p) (fun N f => R.corr i N (fun j => W j) f) :=
      ⟨C,s,hs.mono fun _ hn => fun f hf => hn f (hp f hf)⟩
    exact fun f hf => ⟨_,ht i k W p he f hf⟩
  have hall := by_labels hslot (late_stable p) hb hB' V
  exact hall.mono fun i hi f hf => (hi f hf).limit

#print axioms XuGap.CommonOS.LateBounds
#print axioms XuGap.CommonOS.LateLimits
#print axioms XuGap.CommonOS.Late
#print axioms XuGap.CommonOS.late_stable
#print axioms XuGap.CommonOS.choose_late

end XuGap.CommonOS
