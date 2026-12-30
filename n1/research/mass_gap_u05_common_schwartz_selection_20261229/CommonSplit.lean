import XuGap.CommonStatement

/-!
# Fixed-period bounds followed by bounds on cutoff limits

No interchange of limits. The first step uses a different estimate
at each period. At the second step there are no finite-cutoff
quantifiers in the estimate.
-/

noncomputable section
open LatticeGap GoT Filter Topology
namespace XuGap.CommonOS

variable {tr : Trajectory} (R : Renormalization tr)

def Admissible {k : ℕ} (ρ ε : ℝ) (f : Fin k → Test) : Prop :=
  (∀ j, tsupport (f j) ⊆ Metric.closedBall 0 ρ) ∧
    ∀ j j', j < j' → ∀ x ∈ tsupport (f j), ∀ y ∈ tsupport (f j'), x 0 + ε ≤ y 0

def FixedBounds : Prop :=
  ∀ (i k : ℕ) (V : Fin k → Label) (ρ ε : ℝ), 0 < ε →
    ∃ (C : ℝ) (s : Finset (ℕ × ℕ)), ∀ᶠ N in atTop, ∀ f, Admissible ρ ε f →
      ‖R.corr i N V f‖ ≤ C * ∏ j, s.sup (schwartzSeminormFamily ℂ E4 ℂ) (f j)

def CutoffLimits (c : ℕ → ℕ) (Y : ℕ → Schwinger) : Prop :=
  ∀ i k V f, TimeOrdered f → Tendsto (fun N => R.corr i (c N) V f) atTop (𝓝 (Y i k V f))

def LimitBounds (Y : ℕ → Schwinger) : Prop :=
  ∀ (k : ℕ) (V : Fin k → Label) (ρ ε : ℝ), 0 < ε →
    ∃ (C : ℝ) (s : Finset (ℕ × ℕ)), ∀ᶠ i in atTop, ∀ f, Admissible ρ ε f →
      ‖Y i k V f‖ ≤ C * ∏ j, s.sup (schwartzSeminormFamily ℂ E4 ℂ) (f j)

theorem choose_cutoffs (h : FixedBounds R) :
    ∃ (c : ℕ → ℕ) (Y : ℕ → Schwinger), StrictMono c ∧ CutoffLimits R c Y := by
  have he : FirstBounds (correlations R) := by
    intro i k V p
    obtain ⟨ρ,ε,hε,hp⟩ := slab_implies p
    obtain ⟨C,s,hs⟩ := h i k V ρ ε hε
    exact ⟨C,s,hs.mono fun _ hn => fun f hf => hn f (hp f hf)⟩
  obtain ⟨B,hB,hb⟩ := label_span
  letI := hB.to_subtype
  obtain ⟨c,hc,ht⟩ := inner_selection B (separate_corr R) hb he
  exact ⟨c,box (correlations R) c,hc,ht⟩

theorem choose_periods {c : ℕ → ℕ} {Y : ℕ → Schwinger} (hy : CutoffLimits R c Y)
    (hb : LimitBounds Y) :
    ∃ p : ℕ → ℕ, StrictMono p ∧ ∃ S : Schwinger,
      ∀ k V f, TimeOrdered f → Tendsto (fun i => Y (p i) k V f) atTop (𝓝 (S k V f)) := by
  have eq (i k V f) (hf : TimeOrdered f) :
      box (correlations R) c i k V f = Y i k V f := (hy i k V f hf).limUnder_eq
  have he : SecondBounds (correlations R) c := by
    intro k V p
    obtain ⟨ρ,ε,hε,hp⟩ := slab_implies p
    obtain ⟨C,s,hs⟩ := hb k V ρ ε hε
    refine ⟨C,s,?_⟩
    filter_upwards [hs] with i hi
    intro f hf
    rw [eq i k V f (fits_ordered hf)]
    exact hi f (hp f hf)
  have hi : Inner (correlations R) c := by
    intro i k V f hf
    rw [eq i k V f hf]
    exact hy i k V f hf
  obtain ⟨B,hB,hs⟩ := label_span
  letI := hB.to_subtype
  obtain ⟨p,hp,ht⟩ := period_selection B (separate_corr R) hs hi he
  refine ⟨p,hp,fun k V f => limUnder atTop (fun i => Y (p i) k V f),fun k V f hf => ?_⟩
  apply Settles.limit
  obtain ⟨z,hz⟩ := (ht k V f hf).canonical.2
  exact ⟨z,hz.congr fun i => eq (p i) k V f hf⟩

theorem compactness_split (h : FixedBounds R)
    (ha : ∀ c Y, StrictMono c → CutoffLimits R c Y → LimitBounds Y) :
    Nonempty (Selection R) := by
  obtain ⟨c,Y,hc,hy⟩ := choose_cutoffs R h
  obtain ⟨p,hp,S,hs⟩ := choose_periods R hy (ha c Y hc hy)
  exact ⟨⟨p,c,hp,hc,S,(fun i => Y (p i)),fun k V f hf =>
    ⟨Eventually.of_forall (fun i => hy (p i) k V f hf),hs k V f hf⟩⟩⟩

#print axioms XuGap.CommonOS.Admissible
#print axioms XuGap.CommonOS.FixedBounds
#print axioms XuGap.CommonOS.CutoffLimits
#print axioms XuGap.CommonOS.LimitBounds
#print axioms XuGap.CommonOS.choose_cutoffs
#print axioms XuGap.CommonOS.choose_periods
#print axioms XuGap.CommonOS.compactness_split

end XuGap.CommonOS
