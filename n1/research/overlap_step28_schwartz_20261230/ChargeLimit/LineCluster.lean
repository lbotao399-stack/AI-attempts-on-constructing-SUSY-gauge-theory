import ChargeLimit.MeanBlock

/-! Cluster tests along a single line of translations at each scale.
The step may itself shrink with the scale. -/
noncomputable section
open Paper MeasureTheory Filter
open scoped Topology
namespace ChargeLimit.GNS
open Physical Physical.Frames

lemma motion_add (a b : X) (v : Formal) :
    motion (a+b) 1 v = motion a 1 (motion b 1 v) := by
  have he : L 1 b = b := by
    apply WithLp.ofLp_injective
    rw [Frames.L_apply,lorentz_one,Matrix.one_mulVec]
  simpa only [event,he,one_mul] using motion_mul a b 1 1 v

lemma InvariantState.distance {m : Word → ℂ} (h : InvariantState m)
    (v : Formal) (a : X) (i j : ℕ) (hij : i ≤ j) :
    overlap m v (i • a) (j • a) = overlap m v 0 ((j-i) • a) := by
  obtain ⟨R⟩ := h.positive.space
  have he : i • a + (j-i) • a = j • a := by rw [← add_smul,Nat.add_sub_of_le hij]
  rw [overlap,overlap,motion_one,← he,motion_add]
  exact congrArg Complex.re (R.preserves h.invariant (i • a) 1 v (motion ((j-i) • a) 1 v))

/-- Uniform bound at zero separation. At positive separation only an
iterated upper bound is required. -/
structure Separates (k : ℕ → ℕ → ℝ) : Prop where
  self : ∃ C, ∀ᶠ n in atTop, k n 0 ≤ C
  tail : ∀ ε : ℝ, 0 < ε → ∀ᶠ d in atTop, ∀ᶠ n in atTop, k n d ≤ ε

lemma Separates.of_limit {k : ℕ → ℕ → ℝ} {L : ℕ → ℝ}
    (h : ∀ d, Tendsto (fun n => k n d) atTop (𝓝 (L d)))
    (hl : Tendsto L atTop (𝓝 0)) : Separates k where
  self := ⟨L 0 + 1,((h 0).eventually (gt_mem_nhds (by linarith))).mono fun _ h' => h'.le⟩
  tail ε hε := by
    filter_upwards [hl.eventually (gt_mem_nhds hε)] with d hd
    exact ((h d).eventually (gt_mem_nhds hd)).mono fun _ h' => h'.le

variable {S : Type*} [MeasurableSpace S] {P : Measure S} {m : S → Word → ℂ}
  {v : ℕ → Formal} {a : ℕ → X}

def grid (m : S → Word → ℂ) (v : ℕ → Formal) (a : ℕ → X) (n i j : ℕ) (s : S) :=
  overlap (m s) (v n) (i • a n) (j • a n)

def line (m : S → Word → ℂ) (v : ℕ → Formal) (a : ℕ → X) (n d : ℕ) (s : S) :=
  overlap (m s) (v n) 0 (d • a n)

structure LineTest (P : Measure S) (m : S → Word → ℂ) (v : ℕ → Formal) (a : ℕ → X) : Prop where
  finite : ∀ n d, Integrable (line m v a n d) P
  decay : Separates (fun n d => ∫ s, line m v a n d s ∂P)

variable (hs : ∀ᵐ s ∂P, InvariantState (m s))
include hs

lemma grid_eq (v : ℕ → Formal) (a : ℕ → X) (n i j : ℕ) (hij : i ≤ j) :
    grid m v a n i j =ᵐ[P] line m v a n (j-i) :=
  hs.mono fun _ h => h.distance _ _ i j hij

lemma grid_flip (v : ℕ → Formal) (a : ℕ → X) (n i j : ℕ) :
    grid m v a n i j =ᵐ[P] grid m v a n j i :=
  hs.mono fun _ h => h.symmetric _ _ _

theorem LineTest.cluster (h : LineTest P m v a) : Clusters (meanKernel P (grid m v a)) where
  symm n i j := integral_congr_ae (grid_flip hs v a n i j)
  bounded := by
    obtain ⟨C,hc⟩ := h.decay.self
    refine ⟨C,fun i => ?_⟩
    filter_upwards [hc] with n hn
    rw [meanKernel,integral_congr_ae (grid_eq hs v a n i i le_rfl),Nat.sub_self]
    exact hn
  separated i ε hε := by
    obtain ⟨d,hd⟩ := eventually_atTop.1 (h.decay.tail ε hε)
    filter_upwards [eventually_ge_atTop (d+i)] with j hj
    filter_upwards [hd (j-i) (by omega)] with n hn
    rw [meanKernel,integral_congr_ae (grid_eq hs v a n i j (by omega))]
    exact hn

theorem LineTest.small (h : LineTest P m v a) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, SmallMean P (fun s => coefficient (m s) (v n)) ε := by
  refine (h.cluster hs).deviation ?_ ?_ ε hε
  · intro n i j
    rcases le_total i j with hij|hij
    · exact (h.finite n _).congr (grid_eq hs v a n i j hij).symm
    · exact (h.finite n _).congr
        ((grid_eq hs v a n j i hij).symm.trans (grid_flip hs v a n j i))
  · exact fun n I => hs.mono fun _ h' => h'.compare _ (fun i => i • a n) I

end ChargeLimit.GNS
