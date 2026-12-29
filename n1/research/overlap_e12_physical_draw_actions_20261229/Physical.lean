import Assembly
import Incidence

noncomputable section
namespace Overlap.PhysicalDraw
set_option maxHeartbeats 1000000

open Filter Topology Finset

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ι D : Type*} [DecidableEq ι] {l : Filter D}

/-- The seven channels are inputs before localization. No convergence of P,
    of either raw derivative, of nu or of the correction K is required. -/
def pulled (P e w nu A K B : D → V) (i : D) :=
  completed (P i) (e i) (w i) (nu i) (B i) (A i) (K i)

omit [NormedSpace ℝ V] in
theorem pullback_limit (P e w nu A K B : D → V)
    (S : Finset (Finset ι)) (L : Finset ι) (C : D → Finset ι → V) (k j : Finset ι → V)
    (ha : Tendsto (fun i => A i - K i) l (𝓝 0))
    (hb : Tendsto B l (𝓝 (∑ a ∈ S, k a)))
    (hc : ∀ a ∈ S, Disjoint a L → Tendsto (fun i => C i a) l (𝓝 (k a)))
    (hj : ∀ a ∈ S, ¬ Disjoint a L → k a = j a) :
    Tendsto (fun i => extractMark S L (pulled P e w nu A K B i) (C i)) l
      (𝓝 (meeting S L j)) :=
  marked_convergence S L _ _ _ _ (convergence P e w nu A K B _ ha hb) hc hj

/-- All physical marks on the masked gluino pullback tend to zero. -/
theorem gluino_limit (P e w nu A K U : D → V) (z : D → ℝ) (F : V)
    (S : Finset (Finset ι)) (L : Finset ι) (C : D → Finset ι → V)
    (ha : Tendsto (fun i => A i - K i) l (𝓝 0))
    (hz : Tendsto z l (𝓝 0)) (hu : Tendsto U l (𝓝 F))
    (hc : ∀ a ∈ S, Disjoint a L → Tendsto (fun i => C i a) l (𝓝 0)) :
    Tendsto (fun i => extractMark S L
      (pulled P e w nu A K (fun i => z i • U i) i) (C i)) l (𝓝 0) := by
  have hb := hz.smul hu
  rw [zero_smul] at hb
  have h := pullback_limit P e w nu A K (fun i => z i • U i) S L C
    (fun _ => 0) (fun _ => 0) ha (by simpa using hb) hc (fun _ _ _ => rfl)
  simpa only [meeting, sum_const_zero] using h

/-- The gauge mark keeps only the meeting jets, with its original minus. -/
theorem gauge_limit (P e w nu A K U R : D → V) (q z : D → ℝ) (F : V)
    (S : Finset (Finset ι)) (L : Finset ι) (C : D → Finset ι → V) (k j : Finset ι → V)
    (ha : Tendsto (fun i => A i - K i) l (𝓝 0))
    (hq : Tendsto q l (𝓝 1)) (hz : Tendsto z l (𝓝 0))
    (hu : Tendsto U l (𝓝 F)) (hr : Tendsto R l (𝓝 (∑ a ∈ S, k a)))
    (hc : ∀ a ∈ S, Disjoint a L → Tendsto (fun i => C i a) l (𝓝 (-k a)))
    (hj : ∀ a ∈ S, ¬ Disjoint a L → k a = j a) :
    Tendsto (fun i => extractMark S L
      (pulled P e w nu A K (fun i => gauge (q i) (R i) (z i • U i)) i) (C i)) l
      (𝓝 (-meeting S L j)) := by
  have hb := (two_priorities q z R U _ _ hq hz hr hu).2
  have h := pullback_limit P e w nu A K (fun i => gauge (q i) (R i) (z i • U i)) S L C
    (fun a => -k a) (fun a => -j a) ha (by rwa [sum_neg_distrib]) hc
      (fun a h1 h2 => congrArg Neg.neg (hj a h1 h2))
  simpa only [meeting, sum_neg_distrib] using h

#print axioms Overlap.PhysicalDraw.pulled
#print axioms Overlap.PhysicalDraw.pullback_limit
#print axioms Overlap.PhysicalDraw.gluino_limit
#print axioms Overlap.PhysicalDraw.gauge_limit

end Overlap.PhysicalDraw
