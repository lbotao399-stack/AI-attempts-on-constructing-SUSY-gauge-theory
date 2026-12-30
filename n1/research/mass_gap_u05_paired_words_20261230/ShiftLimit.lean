import PairedWords.Safe
import PairedWords.Tensor
import PairedWords.Schwartz

/-! An infinitesimal common profile translation at fixed period, with the cutoff moving. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT MeasureTheory
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact LatticeDag.ChargeWitness
variable {tr : Trajectory} {k : ℕ}

variable {D : Notes tr} {i : ℕ} {δ : ℝ} {A : Set Label}
variable {V : Fin k → Label} {f : Fin k → Test}

theorem equi_read (h : Conventions D) (hz : ScalarContinuous D i A)
    (b : PointBound D i A) (hv : ∀ j, V j ∈ A)
    (hδ : 0 < δ) (hw : Inside tr i δ (wordAt V f)) (hs : (wordAt V f).Pairwise (Sep δ)) :
    CommonControl (supportSpace f δ) (fun N => readingForm D i N V h) := by
  refine fixed_control (fun _ => supp_closed _)
    (fun N => continuous_form D i N V h fun j => hz N (V j) (hv j)) ?_
  intro g hg
  simp only [form_word]
  exact safe_points b hv hδ hw hs g hg

theorem move_read (h : Conventions D) (hz : ScalarContinuous D i A)
    (b : PointBound D i A) (hv : ∀ j, V j ∈ A)
    (hδ : 0 < δ) (hw : Inside tr i δ (wordAt V f)) (hs : (wordAt V f).Pairwise (Sep δ))
    {v : ℕ → E4} (t : Tendsto v atTop (𝓝 0)) :
    Tendsto (fun N => wordO D.R D.z i N ((wordAt V f).map (shiftM (v N))) -
      wordO D.R D.z i N (wordAt V f)) atTop (𝓝 0) := by
  have hc (j : Fin k) : HasCompactSupport (f j) := compact_support hw (mem_at V f j)
  have hS (j : Fin k) (g : Test) : g ∈ supportSpace f δ j ↔ tsupport g ⊆ region (f j) (δ/4) :=
    supp_iff (region_compact (hc j) _).isClosed _
  have hlim := perturb (equi_read h hz b hv hδ hw hs)
    (fun N j => shiftT (v N) (f j)) f (fun j => (hS j _).mpr (base_mem _ (by positivity)))
    ((t.eventually (Metric.closedBall_mem_nhds _ (show 0 < δ / 4 by positivity))).mono
      (fun N hN j => (hS j _).mpr (move_mem (by simpa [Metric.mem_closedBall] using hN) _)))
    (fun j => (translate_limit (hc j)).comp t)
  simp only [form_word,wordAt] at hlim
  simp only [wordAt,List.map_ofFn]
  exact hlim

#print axioms PairedWords.equi_read
#print axioms PairedWords.move_read

end PairedWords
end
