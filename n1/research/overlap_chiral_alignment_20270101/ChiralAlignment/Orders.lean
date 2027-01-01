import ChiralAlignment.History
import ChargedWave.Trajectory

/-! Take one cofinal finite comparison for each tolerance, respecting the three nested thresholds. This selection is only used for an existence assertion about a fixed reconstruction. -/

noncomputable section

open Filter Topology Set Function
open Complex Matrix GoT GoT.Theory GoT.WardLib LatticeGap LatticeGap.Xi
open LatticeDag LatticeDag.FieldNodes LatticeDag.Symmetry LatticeDag.Split
open LatticeDag.NameList LatticeDag.RingSplit Recon.Quarter
open LatticeDag.RingSplit.FreeModel (freeM)
open scoped SchwartzMap ComplexConjugate InnerProductSpace
open MeasureTheory LatticeDag.Action LatticeDag.Charges LatticeDag.WardLabels
open LatticeDag.Flow
open LatticeDag.Xi LatticeDag.Decay
open TraceSpin
open AxialCurrent
namespace ChiralAlignment

open ChargedWave (Chart Along Step)
variable {T : Theory} {F : Frame freeM T} {p m : T.dim 6}

def Compare (F : Frame freeM T) (p m : T.dim 6) (l : Chart) (b : ℕ → ℝ)
    (δ : ℝ) (j i N : ℕ) : Prop :=
  l.tier j ≤ N ∧ Allow (l.step i N) b (l.tier j) N ∧
  ∃ (u v : freeM.X 6) (t : ℂ), dist u x < δ ∧ dist v y < δ ∧
    ‖pairAt F p m j t - intrinsic (l.step i N) (l.tier j) N u v‖ < δ

theorem choose_order {W : ℝ → ℕ → ℕ → ℕ → Prop}
    (h : ∀ δ : ℝ, 0 < δ → Along (W δ)) (d : ℕ → ℝ) (p₀ : ∀ j, 0 < d j) :
    ∃ σ ι N : ℕ → ℕ, Tendsto σ atTop atTop ∧ Tendsto ι atTop atTop ∧
      Tendsto N atTop atTop ∧ ∀ j, W (d j) (σ j) (ι j) (N j) := by
  have key (j : ℕ) : ∃ k i N, j ≤ k ∧ j ≤ i ∧ j ≤ N ∧ W (d j) k i N := by
    obtain ⟨k,a,u⟩ := ((eventually_ge_atTop j).and (h _ (p₀ j))).exists
    obtain ⟨i,e,v⟩ := ((eventually_ge_atTop j).and u).exists
    obtain ⟨N,c,w⟩ := ((eventually_ge_atTop j).and v).exists
    exact ⟨k,i,N,a,e,c,w⟩
  choose σ ι N a b c w using key
  exact ⟨σ,ι,N,tendsto_atTop_mono a tendsto_id,tendsto_atTop_mono b tendsto_id,
    tendsto_atTop_mono c tendsto_id,w⟩

theorem of_menu (I J : ℕ → ℕ) {l : Chart} {b : ℕ → ℝ} (up : Tendsto l.tier atTop atTop)
    (hb : Summable b) (h : ∀ δ : ℝ, 0 < δ → Along (fun j i N => Compare F p m l b δ j (I i) (J N))) : History F p m := by
  let d (i : ℕ) : ℝ := 1 / ((i:ℝ)+1)
  have td : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨σ,ι,N,S,_,_,a⟩ := choose_order h d (fun _ => by unfold d; positivity)
  choose u v t hu hv e using fun j => (a j).2.2
  refine ⟨σ,l.tier ∘ σ,J ∘ N,fun j => l.step (I (ι j)) (J (N j)),t,b,u,v,S,up.comp S,hb,
    Eventually.of_forall (fun j => ⟨(a j).1,(a j).2.1⟩),?_,?_,?_⟩
  · exact Metric.tendsto_nhds.mpr fun ε z =>
      (td.eventually (gt_mem_nhds z)).mono fun i a' => (hu i).trans a'
  · exact Metric.tendsto_nhds.mpr fun ε z =>
      (td.eventually (gt_mem_nhds z)).mono fun i a' => (hv i).trans a'
  · refine Metric.tendsto_nhds.mpr fun ε z => ?_
    filter_upwards [td.eventually (gt_mem_nhds z)] with i hi
    rw [dist_zero_right]
    exact (e i).trans hi

theorem of_ordered {l : Chart} {b : ℕ → ℝ} (up : Tendsto l.tier atTop atTop)
    (hb : Summable b) (h : ∀ δ : ℝ, 0 < δ → Along (Compare F p m l b δ)) : History F p m :=
  of_menu id id up hb h

end ChiralAlignment

#print axioms ChiralAlignment.choose_order
#print axioms ChiralAlignment.of_menu
#print axioms ChiralAlignment.of_ordered
