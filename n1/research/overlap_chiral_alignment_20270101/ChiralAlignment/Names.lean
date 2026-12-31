import ChiralAlignment.Window

/-! The interior comparison is sufficient along one sequence with one common scale. It also proves independence of the named mass columns on that mixture. -/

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

variable {T : Theory} {F : Frame freeM T} {p m : T.dim 6}

def pairAt (F : Frame freeM T) (p m : T.dim 6) (i : ℕ) (t : ℂ) :=
  (t • F.J 6 i p, t • F.J 6 i m)

def Arrival (F : Frame freeM T) (p m : T.dim 6) : Prop :=
  ∃ (σ : ℕ → ℕ) (t : ℕ → ℂ), Tendsto σ atTop atTop ∧
    Tendsto (fun i => pairAt F p m (σ i) (t i)) atTop (𝓝 (x,y))

theorem test_arrival (h : Arrival F p m) : Window F p m := by
  obtain ⟨σ,t,g,l⟩ := h
  rw [nhds_prod_eq] at l
  let C := 1 + ‖x‖ + ‖y‖
  refine ⟨C,1/2,by unfold C; positivity,by norm_num,fun ε p₀ => ?_⟩
  have a := l.fst.norm.eventually (gt_mem_nhds (show ‖x‖ < C by unfold C; linarith [norm_nonneg y]))
  have b := l.snd.norm.eventually (gt_mem_nhds (show ‖y‖ < C by unfold C; linarith [norm_nonneg x]))
  have L := detect.continuous_of_finiteDimensional
  have d := (L.continuousAt.tendsto.comp l.fst).norm.eventually
    (gt_mem_nhds (show ‖detect x‖ < ε by rwa [left_value,norm_zero]))
  have e := (L.continuousAt.tendsto.comp l.snd).norm.eventually
    (lt_mem_nhds (show 1/2 < ‖detect y‖ by rw [right_exact,norm_neg,norm_one]; norm_num))
  intro no
  obtain ⟨i,r,s,k,j,w⟩ := (a.and (b.and (d.and (e.and (g.eventually no))))).exists
  exact w ⟨t i,le_of_lt r,le_of_lt s,le_of_lt k,le_of_lt j⟩

theorem independent_names (h : Arrival F p m) {a b : ℂ}
    (r : a • (p:T.L) + b • (m:T.L) = 0) : a = 0 ∧ b = 0 := by
  obtain ⟨σ,t,_,l⟩ := h
  rw [nhds_prod_eq] at l
  have e : a • p + b • m = 0 := Subtype.ext r
  apply independent
  refine tendsto_nhds_unique ((l.fst.const_smul a).add (l.snd.const_smul b)) ?_
  refine tendsto_const_nhds.congr fun i => ?_
  change 0 = a • t i • (F.J 6 (σ i)) p + b • t i • (F.J 6 (σ i)) m
  rw [smul_comm a,smul_comm b,← smul_add,← map_smul,← map_smul,← map_add,e,map_zero,smul_zero]

end ChiralAlignment

#print axioms ChiralAlignment.test_arrival
#print axioms ChiralAlignment.independent_names
