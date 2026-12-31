import ActualPrePointCanonicalPoints432
import Mathlib.Data.List.OfFn

/-! All physical normalized profiles, not a preferred delta
sequence. Their product has nonnegative mass one, and support
inside the product ball. This is the canonical all-profile read
used by the exact target pointsOf W. -/
namespace TargetReconstruction.Reconstruction.ActualSelected.PrePoint
open Paper Complex MeasureTheory Filter Metric
open scoped Topology SchwartzMap BigOperators
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem actualProfileProduct {k : ℕ} (r : ℝ) (hr : 0<r)
    (x : Fin k→Space) (η : Fin k→Test) (hη : ∀ i,ProfileAt r (x i) (η i)) :
    ∃ ρ : (Fin k→Space)→ℝ,Integrable ρ ∧
      (∀ y,0≤ρ y) ∧ (∫ y,ρ y)=1 ∧
      (∀ y,(∏ i,η i (y i))=(ρ y:ℂ)) ∧
      tsupport ρ⊆Metric.closedBall x r := by
  let f (i : Fin k) (y : Space) := (η i y).re
  have hf (i : Fin k) (y : Space) : η i y=(f i y:ℂ) := by
    obtain ⟨t,ht,he⟩ := (hη i).2.1 y
    simp [f,he]
  have hp (i : Fin k) (y : Space) : 0≤f i y := by
    obtain ⟨t,ht,he⟩ := (hη i).2.1 y
    simpa [f,he] using ht
  have hs (i : Fin k) : tsupport (f i)⊆Metric.closedBall (x i) r := by
    apply Set.Subset.trans _ (hη i).1
    apply closure_mono
    intro y hy
    change f i y≠0 at hy
    change η i y≠0
    rw [hf]
    exact_mod_cast hy
  have hi (i : Fin k) : Integrable (f i) :=
    (Complex.continuous_re.comp (η i).continuous).integrable_of_hasCompactSupport
      ((isCompact_closedBall (x i) r).of_isClosed_subset isClosed_closure (hs i))
  have hi1 (i : Fin k) : (∫ y,f i y)=1 := by
    have hc : Integrable (⇑(η i)) := (η i).continuous.integrable_of_hasCompactSupport
      ((isCompact_closedBall (x i) r).of_isClosed_subset isClosed_closure (hη i).1)
    change (∫ y,Complex.reCLM (η i y))=1
    rw [Complex.reCLM.integral_comp_comm hc,(hη i).2.2]
    rfl
  let ρ (y : Fin k→Space) := ∏ i,f i (y i)
  refine ⟨ρ,Integrable.fintype_prod hi,?_,?_,?_,?_⟩
  · intro y
    exact Finset.prod_nonneg fun i _=>hp i _
  · dsimp only [ρ]
    rw [integral_fintype_prod_volume_eq_prod]
    simp [hi1]
  · intro y
    simp only [hf,ρ]
    push_cast
    rfl
  · apply closure_minimal _ Metric.isClosed_closedBall
    intro y hy
    apply (dist_pi_le_iff hr.le).2
    intro i
    have hne := (Finset.prod_ne_zero_iff.mp hy) i (Finset.mem_univ i)
    exact hs i (subset_closure hne)

omit [AddCommGroup V] [Module ℂ V] in
theorem actualCompactPointEstimate
    (W : Word V→ℂ) {k : ℕ} (x : Fin k→Space) (v : Fin k→V)
    (G : (Fin k→Space)→ℂ) (r ε : ℝ) (hr : 0<r) (_he : 0≤ε)
    (η : Fin k→Test) (hη : ∀ i,ProfileAt r (x i) (η i))
    (close : ∀ y∈Metric.closedBall x r,‖G y-G x‖≤ε)
    (read : ∀ ρ : (Fin k→Space)→ℝ,
      (∀ y,(∏ i,η i (y i))=(ρ y:ℂ)) →
      tsupport ρ⊆Metric.closedBall x r →
      Integrable (fun y=>ρ y • G y) ∧
        W (List.ofFn fun i=>(v i,η i))=∫ y,ρ y • G y) :
    ‖W (List.ofFn fun i=>(v i,η i))-G x‖≤ε := by
  obtain ⟨ρ,hρ,hpos,hint,hfactor,hsupp⟩ := actualProfileProduct r hr x η hη
  obtain ⟨hI,hW⟩ := read ρ hfactor hsupp
  let F (y : Fin k→Space) := ρ y • (G y-G x)
  have hF : Integrable F :=
    (hI.sub (hρ.smul_const (G x))).congr (Filter.Eventually.of_forall fun y => by
      simp [F,smul_sub])
  have hval : (∫ y,F y)=W (List.ofFn fun i=>(v i,η i))-G x := by
    simp only [F,smul_sub]
    rw [integral_sub hI (hρ.smul_const _),integral_smul_const,hint,one_smul,←hW]
  have hnorm (y : Fin k→Space) : ‖F y‖≤ε*ρ y := by
    dsimp only [F]
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hpos y),mul_comm ε]
    by_cases hy : y∈tsupport ρ
    · exact mul_le_mul_of_nonneg_left (close y (hsupp hy)) (hpos y)
    · have hz : ρ y=0 := by
        by_contra hne
        exact hy (subset_closure hne)
      simp [hz]
  rw [←hval]
  calc
    _ ≤ ∫ y,‖F y‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y,ε*ρ y := integral_mono hF.norm (hρ.const_mul ε) hnorm
    _ = ε := by rw [integral_const_mul,hint,mul_one]

omit [AddCommGroup V] [Module ℂ V] in
/-- At a distinct tuple the actual profiles with disjoint
closed-ball supports form a legal physical word. -/
theorem actualProfileWordDisjoined {k : ℕ} (r : ℝ)
    (x : Fin k→Space) (v : Fin k→V) (η : Fin k→Test)
    (hη : ∀ i,ProfileAt r (x i) (η i))
    (sep : ∀ i j,i≠j → r+r<dist (x i) (x j)) :
    Disjoined (List.ofFn fun i=>(v i,η i)) := by
  refine ⟨?_,?_⟩
  · intro e he
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp he
    exact (isCompact_closedBall (x i) r).of_isClosed_subset isClosed_closure (hη i).1
  · rw [List.pairwise_ofFn]
    intro i j hij
    exact (closedBall_disjoint_closedBall (sep i j hij.ne)).mono (hη i).1 (hη j).1

/-- Exact all-profile canonical limit from actual local continuity
and the actual all-disjoined compact product read. The finite
positive radius ensures every profile word is legal. -/
theorem actualPointValueFromRead (W : Word V→ℂ) (G : Points V)
    {k : ℕ} (x : Fin k→Space) (v : Fin k→V) (hx : Function.Injective x)
    (hcontinuous : ContinuousAt (fun y=>G k y v) x)
    (read : ∀ η : Fin k→Test,Disjoined (List.ofFn fun i=>(v i,η i))→
      Integrable (fun y : Fin k→Space=>(∏ i,η i (y i))*G k y v) ∧
      W (List.ofFn fun i=>(v i,η i))=∫ y : Fin k→Space,(∏ i,η i (y i))*G k y v) :
    IsPointValue W x v (G k x v) := by
  classical
  intro ε hε
  have hs : {y : Fin k→Space | ‖G k y v-G k x v‖<ε}∈𝓝 x := by
    change ∀ᶠ y in 𝓝 x, ‖G k y v-G k x v‖<ε
    simpa only [dist_eq_norm] using Metric.tendsto_nhds.mp hcontinuous.tendsto ε hε
  obtain ⟨s,hspos,hsub⟩ := Metric.mem_nhds_iff.mp hs
  let pairs := (Finset.univ : Finset (Fin k×Fin k)).filter fun p=>p.1≠p.2
  let D := insert (1:ℝ) (pairs.image fun p=>dist (x p.1) (x p.2))
  have hD : D.Nonempty := ⟨1,Finset.mem_insert_self _ _⟩
  let d := D.min' hD
  have hd : 0<d := by
    dsimp only [d]
    rcases Finset.mem_insert.mp (D.min'_mem hD) with he|he
    · rw [he]; norm_num
    · obtain ⟨p,hp,hpd⟩ := Finset.mem_image.mp he
      rw [←hpd]
      exact dist_pos.mpr (fun he=>(Finset.mem_filter.mp hp).2 (hx he))
  let r := min (s/2) (d/4)
  have hr : 0<r := lt_min (by positivity) (by positivity)
  refine ⟨r,hr,?_⟩
  intro η hη
  have hsep (i j : Fin k) (hij : i≠j) : r+r<dist (x i) (x j) := by
    have hD' : dist (x i) (x j)∈D := Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨(i,j),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij⟩,rfl⟩)
    have hl := D.min'_le _ hD'
    have hh : r≤d/4 := min_le_right _ _
    linarith
  have hword := actualProfileWordDisjoined r x v η hη hsep
  obtain ⟨hi,hread⟩ := read η hword
  refine actualCompactPointEstimate W x v (fun y=>G k y v) r ε hr hε.le η hη ?_ ?_
  · intro y hy
    have hr' : r ≤ s / 2 := min_le_left _ _
    have hy' : y∈Metric.ball x s := by
      apply Metric.mem_ball.mpr
      linarith [Metric.mem_closedBall.mp hy]
    exact le_of_lt (hsub hy')
  · intro ρ hfactor hsupport
    have heq : (fun y : Fin k→Space=>(∏ i,η i (y i))*G k y v)=
        (fun y=>ρ y • G k y v) := by
      funext y
      rw [hfactor,Complex.real_smul]
    rw [heq] at hi hread
    exact ⟨hi,hread⟩


end
end TargetReconstruction.Reconstruction.ActualSelected.PrePoint
#print axioms TargetReconstruction.Reconstruction.ActualSelected.PrePoint.actualProfileProduct
#print axioms TargetReconstruction.Reconstruction.ActualSelected.PrePoint.actualCompactPointEstimate

#print axioms TargetReconstruction.Reconstruction.ActualSelected.PrePoint.actualProfileWordDisjoined
#print axioms TargetReconstruction.Reconstruction.ActualSelected.PrePoint.actualPointValueFromRead

namespace TargetReconstruction.Reconstruction.ActualSelected.PrePoint
open Paper Complex MeasureTheory Filter Metric
open scoped Topology SchwartzMap BigOperators
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- Merely diagonal choices never affect an actual disjoined
smeared word. This is exact pointwise zero of its profile product
at collisions; no measure-zero workaround or local contact term. -/
theorem actualValueOfDistinctEq (G G' : Points V)
    (eq : ∀ k (y : Fin k→Space),Function.Injective y→G k y=G' k y)
    (w : Word V) (hw : Disjoined w) : value G w=value G' w := by
  unfold value
  apply integral_congr_ae
  filter_upwards [] with y
  by_cases hinj : Function.Injective y
  · rw [eq _ y hinj]
  · have hcoll : ∃ i j : Fin w.length,y i=y j ∧ i≠j := by
      unfold Function.Injective at hinj
      push Not at hinj
      exact hinj
    obtain ⟨i,j,hij,hne⟩ := hcoll
    have hd : Disjoint (tsupport (w.get i).2) (tsupport (w.get j).2) := by
      rcases lt_or_gt_of_ne hne with h|h
      · exact List.pairwise_iff_get.mp hw.2 i j h
      · exact (List.pairwise_iff_get.mp hw.2 j i h).symm
    have hzero : (w.get i).2 (y i)=0 ∨ (w.get j).2 (y j)=0 := by
      by_contra h
      push Not at h
      have hi : y i∈tsupport (w.get i).2 := subset_closure h.1
      have hj : y j∈tsupport (w.get j).2 := subset_closure h.2
      rw [←hij] at hj
      exact Set.disjoint_left.mp hd hi hj
    have hz : (∏ l : Fin w.length, w[l.val].2 (y l))=0 := by
      rcases hzero with h|h
      · exact Finset.prod_eq_zero (Finset.mem_univ i) (by simpa using h)
      · exact Finset.prod_eq_zero (Finset.mem_univ j) (by simpa using h)
    simp [hz]

/-- Canonical point value and literal target smeared read share
the actual G produced from the one selected W. -/
theorem actualCanonicalPointsRead (W : Word V→ℂ) (G : Points V)
    (hG : ∀ k (x : Fin k→Space),Function.Injective x→
      ∀ v,IsPointValue W x v (G k x v))
    (read : ∀ w,Disjoined w→W w=value G w) :
    ∀ w,Disjoined w→W w=value (pointsOf W) w := by
  intro w hw
  rw [read w hw]
  apply actualValueOfDistinctEq _ _ _ w hw
  intro k x hx
  exact (actualPointsOfEq W G hG k x hx).symm

end
end TargetReconstruction.Reconstruction.ActualSelected.PrePoint
#print axioms TargetReconstruction.Reconstruction.ActualSelected.PrePoint.actualValueOfDistinctEq
#print axioms TargetReconstruction.Reconstruction.ActualSelected.PrePoint.actualCanonicalPointsRead
