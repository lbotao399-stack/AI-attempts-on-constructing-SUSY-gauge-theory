import ActualHalfDisjoinedOSCore432
import TargetReconstruction.Periodic.WordNReflect
import TargetReconstruction.Periodic.WordN

/-! The literal broad OS form comes from the SAME outer limit of
the selected periodic normalized W. No Momentum, point values,
rotation group, cone or positive finite massless functional. -/
namespace TargetReconstruction.Reconstruction.ActualSelected.PrePoint
open Paper Complex Filter TargetReconstruction.Periodic
open scoped Topology SchwartzMap ComplexConjugate InnerProductSpace BigOperators
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem actualPastHalfDisjoined {w : Word V} (h : Past w) : HalfDisjoined w := by
  refine ⟨⟨h.1.1, h.1.2.imp ?_⟩,h.2⟩
  intro e f hef
  exact Set.disjoint_left.2 fun x hx hy=>lt_irrefl _ (hef x hx x hy)

/-- Literal canonical physical reflection of every test and label,
with FULL list reversal, using the exact pinned Periodic reflection. -/
def actualHalfReflect (o : Ops V) (w : Word V) : Word V :=
  w.reverse.map fun e=>(o.star e.1,mirrorT 3 e.2)

theorem actualHalfReflectReflected (o : Ops V) (w : Word V) :
    Reflected o w (actualHalfReflect o w) := by
  unfold Reflected actualHalfReflect
  rw [←List.map_reverse,List.reverse_reverse]
  induction w with
  | nil => exact .nil
  | cons e w ih =>
    refine .cons ⟨rfl,fun x=>?_⟩ ih
    simp [flip_eq_mirror,mirrorT_apply,WordN.mirror_inv]

theorem actualHalfReflectCompact {f : Test} (h : HasCompactSupport f) :
    HasCompactSupport (mirrorT 3 f) := by
  have hs : tsupport (mirrorT 3 f) ⊆ (mirror 3) '' tsupport f := by
    intro x hx
    exact ⟨mirror 3 x,WordN.mirror_supp hx,WordN.mirror_inv 3 x⟩
  exact (h.isCompact.image (mirror 3).continuous).of_isClosed_subset
    (isClosed_tsupport _) hs

theorem actualHalfReflectWord (o : Ops V) {w : Word V} (h : HalfDisjoined w) :
    Disjoined (actualHalfReflect o w) ∧
      ∀ e ∈ actualHalfReflect o w,∀ x∈tsupport e.2,0<x 3 := by
  have hcompact : ∀ e ∈ actualHalfReflect o w,HasCompactSupport e.2 := by
    intro e he
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
    exact actualHalfReflectCompact (h.1.1 f (List.mem_reverse.mp hf))
  have hr : w.reverse.Pairwise fun e f=>Disjoint (tsupport e.2) (tsupport f.2) := by
    apply List.pairwise_reverse.mpr
    exact h.1.2.imp fun {_ _} h=>h.symm
  have hp : (actualHalfReflect o w).Pairwise fun e f=>Disjoint (tsupport e.2) (tsupport f.2) := by
    apply List.pairwise_map.mpr
    exact hr.imp fun {_ _} h=>Set.disjoint_left.2 fun x hx hy=>
      Set.disjoint_left.mp h (WordN.mirror_supp hx) (WordN.mirror_supp hy)
  refine ⟨⟨hcompact,hp⟩,?_⟩
  intro e he x hx
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  have ht := h.2 f (List.mem_reverse.mp hf) (mirror 3 x) (WordN.mirror_supp hx)
  rw [mirror_apply,if_pos rfl] at ht
  linarith

theorem actualHalfReflectJoin (o : Ops V) {u w : Word V}
    (hu : HalfDisjoined u) (hw : HalfDisjoined w) :
    Disjoined (actualHalfReflect o u++w) := by
  obtain ⟨hr,ht⟩ := actualHalfReflectWord o hu
  refine ⟨?_,List.pairwise_append.mpr ⟨hr.2,hw.1.2,?_⟩⟩
  · intro e he
    exact (List.mem_append.mp he).elim (hr.1 e) (hw.1.1 e)
  · intro e he f hf
    exact Set.disjoint_left.2 fun x hx hy=>
      (lt_asymm (ht e he x hx) (hw.2 f hf x hy))

/-- Exact donor proof (Words/Law.lean blob 1f68cb76…), kept
public here because the actual broad OS carrier needs it. -/
theorem actualHalfCommonMargin {w : Word V} (h : Disjoined w) :
    ∃ δ > 0, w.Pairwise fun e f =>
      ∀ x ∈ tsupport e.2, ∀ y ∈ tsupport f.2, δ ≤ ‖x-y‖ := by
  have hm : ∀ᶠ δ : ℝ in 𝓝[>] 0, w.Pairwise fun e f =>
      ∀ x ∈ tsupport e.2, ∀ y ∈ tsupport f.2, δ ≤ ‖x-y‖ := by
    simp only [List.pairwise_iff_get,eventually_all]
    intro i j hij
    obtain ⟨r,hr,hsep⟩ := (List.pairwise_iff_get.mp h.2 i j hij).exists_thickenings
      (h.1 _ (List.get_mem w i)).isCompact (isClosed_tsupport _)
    filter_upwards [Ioo_mem_nhdsGT hr] with δ hδ x hx y hy
    rw [←dist_eq_norm]
    exact hδ.2.le.trans (le_of_not_gt fun hxy=>
      Set.disjoint_left.mp hsep (Metric.self_subset_thickening hr _ hx)
        (Metric.mem_thickening_iff.mpr ⟨y,hy,hxy⟩))
  exact ((eventually_mem_nhdsWithin : ∀ᶠ δ : ℝ in 𝓝[>] 0,δ∈Set.Ioi 0).and hm).exists

theorem actualHalfEventuallySeparate {d : ℕ→ℝ}
    (hd : Tendsto d atTop atTop) {w : Word V} (h : HalfDisjoined w) :
    ∀ᶠ i in atTop,Separate (d i) w ∧
      ∀ e∈w,∀ x∈tsupport e.2,-(d i/2)<x 3 ∧ x 3<0 := by
  obtain ⟨δ,hδ,hs⟩ := actualHalfCommonMargin h.1
  have hi : ∀ᶠ i in atTop,∀ e∈w,∀ x∈tsupport e.2,∀ μ,|x μ|≤d i/2-δ := by
    refine (eventually_all_finite w.finite_toSet).mpr fun e he=>?_
    obtain ⟨C,hC⟩ := (h.1.1 e he).isCompact.isBounded.exists_norm_le
    filter_upwards [hd.eventually (eventually_ge_atTop (2*(C+δ)))] with i hi x hx μ
    rw [←Real.norm_eq_abs]
    exact (PiLp.norm_apply_le x μ).trans ((hC x hx).trans (by linarith))
  filter_upwards [hi] with i hb
  refine ⟨WordN.sep hδ ⟨hb,hs⟩,?_⟩
  intro e he x hx
  exact ⟨by have hv := abs_le.mp (hb e he x hx 3); linarith,h.2 e he x hx⟩

/-- Actual finite-period real PSD passes to the SAME outer
disjoined-word limit. Both diagonal imaginary part and real
positivity are preserved; no point-smoothness invoked. -/
theorem actualHalfOuterRay
    (o : Ops V) (d : ℕ→ℝ) (S : ℕ→Word V→ℂ) (W : Word V→ℂ)
    (p : PeriodicLaws o d S)
    (lim : ∀ w,Disjoined w→Tendsto (fun i=>S i w) atTop (𝓝 (W w)))
    (n : ℕ) (c : Fin n→ℂ) (w : Fin n→Word V)
    (hw : ∀ k,HalfDisjoined (w k)) :
    0 ≤ (∑ k,∑ l,conj (c k)*c l*W (actualHalfReflect o (w k)++w l)).re ∧
      (∑ k,∑ l,conj (c k)*c l*W (actualHalfReflect o (w k)++w l)).im=0 := by
  let Q (i : ℕ) := ∑ k,∑ l,conj (c k)*c l*S i (actualHalfReflect o (w k)++w l)
  let Q∞ := ∑ k,∑ l,conj (c k)*c l*W (actualHalfReflect o (w k)++w l)
  have hlim : Tendsto Q atTop (𝓝 Q∞) := by
    exact tendsto_finsetSum _ fun k _=>tendsto_finsetSum _ fun l _=>
      (lim _ (actualHalfReflectJoin o (hw k) (hw l))).const_mul _
  have hsep : ∀ᶠ i in atTop,∀ k,Separate (d i) (w k) ∧
      ∀ e∈w k,∀ x∈tsupport e.2,-(d i/2)<x 3 ∧ x 3<0 :=
    eventually_all.mpr fun k=>actualHalfEventuallySeparate p.periods (hw k)
  have hray : ∀ᶠ i in atTop,0≤(Q i).re ∧ (Q i).im=0 := by
    filter_upwards [hsep] with i hi
    obtain ⟨r,hr,he⟩ := p.positive i n c w
      (fun k=>actualHalfReflect o (w k)) hi (fun k=>actualHalfReflectReflected o (w k))
    change Q i=(r:ℂ) at he
    rw [he]
    simpa using hr
  have hre := (Complex.continuous_re.tendsto _).comp hlim
  have him := (Complex.continuous_im.tendsto _).comp hlim
  exact ⟨le_of_tendsto hre (hray.mono fun _ h=>h.1),
    tendsto_nhds_unique_of_eventuallyEq him tendsto_const_nhds (hray.mono fun _ h=>h.2)⟩

/-- Hermitian reflection without assuming it: evaluate the literal
real-ray on one word and the two pairs of coefficients (1,1),(1,i). -/
theorem actualHalfOuterHermitian
    (o : Ops V) (d : ℕ→ℝ) (S : ℕ→Word V→ℂ) (W : Word V→ℂ)
    (p : PeriodicLaws o d S)
    (lim : ∀ w,Disjoined w→Tendsto (fun i=>S i w) atTop (𝓝 (W w)))
    (u v : Word V) (hu : HalfDisjoined u) (hv : HalfDisjoined v) :
    conj (W (actualHalfReflect o v++u))=W (actualHalfReflect o u++v) := by
  have du : (W (actualHalfReflect o u++u)).im=0 := by
    simpa using (actualHalfOuterRay o d S W p lim 1 (fun _=>1) (fun _=>u) (fun _=>hu)).2
  have dv : (W (actualHalfReflect o v++v)).im=0 := by
    simpa using (actualHalfOuterRay o d S W p lim 1 (fun _=>1) (fun _=>v) (fun _=>hv)).2
  have hw : ∀ k : Fin 2,HalfDisjoined (![u,v] k) := by
    intro k; fin_cases k <;> simp [hu,hv]
  have h1 := (actualHalfOuterRay o d S W p lim 2 ![(1:ℂ),1] ![u,v] hw).2
  have hI := (actualHalfOuterRay o d S W p lim 2 ![(1:ℂ),Complex.I] ![u,v] hw).2
  simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,
    map_one,one_mul,Complex.conj_I,neg_mul,Complex.I_mul_I,neg_neg,
    Complex.add_im,Complex.neg_im,Complex.mul_im,Complex.I_re,Complex.I_im,
    zero_mul,one_mul,mul_zero,mul_one,zero_add,add_zero,du,dv] at h1 hI
  apply Complex.ext
  · simp only [Complex.conj_re]
    linarith
  · simp only [Complex.conj_im]
    linarith

/-- The outer actual selected periodic functional directly produces
the broad completed OS Hilbert carrier without any point antecedent. -/
theorem actualHalfCompletionFromPeriods
    (o : Ops V) (d : ℕ→ℝ) (S : ℕ→Word V→ℂ) (W : Word V→ℂ)
    (p : PeriodicLaws o d S)
    (lim : ∀ w,Disjoined w→Tendsto (fun i=>S i w) atTop (𝓝 (W w))) :
    ∃ (H : Type) (ng : NormedAddCommGroup H),
      letI : NormedAddCommGroup H := ng
      ∃ (ip : InnerProductSpace ℂ H),
        letI : InnerProductSpace ℂ H := ip
        ∃ (_ : CompleteSpace H) (read : (HalfDisjoinedWord (V:=V)→₀ℂ)→ₗ[ℂ] H),
          DenseRange read ∧
          (∀ u v : HalfDisjoinedWord (V:=V),⟪read (.single u 1),read (.single v 1)⟫_ℂ=
            W (actualHalfReflect o u.val++v.val)) ∧
          (∀ x y,⟪read x,read y⟫_ℂ=actualHalfPair W (actualHalfReflect o) x y) := by
  exact actualSelectedHalfDisjoinedCompletion W (actualHalfReflect o)
    (actualHalfOuterHermitian o d S W p lim)
    (fun n c w hw=>(actualHalfOuterRay o d S W p lim n c w hw).1)

end
end TargetReconstruction.Reconstruction.ActualSelected.PrePoint
#print axioms TargetReconstruction.Reconstruction.ActualSelected.PrePoint.actualPastHalfDisjoined
#print axioms TargetReconstruction.Reconstruction.ActualSelected.PrePoint.actualHalfOuterRay

#print axioms TargetReconstruction.Reconstruction.ActualSelected.PrePoint.actualHalfCompletionFromPeriods
