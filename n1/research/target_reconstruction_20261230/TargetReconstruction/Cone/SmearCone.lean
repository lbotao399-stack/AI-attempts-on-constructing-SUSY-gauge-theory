import TargetReconstruction.Cone.SmearConeIntegral
import TargetReconstruction.Cone.Steps

namespace TargetReconstruction.Cone
open Complex MeasureTheory Filter Paper
open scoped Topology ContDiff ComplexConjugate
noncomputable section

namespace Smearing
open PointLimit
variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V} {k l : ℕ}


variable {a : Letters V k} {b : Letters V l}

theorem reverse_fn {α : Type} (f : Fin k → α) :
    (List.ofFn f).reverse = List.ofFn (fun i => f i.rev) := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp only [List.getElem_reverse,List.getElem_ofFn]
  congr 1
  apply Fin.ext
  simp [Fin.val_rev]; omega

def labels (o : Ops V) (a : Letters V k) (b : Letters V l) : Fin (k+l) → V :=
  Fin.append (fun i => o.star (a i.rev).1) (fun i => (b i).1)

theorem expand (o : Ops V) (a : Letters V k) (b : Letters V l) (x : Config k) (y : Config l) (u : Space) :
    refl o (point a x) ++ shift u (point b y) =
      List.ofFn (fun i => (labels o a b i, joint x y u i)) := by
  simp only [refl,shift,point,List.map_ofFn,reverse_fn,← List.ofFn_fin_append,List.ofFn_inj]
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [labels,joint]

theorem kernel_eq (o : Ops V) (G : Points V) (a : Letters V k) (b : Letters V l)
    (x : Config k) (y : Config l) (u : Space) :
    corr G (refl o (point a x) ++ shift u (point b y)) = G (k+l) (joint x y u) (labels o a b) := by
  rw [expand,corr_fn]

theorem injective (ha : TargetReconstruction.Past (List.ofFn a)) (hb : TargetReconstruction.Past (List.ofFn b))
    {x : Config k} {y : Config l} (hx : x ∈ box a) (hy : y ∈ box b) (o : Ops V) :
    Function.Injective (joint x y 0) := by
  have h := ready_append (o := o) (ready ha hx) (ready hb hy)
  rw [← show shift 0 (point b y) = point b y by simp [shift],expand] at h
  simpa only [Apart,places,List.map_ofFn,List.nodup_ofFn,Function.comp_def] using h

theorem append_integral (F : Config (k + l) → ℂ) :
    (∫ x, F x) = ∫ p : Config k × Config l, F (Fin.append p.1 p.2) := by
  have h := volume_preserving_arrowCongr' (finSumFinEquiv (m := k) (n := l))
    (MeasurableEquiv.refl Space) (MeasurePreserving.id volume)
  have g := volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin k ⊕ Fin l => Space)
  rw [← h.integral_comp', ← g.integral_comp']
  refine integral_congr_ae (Eventually.of_forall fun p => congrArg F ?_)
  funext i
  change (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin k ⊕ Fin l => Space)).symm p
    (finSumFinEquiv.symm i) = _
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [finSumFinEquiv_symm_apply_castAdd, Fin.append_left]
    rfl
  · rw [finSumFinEquiv_symm_apply_natAdd, Fin.append_right]
    rfl

theorem joint_integral (F : Config (k + l) → ℂ) (u : Space) :
    (∫ x, F x) = ∫ p : Config k × Config l, F (joint p.1 p.2 u) := by
  let e := mirror.toHomeomorph.toMeasurableEquiv
  let r := MeasurableEquiv.arrowCongr' (Fin.revPerm (n := k)) e
  have h : MeasurePreserving (r.prodCongr (MeasurableEquiv.addRight (fun _ : Fin l => u))) :=
    (volume_preserving_arrowCongr' Fin.revPerm e mirror.measurePreserving).prod (measurePreserving_add_right volume _)
  rw [append_integral, ← h.integral_comp']
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  change F (Fin.append (fun i => mirror (p.1 i.rev)) (fun i => p.2 i + u)) = _
  simp only [mirror_eq,joint]

omit [AddCommGroup V] [Module ℂ V] in
theorem indexing (w : Word V) (h : w.length = k) : ∃ a : Letters V k, w = List.ofFn a := by
  subst k
  exact ⟨_,(List.ofFn_get _).symm⟩

/-- Translate and reflect the integration variables, leaving the support boxes fixed. -/
theorem pair_value (G : Points V) {w z : Word V} {u : Space}
    (hw : Reflected o (List.ofFn a) w) (hz : Moved u (List.ofFn b) z) :
    value G (w ++ z) =
      ∫ p in box a ×ˢ box b, conj (weight a p.1) * weight b p.2 *
        corr G (refl o (point a p.1) ++ shift u (point b p.2)) := by
  obtain ⟨a',rfl⟩ := indexing w (k := k) (by simpa using (List.forall₂_iff_get.mp hw).1.symm)
  obtain ⟨b',rfl⟩ := indexing z (k := l) (by simpa using (List.forall₂_iff_get.mp hz).1.symm)
  have ha (i : Fin k) : (a' i).1 = o.star (a i.rev).1 ∧
      ∀ x, (a' i).2 (flip x) = conj ((a i.rev).2 x) := by
    unfold Reflected at hw
    rw [reverse_fn] at hw
    have e := (List.forall₂_iff_get.mp hw).2 i.rev.val (by simpa only [List.length_ofFn] using i.rev.isLt) (by simpa only [List.length_ofFn] using i.rev.isLt)
    simp only [List.get_eq_getElem,List.getElem_ofFn] at e
    change (a' i.rev.rev).1 = o.star (a i.rev).1 ∧ ∀ x, (a' i.rev.rev).2 (flip x) = conj ((a i.rev).2 x) at e
    rwa [Fin.rev_rev] at e
  have hb (i : Fin l) : (b' i).1 = (b i).1 ∧ ∀ x, (b' i).2 (x+u) = (b i).2 x := by
    have e := (List.forall₂_iff_get.mp hz).2 i.val (by simp) (by simp)
    simpa only [List.get_eq_getElem,List.getElem_ofFn] using e
  have e : (fun i => (Fin.append a' b' i).1) = labels o a b := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa [labels] using (ha j).1
    · simpa [labels] using (hb j).1
  rw [← List.ofFn_fin_append,value_fn,joint_integral _ u,e,
    setIntegral_eq_integral_of_forall_compl_eq_zero]
  · refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    dsimp only
    rw [kernel_eq, Fin.prod_univ_add]
    simp only [joint,Fin.append_left,Fin.append_right,(ha _).2,(hb _).2,
      weight,map_prod]
    rw [← Equiv.prod_comp Fin.revPerm (fun i => conj ((a i).2 (p.1 i)))]
    rfl
  · intro p hp
    by_cases h : p.1 ∈ box a
    · simp [weight_zero (show p.2 ∉ box b from fun e => hp ⟨h,e⟩)]
    · simp [weight_zero h]

def integrand (o : Ops V) (G : Points V) (a : Letters V k) (b : Letters V l) (μ : Fin 4)
    (t : ℝ) (p : Config k × Config l) : ℂ :=
  conj (weight a p.1) * weight b p.2 *
    corr G (refl o (point a p.1) ++ shift (t • axis μ) (point b p.2))

omit [AddCommGroup V] [Module ℂ V] in
theorem smooth_weight (a : Letters V k) : ContDiff ℝ 2 (weight a) := by
  apply contDiff_prod (f := fun i (x : Config k) => (a i).2 (x i))
  intro i _
  exact ((a i).2.smooth 2).comp (f := fun x : Config k => x i) (by fun_prop)

theorem smooth (h : RightAngles o G) (ha : TargetReconstruction.Past (List.ofFn a))
    (hb : TargetReconstruction.Past (List.ofFn b)) (μ : Fin 4) (p : Config k × Config l)
    (hp : p ∈ box a ×ˢ box b) :
    ContDiffAt ℝ 2 (Function.uncurry (integrand o G a b μ)) (0,p) := by
  let g := fun q : ℝ × Config k × Config l => joint q.2.1 q.2.2 (q.1 • axis μ)
  have cg : ContDiff ℝ 2 g := by
    apply contDiff_pi.mpr
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
      simp only [g,joint,Fin.append_left,Fin.append_right,flip] <;> fun_prop
  have inj : Function.Injective (g (0,p)) := by
    simpa only [g,zero_smul] using injective ha hb hp.1 hp.2 o
  have hg := (h.smooth _ (labels o a b)).contDiffAt ((inj_open _).mem_nhds inj)
  change ContDiffAt ℝ 2 (fun q : ℝ × Config k × Config l => integrand o G a b μ q.1 q.2) (0,p)
  simp only [integrand,kernel_eq]
  apply ContDiffAt.mul
  · apply ContDiffAt.mul
    · exact Complex.conjCLE.contDiff.contDiffAt.comp _
        ((smooth_weight a).comp (f := fun q : ℝ × Config k × Config l => q.2.1) (by fun_prop)).contDiffAt
    · exact ((smooth_weight b).comp (f := fun q : ℝ × Config k × Config l => q.2.2) (by fun_prop)).contDiffAt
  · exact (hg.of_le (m := 2) (by exact WithTop.coe_le_coe.mpr (le_top (a := (2:ENat))))).comp _ cg.contDiffAt

theorem outside {μ : Fin 4} {p : Config k × Config l} (hp : p ∉ box a ×ˢ box b) :
    (fun t => integrand o G a b μ t p) = 0 := by
  funext t
  by_cases h : p.1 ∈ box a
  · simp [integrand,weight_zero (show p.2 ∉ box b from fun e => hp ⟨h,e⟩)]
  · simp [integrand,weight_zero h]

abbrev Samples (a : Letters V k) (m : ℕ) := ↥(sample (box a) m).range

def cell (a : Letters V k) (m : ℕ) (x : Config k) :=
  massOf (volume.restrict (box a)) (sample (box a) m) x

def discrete (o : Ops V) (G : Points V) (a : Letters V k) (b : Letters V l) (μ : Fin 4)
    (m : ℕ) (t : ℝ) : ℂ :=
  ∑ x : Samples a m, ∑ y : Samples b m,
    cell a m x * cell b m y * integrand o G a b μ t (x,y)

theorem twice_at {f : ℝ → ℂ} (h : ContDiffAt ℝ 2 f 0) :
    Twice f (iteratedDeriv 2 f 0) := by
  refine ⟨deriv f, ?_, ?_⟩
  · filter_upwards [h.eventually (by simp)] with t ht
    exact (ht.differentiableAt (by simp)).hasDerivAt
  · rw [iteratedDeriv_succ,iteratedDeriv_one]
    exact ((h.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)).hasDerivAt

def second (o : Ops V) (G : Points V) (a : Letters V k) (b : Letters V l) (μ : Fin 4)
    (p : Config k × Config l) := iteratedDeriv 2 (fun t => integrand o G a b μ t p) 0

def finiteSecond (o : Ops V) (G : Points V) (a : Letters V k) (b : Letters V l) (μ : Fin 4) (m : ℕ) :=
  ∑ x : Samples a m, ∑ y : Samples b m, cell a m x * cell b m y * second o G a b μ (x,y)

def integrated (o : Ops V) (G : Points V) (a : Letters V k) (b : Letters V l) (μ : Fin 4) :=
  ∫ p in box a ×ˢ box b, second o G a b μ p

theorem discrete_twice (h : RightAngles o G) (ha : TargetReconstruction.Past (List.ofFn a))
    (hb : TargetReconstruction.Past (List.ofFn b)) (μ : Fin 4) (m : ℕ) :
    Twice (discrete o G a b μ m) (finiteSecond o G a b μ m) := by
  unfold discrete finiteSecond
  refine twice_sum fun x => twice_sum fun y => twice_mul (twice_at ?_) _
  by_cases hp : (x.val,y.val) ∈ box a ×ˢ box b
  · exact slice (n := 2) (smooth h ha hb μ _ hp)
  · rw [outside hp]
    exact contDiffAt_const

theorem value_twice (h : RightAngles o G) (ha : TargetReconstruction.Past (List.ofFn a))
    (hb : TargetReconstruction.Past (List.ofFn b)) (μ : Fin 4) {w : Word V} {z : Space → Word V}
    (hw : Reflected o (List.ofFn a) w) (hz : ∀ u, Moved u (List.ofFn b) (z u)) :
    Twice (fun t : ℝ => value G (w ++ z (t • axis μ))) (integrated o G a b μ) := by
  simp_rw [fun u => pair_value G hw (hz u)]
  exact (twice_integral ((compact ha).prod (compact hb)) (smooth h ha hb μ)).1

theorem pair_limit (h : RightAngles o G) (ha : TargetReconstruction.Past (List.ofFn a))
    (hb : TargetReconstruction.Past (List.ofFn b)) (μ : Fin 4) :
    Tendsto (finiteSecond o G a b μ) atTop (𝓝 (integrated o G a b μ)) := by
  have hc : ContinuousOn (second o G a b μ) (box a ×ˢ box b) :=
    (twice_integral (ν := volume) ((compact ha).prod (compact hb)) (smooth h ha hb μ)).2
  exact quadrature volume volume (compact ha) (compact hb) hc

theorem cone_finite (h : ConeOn o G Set.univ) {ι : Type} [Fintype ι]
    (c : ι → ℂ) (u : ι → PWord V) (hu : ∀ i, Ready (u i)) :
    0 ≤ (∑ μ, iteratedDeriv 2 (fun t : ℝ => ∑ i, ∑ j, conj (c i) * c j *
      corr G (refl o (u i) ++ shift (t • axis μ) (u j))) 0).re := by
  let e := (Fintype.equivFin ι).symm
  have H := h _ (fun i => c (e i)) (fun i => u (e i)) (fun i => ⟨hu _,trivial⟩)
  simp_rw [← e.sum_comp]
  exact H

-- Samples outside a support box have zero weight. The empty word is ready there too.
open Classical in
def chosen (a : Letters V k) (x : Config k) : PWord V :=
  if x ∈ box a then point a x else []

omit [AddCommGroup V] [Module ℂ V] in
theorem chosen_ready (ha : TargetReconstruction.Past (List.ofFn a)) (x : Config k) :
    Ready (chosen a x) := by
  unfold chosen
  split
  · exact ready ha ‹_›
  · simp [Ready,Apart,places]

def coeff (a : Letters V k) (m : ℕ) (c : ℂ) (x : Config k) := c * cell a m x * weight a x

theorem discrete_entry (o : Ops V) (G : Points V) (a : Letters V k) (b : Letters V l)
    (m : ℕ) (c d : ℂ) (x : Config k) (y : Config l) (μ : Fin 4) (t : ℝ) :
    conj (coeff a m c x) * coeff b m d y *
      corr G (refl o (chosen a x) ++ shift (t • axis μ) (chosen b y)) =
    conj c * d * (cell a m x * cell b m y * integrand o G a b μ t (x,y)) := by
  by_cases hx : x ∈ box a
  · by_cases hy : y ∈ box b
    · simp only [chosen,if_pos hx,if_pos hy,coeff,integrand,map_mul,cell,massOf,conj_ofReal]
      ring
    · simp [coeff,integrand,weight_zero hy]
  · simp [coeff,integrand,weight_zero hx]

variable {n : ℕ} {len : Fin n → ℕ} {A : (i : Fin n) → Letters V (len i)}

def sumD (o : Ops V) (G : Points V) (c : Fin n → ℂ) (A : (i : Fin n) → Letters V (len i))
    (m : ℕ) (μ : Fin 4) (t : ℝ) :=
  ∑ i, ∑ j, conj (c i) * c j * discrete o G (A i) (A j) μ m t

theorem discrete_pos (h : ConeOn o G Set.univ) (c : Fin n → ℂ)
    (ha : ∀ i, TargetReconstruction.Past (List.ofFn (A i))) (m : ℕ) :
    0 ≤ (∑ μ, iteratedDeriv 2 (sumD o G c A m μ) 0).re := by
  let I := Σ i : Fin n, Samples (A i) m
  let d := fun x : I => coeff (A x.1) m (c x.1) x.2
  let w := fun x : I => chosen (A x.1) x.2
  have e (μ : Fin 4) : sumD o G c A m μ = fun t : ℝ =>
      ∑ x : I, ∑ y : I, conj (d x) * d y * corr G (refl o (w x) ++ shift (t • axis μ) (w y)) := by
    funext t
    simp only [sumD,I,Fintype.sum_sigma,d,w,discrete_entry,discrete,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  simp_rw [e]
  exact cone_finite h d w fun x => chosen_ready (ha x.1) _

theorem converge (h : RightAngles o G) (c : Fin n → ℂ)
    (ha : ∀ i, TargetReconstruction.Past (List.ofFn (A i))) (w' : Fin n → Word V) (z : Space → Fin n → Word V)
    (hw : ∀ i, Reflected o (List.ofFn (A i)) (w' i))
    (hz : ∀ u i, Moved u (List.ofFn (A i)) (z u i)) (μ : Fin 4) :
    Tendsto (fun m => iteratedDeriv 2 (sumD o G c A m μ) 0) atTop
      (𝓝 (iteratedDeriv 2 (fun t : ℝ => form G c c w' (z (t • axis μ))) 0)) := by
  have e (m : ℕ) : iteratedDeriv 2 (sumD o G c A m μ) 0 =
      ∑ i, ∑ j, conj (c i) * c j * finiteSecond o G (A i) (A j) μ m :=
    (twice_sum fun i => twice_sum fun j =>
      twice_mul (discrete_twice h (ha i) (ha j) μ m) (conj (c i) * c j)).eq
  have e' : iteratedDeriv 2 (fun t : ℝ => form G c c w' (z (t • axis μ))) 0 =
      ∑ i, ∑ j, conj (c i) * c j * integrated o G (A i) (A j) μ :=
    (twice_sum fun i => twice_sum fun j =>
      twice_mul (value_twice h (ha i) (ha j) μ (hw i) (fun u => hz u j)) (conj (c i) * c j)).eq
  simp_rw [e,e']
  exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
    (pair_limit h (ha i) (ha j) μ).const_mul _

end Smearing

open Smearing in
/-- The cone inequality passes from point words to compactly supported smeared words. -/
theorem smearConeNode : SmearConeNode := by
  intro V _ _ o G h hc n c w w' z ha hw hz
  let A := fun i => (w i).get
  have ha' (i) : TargetReconstruction.Past (List.ofFn (A i)) := by simpa [A] using ha i
  have hw' (i) : Reflected o (List.ofFn (A i)) (w' i) := by simpa [A] using hw i
  have hz' (u i) : Moved u (List.ofFn (A i)) (z u i) := by simpa [A] using hz u i
  have hl := tendsto_finsetSum Finset.univ fun μ _ => converge h c ha' w' z hw' hz' μ
  exact ge_of_tendsto (continuous_re.continuousAt.tendsto.comp hl)
    (Eventually.of_forall (discrete_pos hc c ha'))

end
end TargetReconstruction.Cone
