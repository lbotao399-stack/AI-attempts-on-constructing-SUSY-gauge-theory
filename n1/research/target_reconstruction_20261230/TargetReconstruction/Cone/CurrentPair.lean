import TargetReconstruction.Cone.CurrentPrimitive

/-! Reduction of the two-field integral to relative coordinates. -/

namespace TargetReconstruction.Cone.Current
open Complex MeasureTheory Filter Paper Function Metric
open scoped Topology ContDiff Convolution
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
    {d : Fin 4 → V →ₗ[ℂ] V} {J : Fin 4 → V} {D : V →ₗ[ℂ] V}
    {η : ℝ → ℝ} {b φ : Profile} {v u : V} {t T : ℝ}

theorem integral_pt {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (f : Space → X) :
    (∫ p, f p) = ∫ p : Pt, f (pt p.1 p.2) := by
  rw [← (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 4)).symm.integral_comp',
    ← (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) (Fin.last 3)).symm.integral_comp']
  rfl

def slab (f : ℝ → ℝ) (w : Profile) (p : Space) := f (p 3) * w (spatial p)

theorem slab_bump {f : ℝ → ℝ} (hf : Bump f) (hb : Bump b) : Bump (slab f b) := by
  refine ⟨(hf.1.comp (by fun_prop : ContDiff ℝ ∞ fun p : Space => p 3)).mul
    (hb.1.comp spatial_cd), ?_⟩
  refine HasCompactSupport.of_support_subset_isCompact
    ((hf.2.isCompact.prod hb.2.isCompact).image pt_cont) fun p hp =>
      ⟨(p 3,spatial p),?_,pt_space p⟩
  exact ⟨subset_tsupport _ (left_ne_zero_of_mul hp), subset_tsupport _ (right_ne_zero_of_mul hp)⟩

def left (η : ℝ → ℝ) (t T : ℝ) (w : Profile) (a : E) :=
  slab (fun s => profile η t (s-T/2)) (tr a w)
def right (η : ℝ → ℝ) (t T : ℝ) (w : Profile) (a : E) :=
  slab (fun s => profile η t (-(s+T/2))) (tr a w)

theorem translated (hb : Bump b) (a : E) : Bump (tr a b) :=
  ⟨hb.1.comp (by fun_prop), hb.2.comp_homeomorph (Homeomorph.subRight a)⟩

theorem supports (hη : TimeBump η) (ht : 0 < t) (hb : Bump b) (T : ℝ) (a c : E) :
    Bump (left η t T b a) ∧ Bump (right η t T b c) := by
  have h := prof_bump hη ht
  refine ⟨slab_bump ⟨h.1.comp (by fun_prop), h.2.comp_homeomorph (Homeomorph.subRight (T/2))⟩
    (translated hb a), slab_bump ⟨h.1.comp (by fun_prop), ?_⟩ (translated hb c)⟩
  exact (bump_neg h).2.comp_homeomorph (Homeomorph.addRight (T/2))

theorem separate (hη : TimeBump η) (ht : 0 < t) (hT : t ≤ |T|) {a c : E} {x y : Space}
    (hx : left η t T b a x ≠ 0) (hy : right η t T b c y ≠ 0) : t/2 < |x 3 - y 3| := by
  have p := abs_lt.mp (prof_small hη ht (show profile η t (x 3-T/2) ≠ 0 from left_ne_zero_of_mul hx))
  have q := abs_lt.mp (prof_small hη ht (show profile η t (-(y 3+T/2)) ≠ 0 from left_ne_zero_of_mul hy))
  rcases le_abs.mp hT with h|h <;> exact lt_abs.mpr (by first | left; linarith | right; linarith)

def two (G : Points V) (v u : V) (x y : Space) := G 2 ![x,y] ![v,u]

theorem two_inj {x y : Space} (he : x ≠ y) : Injective ![x,y] := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [he,Ne.symm he]

theorem two_diff (H : RightAngles o G) (v u : V) {x y : Space} (he : x ≠ y) :
    two G v u x y = two G v u (x-y) 0 := by
  have trn := H.translation _ (-y) _ ![v,u] (two_inj he)
  have e : (fun j => ![x,y] j + -y) = ![x-y,0] := by
    funext i; fin_cases i <;> simp [sub_eq_add_neg]
  rw [e] at trn
  exact trn.symm

theorem two_pt (G : Points V) (v u : V) (s : ℝ) (x : E) :
    two G v u (pt s x) 0 = field G v u s x := by
  unfold two field
  have eq {A : Type} (a b : A) : ![a,b] = (Fin.cons a (fun _ : Fin 1 => b) : Fin 2 → A) := by
    funext i; fin_cases i <;> rfl
  rw [eq,eq v]
  rfl

def pair (G : Points V) (v u : V) (f g : Space → ℝ) :=
  ∫ p : Space × Space, (f p.1 * g p.2) • two G v u p.1 p.2

theorem fcorr_pair (G : Points V) (v u : V) (f g : Space → ℝ) :
    fcorr G [(v,fun x => (f x : ℂ)),(u,fun x => (g x : ℂ))] = pair G v u f g := by
  let w : FWord V := [(v,fun x => (f x : ℂ)),(u,fun x => (g x : ℂ))]
  have e : (fun i : Fin 2 => (w.get i).1) = ![v,u] := by funext i; fin_cases i <;> rfl
  have h : (fun i : Fin 2 => (w.get i).2) = ![fun x => (f x : ℂ),fun x => (g x : ℂ)] := by
    funext i; fin_cases i <;> rfl
  change (∫ p : Fin 2 → Space, (∏ i : Fin 2, (w.get i).2 (p i)) *
    G 2 p (fun i => (w.get i).1)) = _
  rw [e]
  simp_rw [show ∀ i : Fin 2, (w.get i).2 = _ from fun i => congrFun h i]
  rw [← (volume_preserving_finTwoArrow Space).symm.integral_comp']
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.real_smul, ofReal_mul]
  rfl

theorem shear (f : Space × Space → ℂ) :
    (∫ p, f p) = ∫ p : Space × Space, f (p.1 + p.2, p.2) := by
  have inj' : Injective (fun p : Space × Space => (p.1+p.2,p.2)) := by
    rintro ⟨x,y⟩ ⟨x',y'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h,rfl⟩ := h
    simp [add_right_cancel h]
  have m := measurePreserving_add_prod (volume : Measure Space) volume
  exact (m.integral_comp (m.measurable.measurableEmbedding inj') f).symm

theorem relative (H : RightAngles o G) (v u : V) {f g : Space → ℝ} (hf : Bump f) (hg : Bump g)
    (ht : 0 < t) (hs : ∀ x y, f x ≠ 0 → g y ≠ 0 → t/2 < |x 3-y 3|) :
    pair G v u f g = ∫ p : Space, (∫ y, f (p+y) * g y) • two G v u p 0 := by
  let l (p : Space × Space) := (f (p.1+p.2) * g p.2) • two G v u p.1 0
  have hz (p : Space × Space) (hp : |p.1 3| < t/2) : f (p.1+p.2) * g p.2 = 0 := by
    by_contra he
    have a := hs _ _ (left_ne_zero_of_mul he) (right_ne_zero_of_mul he)
    simp only [PiLp.add_apply,add_sub_cancel_right] at a
    exact hp.not_ge a.le
  have hc : Continuous l := by
    refine continuous_iff_continuousAt.mpr fun p => ?_
    by_cases hp : p.1 = 0
    · have hh : Continuous (fun q : Space × Space => |q.1 3|) := by fun_prop
      refine (continuousAt_const (y := (0:ℂ))).congr ?_
      filter_upwards [hh.continuousAt.eventually (gt_mem_nhds (show |p.1 3| < t/2 by
        simp [hp,ht]))] with q hq
      unfold l; rw [hz q hq,zero_smul]
    have cc : Continuous (fun q : Space × Space => (![q.1,0] : Fin 2 → Space)) := by
      apply continuous_pi; intro i; fin_cases i <;> simp <;> fun_prop
    have ce : ContinuousAt (fun q : Space × Space => two G v u q.1 0) p :=
      (Words.cont H (two_inj hp) ![v,u]).comp
        (f := fun q : Space × Space => (![q.1,0] : Fin 2 → Space)) cc.continuousAt
    exact ((hf.1.continuous.comp (continuous_fst.add continuous_snd)).mul
      (hg.1.continuous.comp continuous_snd)).continuousAt.smul ce
  have hi : Integrable l (volume.prod volume) := by
    refine hc.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact
      (((hf.2.isCompact.prod hg.2.isCompact).image (continuous_fst.sub continuous_snd)).prod hg.2.isCompact) fun p hp => ?_)
    have ha : f (p.1+p.2) ≠ 0 := fun z => hp (by simp [l,z])
    have hb : g p.2 ≠ 0 := fun z => hp (by simp [l,z])
    exact ⟨⟨(p.1+p.2,p.2),⟨subset_tsupport _ ha,subset_tsupport _ hb⟩,add_sub_cancel_right _ _⟩,subset_tsupport _ hb⟩
  rw [pair,shear]
  calc
    _ = ∫ p, l p := by
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      dsimp only [l]
      by_cases hp : p.1 = 0
      · rw [hz p (by simp [hp,ht]),zero_smul,zero_smul]
      rw [two_diff H v u (show p.1+p.2 ≠ p.2 by simpa),add_sub_cancel_right]
    _ = _ := by rw [Measure.volume_eq_prod,integral_prod _ hi]; simp only [l,integral_smul_const]

end
end TargetReconstruction.Cone.Current

namespace TargetReconstruction.Cone.Current
open Complex MeasureTheory Filter Paper Function Metric
open scoped Topology ContDiff Convolution
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
    {d : Fin 4 → V →ₗ[ℂ] V} {J : Fin 4 → V} {D : V →ₗ[ℂ] V}
    {η : ℝ → ℝ} {b φ : Profile} {v u : V} {t T : ℝ}

theorem rel_weight (η : ℝ → ℝ) (b : Profile) (t T s : ℝ) (x a c : E) :
    (∫ y, left η t T b a (pt s x + y) * right η t T b c y) =
      rt η t T s * tr (a-c) (auto b) x := by
  let f (r : ℝ) := profile η t (s+r-T/2) * profile η t (-(r+T/2))
  let g (y : E) := b (x+y-a) * b (y-c)
  have ef : (∫ r, f r) = rt η t T s := by
    rw [rt,rho,cv,convolution_mul]
    conv_rhs => rw [← integral_neg_eq_self _ volume]
    -- shift the integration variable in the convolution
    conv_rhs => rw [← integral_add_right_eq_self _ (T/2)]
    refine integral_congr_ae (Eventually.of_forall fun r => ?_)
    dsimp only [f]
    rw [show s-T - -(r+T/2) = s+r-T/2 by ring,mul_comm]
  have eg : (∫ y, g y) = tr (a-c) (auto b) x := by
    rw [tr,auto,cv,convolution_mul]
    conv_rhs => rw [← integral_sub_left_eq_self _ volume c]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only [g]
    rw [neg_sub,show x-(a-c)-(c-y) = x+y-a by abel,mul_comm]
  rw [← ef,← eg,integral_pt,Measure.volume_eq_prod,← integral_prod_mul]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  have eq : spatial (pt s x + pt p.1 p.2) = x + p.2 := by
    change spatial (pt s x) + spatial (pt p.1 p.2) = _
    rw [space_pt,space_pt]
  simp only [left,right,slab,PiLp.add_apply,time_pt,eq,space_pt,tr,f,g]
  ring

theorem pair_eq (H : RightAngles o G) (v u : V) (hη : TimeBump η) (hb : Bump b)
    (ht : 0 < t) (hT : t ≤ |T|) (a c : E) :
    pair G v u (left η t T b a) (right η t T b c) =
      avg (rho η t) (slice (field G v u) (tr (a-c) (auto b))) T := by
  obtain ⟨hf,hg⟩ := supports hη ht hb T a c
  rw [relative H v u hf hg ht (fun _ _ => separate hη ht hT),
    integral_pt,avg_eq (off H v u) hη ht hT (translated (bump_auto hb) _)]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  dsimp only
  rw [rel_weight,two_pt,mul_smul]
  rfl

theorem corr_two (G : Points V) (v u : V) (x y : Space) :
    corr G [(v,x),(u,y)] = two G v u x y := by
  let w : PWord V := [(v,x),(u,y)]
  have e : (fun i : Fin 2 => (w.get i).1) = ![v,u] := by funext i; fin_cases i <;> rfl
  have f : (fun i : Fin 2 => (w.get i).2) = ![x,y] := by funext i; fin_cases i <;> rfl
  change G 2 _ _ = _
  exact congrArg₂ (fun x v => G 2 x v) f e

theorem one_odd {v : V} (h : o.par v = -v) (x : Space) :
    Parity o (-1) [(v,x)] := by
  exact ⟨[-1], List.Forall₂.cons ⟨Or.inr rfl,by simpa using h⟩ .nil, by simp⟩

theorem two_congr {v' u' : V} (hv : IsNull G (v-v')) (hu : IsNull G (u-u'))
    {x y : Space} (h : x ≠ y) : two G v u x y = two G v' u' x y := by
  refine Words.eqG (u := ![v,u]) (v := ![v',u']) (two_inj h) ?_
  intro i; fin_cases i
  · exact hv
  · exact hu

theorem null_self (G : Points V) (v : V) : IsNull G (v-v) := by
  intro k i w y _
  rw [sub_self,MultilinearMap.map_update_zero]


end
end TargetReconstruction.Cone.Current
