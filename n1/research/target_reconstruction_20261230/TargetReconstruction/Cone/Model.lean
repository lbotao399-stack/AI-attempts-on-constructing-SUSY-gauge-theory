import TargetReconstruction.Cone.ModelDeriv
import TargetReconstruction.Cone.Tools

/-! A Hilbert space for ordered point words from the positive point kernel. -/

namespace TargetReconstruction.Cone
open Complex Filter Paper
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
noncomputable section
namespace PointModel

variable {V : Type}

lemma ready_shift {w : PWord V} (h : Ready w) {a : Space}
    (hn : ∀ e ∈ w, e.2 3 + a 3 < 0) : Ready (shift a w) := by
  refine ⟨?_,?_, List.pairwise_map.mpr (h.2.2.imp ?_)⟩
  · have e : places (shift a w) = (places w).map (fun x => x + a) := by
      simp [places, shift, Function.comp_def]
    rw [Apart, e]
    exact h.1.map fun _ _ he => add_right_cancel he
  · intro e he
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
    exact hn p hp
  · intro e f hef
    simpa using hef

lemma ready_near (μ : Fin 4) {w : PWord V} (h : Ready w) :
    ∀ᶠ t : ℝ in 𝓝 0, Ready (shift (t • axis μ) w) := by
  have near : ∀ᶠ t : ℝ in 𝓝 0, ∀ e : Fin w.length, (w.get e).2 3 + (t • axis μ) 3 < 0 := by
    rw [eventually_all]
    intro e
    have c : Continuous (fun t : ℝ => (w.get e).2 3 + (t • axis μ) 3) := by fun_prop
    exact c.continuousAt.eventually (gt_mem_nhds (by simpa using h.2.1 _ (w.get_mem e)))
  filter_upwards [near] with t ht
  apply ready_shift h
  intro e he
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp he
  exact ht i

lemma ready_set {w : PWord V} (h : Ready w) (i : Fin w.length) (v : V) :
    Ready (w.set i (v,(w.get i).2)) := by
  have equiv (a : PWord V) : Ready a ↔ Apart a ∧ (∀ x ∈ places a, x 3 < 0) ∧
      (places a).Pairwise (fun x y => y 3 ≤ x 3) := by
    simp [Ready, places, List.pairwise_map]; aesop
  have e : places (w.set i (v,(w.get i).2)) = places w := by
    rw [places, List.map_set]
    have eq := List.set_getElem_self (as := w.map Prod.snd) (i := i.val) (by simp)
    rw [List.getElem_map] at eq
    exact eq
  rw [equiv, Apart, e]
  exact (equiv w).mp h

def back (t : ℝ) := -(t • axis 3)

lemma ready_back {w : PWord V} (h : Ready w) {t : ℝ} (ht : 0 ≤ t) : Ready (shift (back t) w) := by
  apply ready_shift h
  intro p hp
  simp [back,axis]
  linarith [h.2.1 _ hp]

lemma shift_zero (w : PWord V) : shift 0 w = w := by simp [shift]

lemma shift_shift (a b : Space) (w : PWord V) : shift a (shift b w) = shift (b+a) w := by
  simp [shift,Function.comp_def,add_assoc]

variable [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V} {d : Fin 4 → V →ₗ[ℂ] V}

lemma translate (r : RightAngles o G) {w : PWord V} (h : Apart w) (z : Space) :
    corr G (shift z w) = corr G w := by
  rw [moved, corr_pack, r.translation _ _ _ _ (apart_inj h)]
  rfl

lemma reflect_shift (o : Ops V) (z : Space) (w : PWord V) :
    refl o (shift z w) = shift (flip z) (refl o w) := by
  have e (x : Space) : flip (x + z) = flip x + flip z := by
    simp only [flip, PiLp.add_apply]
    module
  simp [refl,shift,List.map_reverse,Function.comp_def,e]

lemma translate_pair (r : RightAngles o G) (a b : PWord V) (x y : Space)
    (ha : Ready (shift x a)) (hb : Ready (shift y b)) :
    corr G (refl o (shift x a) ++ shift y b) = corr G (refl o a ++ shift (y - flip x) b) := by
  rw [← translate r (ready_append ha hb) (-flip x), reflect_shift]
  rw [show ∀ (u v : PWord V), shift (-flip x) (u ++ v) = shift (-flip x) u ++ shift (-flip x) v
    from fun _ _ => List.map_append, shift_shift, shift_shift, add_neg_cancel, shift_zero, sub_eq_add_neg]

abbrev S (V : Type) := {w : PWord V // Ready w}

def τ (t : ℝ) (w : S V) : S V :=
  if ht : 0 ≤ t then ⟨_, ready_back w.2 ht⟩ else w

omit [AddCommGroup V] [Module ℂ V] in
lemma act {t : ℝ} (ht : 0 ≤ t) (w : S V) : (τ t w).val = shift (back t) w.val := by simp [τ,ht]

def K (o : Ops V) (G : Points V) (a b : S V) := corr G (refl o a.val ++ b.val)

lemma laws (P : PointsNode) (r : RightAngles o G) : Gns.Laws (K o G) τ where
  pos n c w := (P V o G r).1 n c (fun i => (w i).val) (fun i => (w i).2)
  herm a b := (P V o G r).2.1 _ _ a.2 b.2
  zero a := by
    apply Subtype.ext
    rw [act le_rfl, show back 0 = 0 by simp [back], shift_zero]
  add s hs t ht a := by
    apply Subtype.ext
    rw [act (add_nonneg hs ht), act hs, act ht, shift_shift]
    simp [back, add_smul, add_comm]
  sym t ht a b := by
    have e : flip (back t) = -back t := by
      have : back t 3 = -t := by simp [back, axis]
      rw [flip, this, back]
      module
    have h := translate_pair r a.val b.val (back t) 0 (ready_back a.2 ht) (by rw [shift_zero]; exact b.2)
    rw [shift_zero,e,zero_sub,neg_neg] at h
    rw [K,K,act ht,act ht]
    exact h
  bound a := by
    obtain ⟨C,hC⟩ := (P V o G r).2.2 _ _ a.2 a.2
    refine ⟨C,fun t ht => ?_⟩
    rw [K,act ht]
    exact hC _ ht


lemma coeff_cont (r : RightAngles o G) (a : S V) :
    ContinuousOn (fun t => K o G a (τ t a)) (Set.Ici 0) := by
  have c : Continuous back := by unfold back; fun_prop
  refine ContinuousOn.congr (f := fun t => corr G (refl o a.val ++ shift (back t) a.val)) ?_ ?_
  · intro t ht
    exact ((corr_cont r _ _ (back t) (ready_append a.2 (ready_back a.2 ht))).comp
      (f := back) (c.continuousAt (x := t))).continuousWithinAt
  · intro t ht
    simp only [K, act ht]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {v : S V → H}
  {X : ℝ → H →L[ℂ] H}

open Classical in
def vec (v : S V → H) (w : PWord V) : H := if hw : Ready w then v ⟨w,hw⟩ else 0

omit [AddCommGroup V] [Module ℂ V] [InnerProductSpace ℂ H] in
lemma vec_eq (v : S V → H) {w : PWord V} (h : Ready w) : vec v w = v ⟨w,h⟩ := by simp [vec,h]

lemma gram (R : Gns.Rep (K o G) τ v X) {a b : PWord V} (ha : Ready a) (hb : Ready b) :
    ⟪vec v a, vec v b⟫_ℂ = corr G (refl o a ++ b) := by
  rw [vec_eq v ha, vec_eq v hb, R.gram]
  rfl

lemma vec_cont (r : RightAngles o G) (R : Gns.Rep (K o G) τ v X) (μ : Fin 4)
    {w : PWord V} (hw : Ready w) : ContinuousAt (fun t : ℝ => vec v (shift (t • axis μ) w)) 0 := by
  let f (t : ℝ) := vec v (shift (t • axis μ) w)
  have h0 : Ready (shift 0 w) := by rwa [shift_zero]
  have c := corr_cont r (refl o w) w 0 (ready_append hw h0)
  have q (b : ℝ → Space) (cb : Continuous b) (bz : b 0 = 0)
      (hb : ∀ᶠ t in 𝓝 0, Ready (shift (b t) w)) :
      Tendsto (fun t => ⟪f t, vec v (shift (b t) w)⟫_ℂ) (𝓝 0) (𝓝 ⟪f 0, f 0⟫_ℂ) := by
    have h : Tendsto (fun t : ℝ => b t - flip (t • axis μ)) (𝓝 0) (𝓝 0) := by
      have d : Continuous (fun t : ℝ => b t - flip (t • axis μ)) := by unfold flip; fun_prop
      simpa [bz,flip] using d.tendsto 0
    have e : ⟪f 0, f 0⟫_ℂ = corr G (refl o w ++ shift 0 w) := by
      simp only [f,zero_smul,shift_zero,gram R hw hw]
    rw [e]
    refine (c.tendsto.comp h).congr' ?_
    filter_upwards [ready_near μ hw, hb] with t ht ht'
    exact ((gram R ht ht').trans (translate_pair r w w _ _ ht ht')).symm
  have d := q (fun t => t • axis μ) (by fun_prop) (by simp) (ready_near μ hw)
  have e := q (fun _ => 0) continuous_const rfl (Eventually.of_forall fun _ => h0)
  change Tendsto (fun t => ⟪f t, f t⟫_ℂ) _ _ at d
  have fz : f 0 = vec v (shift 0 w) := by simp [f]
  simp only [← fz] at e
  have re := Complex.continuous_re.tendsto ⟪f 0, f 0⟫_ℂ
  have h := (((re.comp d).sub ((tendsto_const_nhds (x := (2:ℝ))).mul (re.comp e))).add
    (re.comp (tendsto_const_nhds (x := ⟪f 0, f 0⟫_ℂ)))).sqrt
  change Tendsto f (𝓝 0) (𝓝 (f 0))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  rw [show (⟪f 0, f 0⟫_ℂ).re - 2 * (⟪f 0, f 0⟫_ℂ).re + (⟪f 0, f 0⟫_ℂ).re = 0 by ring,
    Real.sqrt_zero] at h
  refine h.congr' (Eventually.of_forall fun t => ?_)
  change _ = ‖f t - f 0‖
  rw [← Real.sqrt_sq (norm_nonneg (f t - f 0)), norm_sub_sq (𝕜 := ℂ),
    norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ)]
  rfl

lemma vec_deriv (r : RightAngles o G) (hd : Derives G d) (R : Gns.Rep (K o G) τ v X)
    (μ : Fin 4) (w : PWord V) (hw : Ready w) :
    HasDerivAt (fun t : ℝ => vec v (shift (t • axis μ) w))
      (∑ i : Fin w.length, vec v (w.set i (d μ (w.get i).1, (w.get i).2))) 0 := by
  let b (i : Fin w.length) := w.set i (d μ (w.get i).1, (w.get i).2)
  let g (t : ℝ) := ∑ i, vec v (shift (t • axis μ) (b i))
  have bg (i) : Ready (b i) := ready_set hw i _
  have cg : ContinuousAt g 0 := tendsto_finsetSum _ fun i _ => (vec_cont r R μ (bg i)).tendsto
  suffices HasDerivAt (fun t : ℝ => vec v (shift (t • axis μ) w)) (g 0) 0 by
    simpa only [g,b,zero_smul,shift_zero] using this
  apply strong_deriv R.dense _ g cg
  have hn : ∀ᶠ s : ℝ in 𝓝 0, ∀ i, Ready (shift (s • axis μ) (b i)) :=
    eventually_all.mpr fun i => ready_near μ (bg i)
  filter_upwards [ready_near μ hw, hn, eventually_eventually_nhds.mpr (ready_near μ hw)]
    with s hs hs' near
  intro a
  have h := corr_deriv r hd μ (refl o a.val) w s (ready_append a.2 hs)
  rw [show v a = vec v a.val from (vec_eq v a.property).symm]
  simp only [g,inner_sum,fun i => gram R a.2 (hs' i)]
  exact h.congr_of_eventuallyEq (near.mono fun t ht => gram R a.2 ht)

end PointModel

open PointModel in
/-- N1. Realize the point kernel and differentiate translations in the Hilbert norm. -/
theorem model_of_points (P : PointsNode) : ModelNode := by
  intro V _ _ o G d r hd
  obtain ⟨H,ng,ip,cs,v,X,R⟩ := Gns.realize (laws P r)
  refine ⟨{
    H := H, vec := vec v, heat := X, vec_vec := fun _ _ => PointModel.gram R,
    dense := ?_, heat_zero := R.zero, heat_add := R.add, heat_symm := R.sym, heat_norm := R.norm,
    heat_cont := R.strong (coeff_cont r), heat_vec := ?_, vec_deriv := PointModel.vec_deriv r hd R }⟩
  · have eq : vec v '' {w | Ready w} = Set.range v := by
      ext x
      constructor
      · rintro ⟨w,hw,rfl⟩
        exact ⟨⟨w,hw⟩, (vec_eq v hw).symm⟩
      · rintro ⟨w,rfl⟩
        exact ⟨w.val,w.2,vec_eq v w.2⟩
    rw [eq, ← Finsupp.range_linearCombination]
    exact R.dense
  · intro t ht w hw
    rw [vec_eq v hw, R.act t ht]
    exact (congrArg v (Subtype.ext (act ht ⟨w,hw⟩))).trans (vec_eq v (ready_back hw ht)).symm

end
end TargetReconstruction.Cone
