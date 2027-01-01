import TargetReconstruction.Cone.Heat
import TargetReconstruction.Cone.Power

namespace TargetReconstruction.Cone.Power
open Complex MeasureTheory Filter Paper Heat
open scoped Topology ContDiff SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}

def size (o : Ops V) (G : Points V) (w : FWord V) : ℝ := √(fcorr G (fmirror o w ++ w)).re

lemma size_eq {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {v : S V → H} {X : ℝ → H →L[ℂ] H} (r : Gns.Rep (K o G) τ v X) (w : S V) :
    size o G w.val = ‖v w‖ := by
  change √(K o G w w).re = _
  rw [← r.gram,← Real.sqrt_sq (norm_nonneg (v w)),norm_sq_eq_re_inner (𝕜 := ℂ)]
  rfl

lemma contract (h : RightAngles o G) {w : FWord V} (hw : Before w) {s : ℝ} (hs : 0 ≤ s) :
    size o G (fmove (back s) w) ≤ size o G w := by
  obtain ⟨H,ng,ip,cs,v,X,r⟩ := Gns.realize (laws h)
  let a : S V := ⟨w,hw⟩
  change size o G (fmove _ a.val) ≤ size o G a.val
  rw [← act hs,size_eq r,size_eq r,← r.act _ hs]
  simpa using (X s).le_of_opNorm_le (r.norm _ hs) (v a)

lemma space (h : RightAngles o G) {w : FWord V} (hw : Before w) {a : Space} (ha : a 3 = 0) :
    ‖fcorr G (fmirror o w ++ fmove a w)‖ ≤ size o G w ^ 2 := by
  obtain ⟨H,ng,ip,cs,v,X,r⟩ := Gns.realize (laws h)
  have hb : Before (fmove a w) := by
    refine ⟨move_order hw.1 _,fun e he x hx => ?_⟩
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
    simpa [ha] using hw.2 p hp _ (move_mem hx)
  let u : S V := ⟨w,hw⟩
  let b : S V := ⟨_,hb⟩
  have e : size o G b.val = size o G u.val := by
    have f (x : Space) : flip x - a = flip (x-a) := by
      simp only [flip,PiLp.sub_apply,ha,sub_zero]; abel
    have eq : fmirror o (fmove a w) ++ fmove a w = fmove a (fmirror o w ++ w) := by
      simp only [fmirror,fmove,List.map_append,List.map_reverse,List.map_map,Function.comp_def,f]
    change size o G (fmove a w) = size o G w
    rw [size,eq,translate h (both o hw hw),size]
  change ‖K o G u b‖ ≤ size o G u.val ^ 2
  rw [← r.gram,pow_two,← e]
  exact (norm_inner_le_norm (v u) (v b)).trans_eq (by rw [size_eq r,← size_eq r u,← e,size_eq r b])

lemma energy (h : RightAngles o G) (v : V) :
    ∃ (N : ℕ) (C : ℝ) (s : Finset (ℕ × ℕ)), 0 ≤ C ∧
      ∀ ε, 0 < ε → ε ≤ 1 → ∀ f : Space → ℂ, TestBump f →
      (∀ x ∈ tsupport f, |x 3| ≤ ε/2) → ∀ w u : FWord V, Before w → Before u →
      Ordered (fmirror o (fmove (back ε) w) ++ (v,f) :: fmove (back ε) u) →
      ‖fcorr G (fmirror o (fmove (back ε) w) ++ (v,f) :: fmove (back ε) u)‖ ≤
        C / ε^N * s.sup (schwartzSeminormFamily ℂ Space ℂ) (test f) * size o G w * size o G u := by
  obtain ⟨N,C,s,H⟩ := h.bound v
  refine ⟨N,|C|,s,abs_nonneg _,fun ε he h1 f hf ht w u hw hu ord => ?_⟩
  have E := H ε he h1 (test f) (by rw [test_eq hf]; exact hf.2) (by rw [test_eq hf]; exact ht)
    1 1 (fun _ => 1) (fun _ => 1)
    (fun _ => pack w) (fun _ => pack (fmirror o w)) (fun _ => pack (fmirror o (fmove (back ε) w)))
    (fun _ => pack u) (fun _ => pack (fmirror o u)) (fun _ => pack (fmove (back ε) u))
    (fun _ => ⟨past hw,reflected o hw.1,_,earlier hw.1 ε,reflected o (move_order hw.1 _)⟩)
    (fun _ => ⟨past hu,reflected o hu.1,earlier hu.1 ε⟩)
  have eq {a b : FWord V} (h : Ordered (a ++ b)) : value G (pack a ++ pack b) = fcorr G (a ++ b) := by
    simpa only [pack,List.map_append] using pack_value G h
  simp only [form,Fin.sum_univ_one,map_one,one_mul,eq (both o hw hw),eq (both o hu hu)] at E
  rw [← eq ord]
  refine E.trans ?_
  unfold size
  have : 0 ≤ s.sup (schwartzSeminormFamily ℂ Space ℂ) (test f) := apply_nonneg _ _
  gcongr
  exact le_abs_self _

abbrev Letter (V : Type) := V × (Space → ℂ)
def integrand {n : ℕ} (G : Points V) (p : Fin n → Letter V) (x : Fin n → Space) :=
  (∏ i, (p i).2 (x i)) * G n x (fun i => (p i).1)

lemma by_index {n : ℕ} (G : Points V) (p : Fin n → Letter V) :
    fcorr G (List.ofFn p) = ∫ x, integrand G p x := by
  rw [fcorr_len G _ (List.length_ofFn.symm)]
  simp [integrand]

lemma finite_integral (h : RightAngles o G) {n : ℕ} {p : Fin n → Letter V}
    (hp : Ordered (List.ofFn p)) : Integrable (integrand G p) := by
  let B := Set.univ.pi fun i => tsupport (p i).2
  have hb (i) : TestBump (p i).2 := hp.1 _ ((List.mem_ofFn' _ _).mpr ⟨i,rfl⟩)
  have hc : IsCompact B := isCompact_univ_pi fun i => (hb i).2.isCompact
  have hs : Function.support (integrand G p) ⊆ B := by
    intro x hx i _
    exact subset_tsupport _ (fun e => hx (by rw [integrand,Finset.prod_eq_zero (Finset.mem_univ i) e,zero_mul]))
  apply (integrableOn_iff_integrable_of_support_subset hs).mp
  suffices c : ContinuousOn (integrand G p) B from c.integrableOn_compact hc
  have inj : ∀ x ∈ B, Function.Injective x := by
    intro x hx
    have a : StrictAnti (fun i => x i 3) := fun i j hij =>
      List.pairwise_ofFn.mp hp.2 hij _ (hx i trivial) _ (hx j trivial)
    exact fun _ _ e => a.injective (congrArg (fun y : Space => y 3) e)
  exact (continuous_finsetProd Finset.univ (fun i _ => (hb i).1.continuous.comp (continuous_apply i))).continuousOn.mul
    ((h.smooth n (fun i => (p i).1)).continuousOn.mono inj)

def slot {n m : ℕ} (p : Fin n → Letter V) (v : V) (f : Space → ℂ) (q : Fin m → Letter V) :=
  Fin.append p (Fin.cons (v,f) q)

omit [AddCommGroup V] [Module ℂ V] in
lemma slot_list {n m : ℕ} (p : Fin n → Letter V) (v : V) (f : Space → ℂ) (q : Fin m → Letter V) :
    List.ofFn (slot p v f q) = List.ofFn p ++ (v,f) :: List.ofFn q := by
  rw [slot,List.ofFn_fin_append,List.ofFn_succ]
  simp

lemma add_slot (h : RightAngles o G) (w u : FWord V) (v : V) (f g : Space → ℂ)
    (hf : Ordered (w ++ (v,f) :: u)) (hg : Ordered (w ++ (v,g) :: u)) :
    fcorr G (w ++ (v,f+g) :: u) = fcorr G (w ++ (v,f) :: u) + fcorr G (w ++ (v,g) :: u) := by
  obtain ⟨n,p,rfl⟩ : ∃ n, ∃ p : Fin n → Letter V, w = List.ofFn p := ⟨_,_,(List.ofFn_get _).symm⟩
  obtain ⟨m,q,rfl⟩ : ∃ m, ∃ q : Fin m → Letter V, u = List.ofFn q := ⟨_,_,(List.ofFn_get _).symm⟩
  simp only [← slot_list,by_index] at hf hg ⊢
  rw [← integral_add (finite_integral h hf) (finite_integral h hg)]
  have eq (F : Space → ℂ) : (fun i => (slot p v F q i).1) = fun i => (slot p v f q i).1 := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [slot]
    · refine Fin.cases ?_ (fun k => ?_) j <;> simp [slot]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  unfold integrand
  rw [eq (f+g),eq g]
  simp only [Fin.prod_univ_add,slot,Fin.append_left,Fin.append_right,Fin.prod_univ_succ,
    Fin.cons_zero,Fin.cons_succ,Pi.add_apply]
  ring

lemma zero_slot (G : Points V) (w u : FWord V) (v : V) :
    fcorr G (w ++ (v,0) :: u) = 0 := by
  obtain ⟨n,p,rfl⟩ : ∃ n, ∃ p : Fin n → Letter V, w = List.ofFn p := ⟨_,_,(List.ofFn_get _).symm⟩
  obtain ⟨m,q,rfl⟩ : ∃ m, ∃ q : Fin m → Letter V, u = List.ofFn q := ⟨_,_,(List.ofFn_get _).symm⟩
  rw [← slot_list,by_index]
  simp [integrand,Fin.prod_univ_add,slot,Fin.prod_univ_succ]

end
end TargetReconstruction.Cone.Power
