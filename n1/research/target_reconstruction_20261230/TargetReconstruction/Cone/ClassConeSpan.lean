import TargetReconstruction.Cone.Model

/-! The common domain of the translations and the charges. -/

namespace TargetReconstruction.Cone
open Complex Filter Paper Function
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
noncomputable section
namespace ClassSpace
open PointModel
attribute [local instance] Model.normed Model.inner Model.complete

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
    {d : Fin 4 → Module.End ℂ V} (M : Model o G d) {X : Set (List Space)}

def domain (X : Set (List Space)) : Submodule ℂ M.H :=
  Submodule.span ℂ (M.vec '' {w | InClass X w})

lemma gen {a : PWord V} (ha : InClass X a) : M.vec a ∈ domain M X :=
  Submodule.subset_span ⟨a,ha,rfl⟩

lemma full {a : PWord V} (ha : Ready a) : M.vec a ∈ domain M Set.univ :=
  gen M ⟨ha,trivial⟩

lemma incl {x : M.H} (hx : x ∈ domain M X) : x ∈ domain M Set.univ :=
  by
    unfold domain at *
    exact Submodule.span_mono (Set.image_mono (show {w : PWord V | InClass X w} ⊆ {w | InClass Set.univ w} from fun _ h => ⟨h.1,trivial⟩)) hx

lemma represent {x : M.H} (hx : x ∈ domain M X) :
    ∃ (n : ℕ) (c : Fin n → ℂ) (w : Fin n → PWord V), (∀ i, InClass X (w i)) ∧ ∑ i, c i • M.vec (w i) = x := by
  obtain ⟨c,t,ht,_,eq⟩ := Submodule.mem_span_iff_exists_finset_subset.mp hx
  choose w hw h using fun y : t => ht y.2
  let e := t.equivFin.symm
  refine ⟨_,fun i => c (e i),fun i => w (e i),fun i => hw _, ?_⟩
  simp only [h]
  rw [← eq]
  conv_rhs => rw [← Finset.sum_coe_sort, ← e.sum_comp]

lemma test {x y : M.H} (hx : x ∈ domain M X) (hy : y ∈ domain M X)
    (h : ∀ a, InClass X a → ⟪M.vec a,x⟫_ℂ = ⟪M.vec a,y⟫_ℂ) : x = y := by
  have he : ⟪x-y,x-y⟫_ℂ = 0 := by
    obtain ⟨n,c,w,hw,e⟩ := represent M ((domain M X).sub_mem hx hy)
    conv_lhs => lhs; rw [← e]
    simp only [sum_inner,inner_smul_left,inner_sub_right,fun i => h _ (hw i),sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp he)

/-- The adjoint identity makes the assignment on words well-defined on their span. -/
lemma descend (X : Set (List Space)) (f g : PWord V → M.H)
    (hf : ∀ a, InClass X a → f a ∈ domain M X)
    (h : ∀ a b, InClass X a → InClass X b → ⟪g a,M.vec b⟫_ℂ = ⟪M.vec a,f b⟫_ℂ) :
    ∃ L : Module.End ℂ M.H, ∀ a, InClass X a → L (M.vec a) = f a := by
  have ex (x : domain M X) : ∃ y : domain M X, ∀ a, InClass X a → ⟪M.vec a,(y : M.H)⟫_ℂ = ⟪g a,(x : M.H)⟫_ℂ := by
    obtain ⟨n,c,w,hw,e⟩ := represent M x.2
    refine ⟨⟨∑ i, c i • f (w i), Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hf _ (hw i))⟩,fun a ha => ?_⟩
    simp only [← e,inner_sum,inner_smul_right,fun i => h a _ ha (hw i)]
  choose L hL using ex
  let A : domain M X →ₗ[ℂ] M.H := {
    toFun := fun x => L x
    map_add' := fun x y => by
      apply test M (L _).2 ((domain M X).add_mem (L x).2 (L y).2)
      intro a ha
      simp only [hL _ a ha,Submodule.coe_add,inner_add_right]
    map_smul' := fun c x => by
      apply test M (L _).2 ((domain M X).smul_mem c (L x).2)
      intro a ha
      simp only [hL _ a ha,Submodule.coe_smul_of_tower,inner_smul_right] }
  obtain ⟨B,hB⟩ := A.exists_extend
  refine ⟨B,fun a ha => ?_⟩
  let x : domain M X := ⟨_,gen M ha⟩
  refine (DFunLike.congr_fun hB x).trans (test M (L x).2 (hf a ha) fun b hb => ?_)
  exact (hL x b hb).trans (h b a hb ha)

lemma invariant {L : Module.End ℂ M.H} (h : ∀ a, InClass X a → L (M.vec a) ∈ domain M X) :
    ∀ x ∈ domain M X, L x ∈ domain M X := by
  intro x hx
  obtain ⟨_,c,w,hw,rfl⟩ := represent M hx
  rw [map_sum]
  exact Submodule.sum_mem _ fun i _ => by rw [map_smul]; exact Submodule.smul_mem _ _ (h _ (hw i))

lemma extend_pair {L R : Module.End ℂ M.H}
    (h : ∀ a b, InClass X a → InClass X b → ⟪L (M.vec a),M.vec b⟫_ℂ = ⟪M.vec a,R (M.vec b)⟫_ℂ)
    {x y : M.H} (hx : x ∈ domain M X) (hy : y ∈ domain M X) : ⟪L x,y⟫_ℂ = ⟪x,R y⟫_ℂ := by
  obtain ⟨_,c,w,hw,rfl⟩ := represent M hx
  obtain ⟨_,b,v,hv,rfl⟩ := represent M hy
  simp only [map_sum,map_smul,sum_inner,inner_smul_left,inner_sum,inner_smul_right,fun i j => h _ _ (hw i) (hv j)]

omit [AddCommGroup V] [Module ℂ V] in
lemma samePlaces {a b : PWord V} (ha : InClass X a) (e : places b = places a) : InClass X b := by
  have eq (w : PWord V) : Ready w ↔ Apart w ∧ (∀ x ∈ places w, x 3 < 0) ∧
      (places w).Pairwise (fun x y => y 3 ≤ x 3) := by simp [Ready,places,List.pairwise_map]; grind
  simpa only [InClass,eq,Apart,e] using ha

omit [AddCommGroup V] [Module ℂ V] in
lemma repack {k : ℕ} {u : Fin k → V} {x : Fin k → Space}
    (h : InClass X (pack u x)) (v : Fin k → V) : InClass X (pack v x) :=
  samePlaces h (by simp [pack,places,List.map_ofFn,comp_def])

def diff (μ : Fin 4) (w : PWord V) : M.H :=
  ∑ i : Fin w.length, M.vec (w.set i (d μ (w.get i).1, (w.get i).2))

lemma diff_mem (μ : Fin 4) {w : PWord V} (h : InClass X w) : diff M μ w ∈ domain M X := by
  apply Submodule.sum_mem
  intro i _
  apply gen
  rw [updated]
  exact repack (by rwa [unpack]) _

lemma diff_pack (μ : Fin 4) {k : ℕ} (u : Fin k → V) (x : Fin k → Space) :
    diff M μ (pack u x) = ∑ i, M.vec (pack (update u i (d μ (u i))) x) := by
  have e : ∀ n (e : n = k), (∑ i : Fin n, M.vec (pack (update (u ∘ Fin.cast e) i (d μ (u (Fin.cast e i)))) (x ∘ Fin.cast e))) =
      ∑ i, M.vec (pack (update u i (d μ (u i))) x) := by rintro _ rfl; rfl
  rw [← e _ (List.length_ofFn (f := fun i => (u i,x i)))]
  simp only [diff,updated]
  unfold pv px
  simp only [pack,List.get_ofFn,comp_def]
  rfl

lemma diff_at (μ : Fin 4) {w : PWord V} {s : ℝ} (hs : Ready (shift (s • axis μ) w)) :
    HasDerivAt (fun t : ℝ => M.vec (shift (t • axis μ) w)) (diff M μ (shift (s • axis μ) w)) s := by
  have h := M.vec_deriv μ _ hs
  rw [← sub_self s] at h
  simpa only [diff,shift_shift,← add_smul,add_sub_cancel] using h.comp_sub_const s s

omit [AddCommGroup V] [Module ℂ V] in
lemma spatial {μ : Fin 4} (hm : μ ≠ 3) (s : ℝ) {a : PWord V} (ha : Ready a) : Ready (shift (s • axis μ) a) :=
  ready_shift ha fun e he => by simpa [axis,hm] using ha.2.1 e he

lemma space_pair (r : RightAngles o G) {μ : Fin 4} (hm : μ ≠ 3) (s : ℝ) {a b : PWord V} (ha : Ready a) (hb : Ready b) :
    ⟪M.vec (shift (s • axis μ) a), M.vec b⟫_ℂ = ⟪M.vec a, M.vec (shift (-s • axis μ) b)⟫_ℂ := by
  have e : flip (s • axis μ) = s • axis μ := by simp [flip,axis,hm]
  have p := translate_pair r a b (s • axis μ) 0 (spatial hm s ha) (by rwa [shift_zero])
  rw [shift_zero,e,zero_sub,← neg_smul] at p
  rw [M.vec_vec _ _ (spatial hm s ha) hb,M.vec_vec _ _ ha (spatial hm _ hb),p]

lemma diff_pair (r : RightAngles o G) (μ : Fin 4) {a b : PWord V} (ha : Ready a) (hb : Ready b) :
    ⟪diff M μ a,M.vec b⟫_ℂ = ⟪M.vec a,if μ = 3 then diff M μ b else -diff M μ b⟫_ℂ := by
  have h := (M.vec_deriv μ a ha).inner ℂ (hasDerivAt_const (0:ℝ) (M.vec b))
  rw [inner_zero_right,zero_add] at h
  by_cases hm : μ = 3
  · subst μ
    rw [if_pos rfl]
    have k := (hasDerivAt_const (0:ℝ) (M.vec a)).inner ℂ (M.vec_deriv 3 b hb)
    rw [inner_zero_left,add_zero] at k
    apply h.unique
    apply k.congr_of_eventuallyEq
    filter_upwards [ready_near 3 ha,ready_near 3 hb] with t ht hu
    have e : flip (t • axis 3) = -(t • axis 3) := by
      rw [flip,show (t • axis 3) 3 = t by simp [axis]]
      unfold axis
      module
    have p := translate_pair r a b (t • axis 3) 0 ht (by rwa [shift_zero])
    rw [shift_zero,e,zero_sub,neg_neg] at p
    rw [M.vec_vec _ _ ht hb,M.vec_vec _ _ ha hu,p]
  · rw [if_neg hm]
    have k := M.vec_deriv μ b hb
    rw [← sub_self (0:ℝ)] at k
    have z := (hasDerivAt_const (0:ℝ) (M.vec a)).inner ℂ (k.comp_const_sub 0 0)
    simp only [zero_sub,inner_zero_left,add_zero] at z
    exact h.unique (z.congr_of_eventuallyEq (Eventually.of_forall fun s => space_pair M r hm s ha hb))

structure Generators where
  D : Fin 4 → Module.End ℂ M.H
  act : ∀ μ w, Ready w → D μ (M.vec w) = diff M μ w

lemma generators (r : RightAngles o G) : Nonempty (Generators M) := by
  have ex (μ : Fin 4) := descend M Set.univ (diff M μ) (fun w => if μ = 3 then diff M μ w else -diff M μ w)
    (fun _ => diff_mem M μ) (by
      intro a b ha hb
      split <;> rename_i h <;> simpa [h,neg_eq_iff_eq_neg] using diff_pair M r μ ha.1 hb.1)
  choose L hL using ex
  exact ⟨⟨L,fun μ w hw => hL μ w ⟨hw,trivial⟩⟩⟩

/-! Differentiating finite families of translated words, including their label derivatives. -/

variable {M} (A : Generators M)

lemma preserve (μ : Fin 4) : ∀ x ∈ domain M X, A.D μ x ∈ domain M X :=
  invariant M fun w hw => by rw [A.act μ _ hw.1]; exact diff_mem M μ hw

def dual (ν : Fin 4) : Module.End ℂ M.H := if ν = 3 then A.D ν else -A.D ν

lemma symmetry (r : RightAngles o G) (ν : Fin 4) {x y : M.H}
    (hx : x ∈ domain M X) (hy : y ∈ domain M X) :
    ⟪A.D ν x,y⟫_ℂ = ⟪x,dual A ν y⟫_ℂ := by
  refine extend_pair M ?_ hx hy
  intro a b ha hb
  unfold dual
  split <;> rename_i h <;> simp only [LinearMap.neg_apply,A.act ν _ ha.1,A.act ν _ hb.1] <;> simpa [h] using diff_pair M r ν ha.1 hb.1

inductive Orbit (M : Model o G d) (μ : Fin 4) (U : Set ℝ) : (ℝ → M.H) → Prop
  | word (w : PWord V) (hw : ∀ t ∈ U, Ready (shift (t • axis μ) w)) :
      Orbit M μ U (fun t => M.vec (shift (t • axis μ) w))
  | sum {n : ℕ} (f : Fin n → ℝ → M.H) (c : Fin n → ℂ) (h : ∀ i, Orbit M μ U (f i)) :
      Orbit M μ U (fun t => ∑ i, c i • f i t)
  | congr {f g} (h : Orbit M μ U f) (e : ∀ t ∈ U, g t = f t) : Orbit M μ U g

variable {μ : Fin 4} {U : Set ℝ} {f : ℝ → M.H} {s : ℝ}

lemma Orbit.mem (h : Orbit M μ U f) (hs : s ∈ U) : f s ∈ domain M Set.univ := by
  induction h with
  | word w hw => exact full M (hw _ hs)
  | sum f c _ ih => exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (ih i)
  | congr _ e ih => rw [e _ hs]; exact ih

lemma Orbit.deriv (h : Orbit M μ U f) (hs : U ∈ 𝓝 s) : HasDerivAt f (A.D μ (f s)) s := by
  induction h with
  | word w hw =>
    have e := hw s (mem_of_mem_nhds hs)
    rw [A.act _ _ e]
    exact diff_at M μ e
  | sum f c _ ih =>
    simp only [map_sum,map_smul]
    exact HasDerivAt.fun_sum fun i _ => (ih i).const_smul _
  | congr _ e ih =>
    rw [e s (mem_of_mem_nhds hs)]
    exact ih.congr_of_eventuallyEq (eventually_of_mem hs e)

lemma Orbit.applyD (h : Orbit M μ U f) (ν : Fin 4) : Orbit M μ U (fun t => A.D ν (f t)) := by
  induction h with
  | word w hw =>
    let b (i : Fin w.length) := w.set i (d ν (w.get i).1,(w.get i).2)
    have e (i) (z : Space) : shift z (b i) =
        pack (update (pv w) i (d ν (pv w i))) (fun j => px w j + z) := by
      rw [show b i = _ from updated w i _, move_pack]
    refine Orbit.congr (Orbit.sum (fun i t => M.vec (shift (t • axis μ) (b i))) (fun _ => 1)
      (fun i => Orbit.word _ (fun t ht => ?_))) ?_
    · rw [e]
      exact (repack (X := Set.univ) (u := pv w) ⟨by rw [← moved]; exact hw t ht,trivial⟩ _).1
    · intro t ht
      rw [A.act _ _ (hw t ht),moved,diff_pack]
      simp only [one_smul,e]
  | sum f c _ ih => exact (Orbit.sum _ c ih).congr fun t _ => by simp [map_sum]
  | congr _ e ih => exact ih.congr fun t ht => by rw [e _ ht]

lemma Orbit.power (h : Orbit M μ U f) (ν : Fin 4) (n : ℕ) :
    Orbit M μ U (fun t => (A.D ν ^ n) (f t)) := by
  induction n with
  | zero => simpa using h
  | succ n ih => simpa only [pow_succ',Module.End.mul_apply] using ih.applyD A ν

lemma dual_pair (r : RightAngles o G) (ν : Fin 4) {x y : M.H} (hx : x ∈ domain M X) (hy : y ∈ domain M X) :
    ⟪dual A ν x,y⟫_ℂ = ⟪x,A.D ν y⟫_ℂ := by
  have h := symmetry A r ν hx hy
  unfold dual at *
  split at h <;> rename_i e <;> simpa [e,neg_eq_iff_eq_neg] using h

lemma commute (r : RightAngles o G) (μ ν : Fin 4) {x : M.H} (hx : x ∈ domain M X) :
    A.D μ (A.D ν x) = A.D ν (A.D μ x) := by
  obtain ⟨_,c,w,hw,rfl⟩ := represent M hx
  simp only [map_sum,map_smul]
  refine Finset.sum_congr rfl fun i _ => congrArg (c i • ·) ?_
  let f := fun t : ℝ => M.vec (shift (t • axis μ) (w i))
  let U := {t : ℝ | Ready (shift (t • axis μ) (w i))}
  have hn : U ∈ 𝓝 0 := ready_near μ (hw i).1
  have h : Orbit M μ U f := .word _ (fun _ h => h)
  have z : f 0 = M.vec (w i) := by simp [f,shift_zero]
  rw [← z]
  have hx := h.mem (mem_of_mem_nhds hn)
  refine test M (preserve A μ _ (preserve A ν _ hx)) (preserve A ν _ (preserve A μ _ hx)) fun a ha => ?_
  rw [← dual_pair A r ν (gen M ha) (preserve A μ _ hx)]
  have p := (hasDerivAt_const (0:ℝ) (M.vec a)).inner ℂ ((h.applyD A ν).deriv A hn)
  have q := (hasDerivAt_const (0:ℝ) (dual A ν (M.vec a))).inner ℂ (h.deriv A hn)
  simp only [inner_zero_left,add_zero] at p q
  exact p.unique (q.congr_of_eventuallyEq (eventually_of_mem hn fun t ht =>
    (dual_pair A r ν (gen M ha) (h.mem ht)).symm))

lemma second (h : Orbit M μ U f) (hs : U ∈ 𝓝 s) (x : M.H) :
    iteratedDeriv 2 (fun t => ⟪x,f t⟫_ℂ) s = ⟪x,A.D μ (A.D μ (f s))⟫_ℂ := by
  have e : deriv (fun t => ⟪x,f t⟫_ℂ) =ᶠ[𝓝 s] fun t => ⟪x,A.D μ (f t)⟫_ℂ := by
    filter_upwards [eventually_eventually_nhds.mpr hs] with t ht
    simpa using ((hasDerivAt_const t x).inner ℂ (h.deriv A ht)).deriv
  rw [show 2 = 0+1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_succ,iteratedDeriv_zero,e.deriv_eq]
  simpa using ((hasDerivAt_const s x).inner ℂ ((h.applyD A μ).deriv A hs)).deriv

def Bound (X : Set (List Space)) : Prop :=
  ∀ x ∈ domain M X, ∑ i : Fin 3, ‖A.D i.castSucc x‖ ^ 2 ≤ ‖A.D 3 x‖ ^ 2

lemma laplace (r : RightAngles o G) {n : ℕ} (c : Fin n → ℂ) (w : Fin n → PWord V)
    (hw : ∀ i, InClass X (w i)) :
    (∑ μ, iteratedDeriv 2 (fun t : ℝ => ∑ i, ∑ j, conj (c i) * c j *
        corr G (refl o (w i) ++ shift (t • axis μ) (w j))) 0).re =
    ‖A.D 3 (∑ i, c i • M.vec (w i))‖ ^ 2 - ∑ k : Fin 3, ‖A.D k.castSucc (∑ i, c i • M.vec (w i))‖ ^ 2 := by
  let x := ∑ i, c i • M.vec (w i)
  have hx : x ∈ domain M X := Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (gen M (hw i))
  have part (μ : Fin 4) :
      iteratedDeriv 2 (fun t : ℝ => ∑ i, ∑ j, conj (c i) * c j *
        corr G (refl o (w i) ++ shift (t • axis μ) (w j))) 0 = ⟪dual A μ x,A.D μ x⟫_ℂ := by
    let U := {t : ℝ | ∀ i, Ready (shift (t • axis μ) (w i))}
    have hn : U ∈ 𝓝 0 := eventually_all.mpr fun i => ready_near μ (hw i).1
    let f := fun t : ℝ => ∑ i, c i • M.vec (shift (t • axis μ) (w i))
    have h : Orbit M μ U f := .sum _ c fun i => .word _ fun _ ht => ht i
    have z : f 0 = x := by simp [f,x,shift_zero]
    rw [dual_pair A r μ hx (preserve A μ _ hx)]
    refine Eq.trans (b := iteratedDeriv 2 (fun t => ⟪x,f t⟫_ℂ) 0) ?_ (by rw [second A h hn,z])
    refine EventuallyEq.iteratedDeriv_eq _ (eventually_of_mem hn fun t ht => ?_)
    simp only [x,f,sum_inner,inner_smul_left,inner_sum,inner_smul_right,Finset.mul_sum,mul_assoc,
      fun i j => M.vec_vec _ _ (hw i).1 (ht j)]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
  simp_rw [part]
  rw [Fin.sum_univ_castSucc,Complex.add_re,Complex.re_sum]
  have e (i : Fin 3) : dual A i.castSucc = -A.D i.castSucc := if_neg (Fin.castSucc_ne_last i)
  have z : dual A 3 = A.D 3 := if_pos rfl
  simp only [e,z,show Fin.last 3 = (3 : Fin 4) by rfl,LinearMap.neg_apply,inner_neg_left,neg_re,inner_self_eq_norm_sq_to_K,Finset.sum_neg_distrib]
  change -(∑ i : Fin 3, ((‖A.D i.castSucc x‖ : ℂ) ^ 2).re) + ((‖A.D 3 x‖ : ℂ) ^ 2).re = _
  simp only [← ofReal_pow,ofReal_re,x]
  ring

lemma cone_iff (r : RightAngles o G) : ConeOn o G X ↔ Bound A X := by
  constructor
  · intro h x hx
    obtain ⟨_,c,w,hw,rfl⟩ := represent M hx
    have e := h _ c w hw
    rw [laplace A r c w hw] at e
    exact sub_nonneg.mp e
  · intro h n c w hw
    rw [laplace A r c w hw]
    exact sub_nonneg.mpr (h _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (gen M (hw i))))

end ClassSpace
end
end TargetReconstruction.Cone
