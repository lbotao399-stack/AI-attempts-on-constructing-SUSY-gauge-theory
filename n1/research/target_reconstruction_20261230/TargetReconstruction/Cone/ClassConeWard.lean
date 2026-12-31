import TargetReconstruction.Cone.ClassConeSpan
import TargetReconstruction.Cone.Star

/-! The Ward identity gives the adjoint pair of charges on a class. -/

namespace TargetReconstruction.Cone
open Complex Filter Paper Function
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
noncomputable section
namespace ClassSpace
open PointModel
attribute [local instance] Model.normed Model.inner Model.complete

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
    {d : Fin 4 → Module.End ℂ V} (M : Model o G d) {X : Set (List Space)}

open Flux (hit)
open Words (Same twice eqG mirror)
variable {k l : ℕ} {u : Fin k → V} {x : Fin k → Space} {v : Fin l → V} {y : Fin l → Space}

def vary (D : Module.End ℂ V) (a : PWord V) :=
  ∑ i, M.vec (pack (hit o D i (pv a)) (px a))

lemma vary_pack (D : Module.End ℂ V) (u : Fin k → V) (x : Fin k → Space) :
    vary M D (pack u x) = ∑ i, M.vec (pack (hit o D i u) x) := by
  have e : ∀ n (e : n = k), (∑ i : Fin n, M.vec (pack (hit o D i (u ∘ Fin.cast e)) (x ∘ Fin.cast e))) =
      ∑ i, M.vec (pack (hit o D i u) x) := by rintro _ rfl; rfl
  rw [← e _ (List.length_ofFn (f := fun i => (u i,x i)))]
  unfold vary pv px
  simp only [pack,List.get_ofFn,comp_def]
  rfl

lemma vary_mem (D : Module.End ℂ V) (a : PWord V) (ha : InClass X a) : vary M D a ∈ domain M X :=
  Submodule.sum_mem _ fun _ _ => gen M (repack (u := pv a) (by rwa [unpack]) _)

lemma mirrored (o : Ops V) (u : Fin k → V) (x : Fin k → Space) :
    refl o (pack u x) = pack (mirror o.star u) (mirror flip x) := Words.reflPack o u x

lemma gram_pack (ha : InClass X (pack u x)) (hb : InClass X (pack v y)) :
    ⟪M.vec (pack u x),M.vec (pack v y)⟫_ℂ =
      G (k+l) (Fin.append (mirror flip x) y) (Fin.append (mirror o.star u) v) := by
  rw [M.vec_vec _ _ ha.1 hb.1,mirrored,PointModel.join,corr_pack]

lemma inj_pair (o : Ops V) (ha : InClass X (pack u x)) (hb : InClass X (pack v y)) :
    Injective (Fin.append (mirror flip x) y) := by
  have h := ready_append (o := o) ha.1 hb.1
  rw [mirrored,PointModel.join,apart_pack] at h
  exact h

lemma hit_left (r : RightAngles o G) (D : Module.End ℂ V) (u : Fin k → V) (v : Fin l → V)
    {p : Fin (k+l) → Space} (hp : Injective p) (i : Fin k) :
    G _ p (hit o D (Fin.castAdd l i.rev) (Fin.append (mirror o.star (o.par ∘ u)) v)) =
      -G _ p (Fin.append (mirror o.star (hit o (o.adjointVariation D) i u)) v) := by
  let a := Fin.append (mirror o.star (hit o (o.adjointVariation D) i u)) v
  let j := Fin.castAdd l i.rev
  have e : G _ p (update a j (-a j)) = -G _ p a := by
    rw [MultilinearMap.map_update_neg,update_eq_self]
  refine Eq.trans ?_ e
  apply eqG hp
  intro n
  change Same G _ _
  refine Fin.addCases (fun m => ?_) (fun m => ?_) n
  · by_cases h : m = i.rev
    · subst m
      simp only [j,hit,lt_self_iff_false,if_false,if_true,update_self,a,Fin.append_left,mirror,
        Fin.rev_rev,comp_apply,Ops.adjointVariation,LinearMap.neg_apply,LinearMap.comp_apply,map_neg,neg_neg]
      exact Words.Same.symm (r.star_star _)
    · have ne : Fin.castAdd l m ≠ j := by simp [j,h]
      have e : m.rev ≠ i := fun hm => h (by rw [← hm,Fin.rev_rev])
      rw [update_of_ne ne]
      have cmp : (Fin.castAdd l m < Fin.castAdd l i.rev) ↔ i < m.rev := by
        change m < i.rev ↔ i < m.rev
        rw [← Fin.rev_lt_rev, Fin.rev_rev]
      rcases lt_or_gt_of_ne e with h' | h'
      · simp only [hit,cmp,show Fin.castAdd l m ≠ Fin.castAdd l i.rev from ne,not_lt.mpr h'.le,h',if_true,if_false,a,Fin.append_left,mirror,comp_apply]
        exact .refl _
      · simp only [hit,cmp,h',not_lt.mpr h'.le,e,if_true,if_false,a,Fin.append_left,mirror,comp_apply]
        simpa only [twice] using (Words.Same.par (Words.starPar r (u m.rev)) r)
  · have h : j < m.natAdd k := by change i.rev.val < k + m.val; omega
    rw [update_of_ne h.ne']
    simp only [a,hit,show ¬ m.natAdd k < Fin.castAdd l i.rev from not_lt.mpr h.le,
      show m.natAdd k ≠ Fin.castAdd l i.rev from h.ne',if_false,Fin.append_right]
    exact .refl _

lemma hit_right (r : RightAngles o G) (D : Module.End ℂ V) (u : Fin k → V) (v : Fin l → V)
    {p : Fin (k+l) → Space} (hp : Injective p) (i : Fin l) :
    G _ p (hit o D (i.natAdd k) (Fin.append (mirror o.star (o.par ∘ u)) v)) =
      G _ p (Fin.append (mirror o.star u) (hit o D i v)) := by
  apply eqG hp
  intro n
  change Same G _ _
  refine Fin.addCases (fun m => ?_) (fun m => ?_) n
  · have h : Fin.castAdd l m < i.natAdd k := by change m.val < k + i.val; omega
    simp only [hit,h,if_true,Fin.append_left,mirror,comp_apply]
    simpa only [twice] using (Words.Same.par (Words.starPar r (u m.rev)) r)
  · simp [hit,Fin.append_right,Same.refl]

variable {δ : Fin 2 → Module.End ℂ V}
def Identities (o : Ops V) (G : Points V) (δ : Fin 2 → Module.End ℂ V) (X : Set (List Space)) : Prop :=
  ∀ a b : PWord V, InClass X a → InClass X b → Ward o G δ (refl o a ++ b)

lemma adj_pack (r : RightAngles o G) (h : Identities o G δ X) (α : Fin 2)
    (ha : InClass X (pack u x)) (hb : InClass X (pack v y)) :
    ⟪vary M (o.adjointVariation (δ α)) (pack u x), M.vec (pack v y)⟫_ℂ =
      ⟪M.vec (pack u x), vary M (δ α) (pack v y)⟫_ℂ := by
  have p := h _ _ (repack ha (o.par ∘ u)) hb (δ α) ⟨α,.inl rfl⟩
  rw [mirrored,PointModel.join,show wardSum o G (δ α) (pack (Fin.append (mirror o.star (o.par ∘ u)) v) (Fin.append (mirror flip x) y)) = _ from Words.wardPack o G (δ α) _ _,
    Words.total,Fin.sum_univ_add] at p
  have hp := inj_pair o ha hb
  conv at p => lhs; lhs; rw [← Equiv.sum_comp (Fin.revPerm (n := k))]
  simp only [Fin.revPerm_apply,hit_left r _ u v hp,hit_right r _ u v hp,Finset.sum_neg_distrib] at p
  rw [vary_pack,vary_pack,sum_inner,inner_sum]
  simp only [fun i => gram_pack M (repack ha (hit o (o.adjointVariation (δ α)) i u)) hb,
    fun i => gram_pack M ha (repack hb (hit o (δ α) i v))]
  exact neg_add_eq_zero.mp p

structure Charges (X : Set (List Space)) (δ : Fin 2 → Module.End ℂ V) where
  Q : Fin 2 → Module.End ℂ M.H
  R : Fin 2 → Module.End ℂ M.H
  q : ∀ α a, InClass X a → Q α (M.vec a) = vary M (δ α) a
  adj : ∀ α a, InClass X a → R α (M.vec a) = vary M (o.adjointVariation (δ α)) a
  pair : ∀ α {x y}, x ∈ domain M X → y ∈ domain M X → ⟪R α x,y⟫_ℂ = ⟪x,Q α y⟫_ℂ

lemma charges (r : RightAngles o G) (h : Identities o G δ X) : Nonempty (Charges M X δ) := by
  have e (α) (a b : PWord V) (ha : InClass X a) (hb : InClass X b) :
      ⟪vary M (o.adjointVariation (δ α)) a,M.vec b⟫_ℂ = ⟪M.vec a,vary M (δ α) b⟫_ℂ := by
    simpa only [unpack] using adj_pack M r h α (u := pv a) (v := pv b) (x := px a) (y := px b)
      (by rwa [unpack]) (by rwa [unpack])
  choose Q hQ using fun α => descend M X _ _ (vary_mem M (δ α)) (e α)
  choose R hR using fun α => descend M X _ (vary M (δ α)) (vary_mem M (o.adjointVariation (δ α))) (by
    intro a b ha hb
    simpa only [inner_conj_symm] using congrArg (conj : ℂ → ℂ) (e α b a hb ha).symm)
  refine ⟨⟨Q,R,hQ,hR,fun α _ _ hx hy => extend_pair M ?_ hx hy⟩⟩
  intro a b ha hb
  rw [hR _ _ ha,hQ _ _ hb]
  exact e _ _ _ ha hb

end ClassSpace
end
end TargetReconstruction.Cone


/-! The diagonal of the double Ward sum translates one label. The off-diagonal terms cancel in pairs. -/

namespace TargetReconstruction.Cone
open Complex Filter Paper Function
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
noncomputable section
namespace ClassSpace
open PointModel
attribute [local instance] Model.normed Model.inner Model.complete

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
    {d : Fin 4 → Module.End ℂ V} (M : Model o G d) {X : Set (List Space)}

open Flux (hit)
open Words (Same twice eqG mirror)
variable {k : ℕ} {u : Fin k → V} {x : Fin k → Space}

lemma slot (hu : InClass X (pack u x)) (i : Fin k) :
    ∃ F : V →ₗ[ℂ] M.H, (∀ v, F v = M.vec (pack (update u i v) x)) ∧
      ∀ v, IsNull G v → F v = 0 := by
  let f := fun v => M.vec (pack (update u i v) x)
  have mem (v) : f v ∈ domain M X := gen M (repack hu _)
  have pair (a : PWord V) (ha : InClass X a) :
      ∃ L : V →ₗ[ℂ] ℂ, (∀ v, ⟪M.vec a,f v⟫_ℂ = L v) ∧ ∀ v, IsNull G v → L v = 0 := by
    have h : InClass X (pack (pv a) (px a)) := by rwa [unpack]
    refine ⟨(G _ (Fin.append (mirror flip (px a)) x)).toLinearMap
      (Fin.append (mirror o.star (pv a)) u) (i.natAdd a.length), fun v => ?_, fun v hv => hv _ _ _ _ (inj_pair o h hu)⟩
    have e := gram_pack M h (repack hu (update u i v))
    rw [unpack,upd_append] at e
    exact e
  refine ⟨{toFun := f, map_add' := ?_, map_smul' := ?_}, fun _ => rfl, fun v hv => ?_⟩
  · intro a b
    refine test M (mem _) ((domain M X).add_mem (mem _) (mem _)) fun w hw => ?_
    obtain ⟨L,h,_⟩ := pair w hw
    rw [inner_add_right,h,h,h,map_add]
  · intro c a
    refine test M (mem _) ((domain M X).smul_mem c (mem _)) fun w hw => ?_
    obtain ⟨L,h,_⟩ := pair w hw
    rw [inner_smul_right,h,h,map_smul,smul_eq_mul,RingHom.id_apply]
  · refine test M (mem v) (Submodule.zero_mem _) fun w hw => ?_
    obtain ⟨L,h,h'⟩ := pair w hw
    exact (h v).trans ((h' v hv).trans (inner_zero_right _).symm)

lemma cancel {B C : Module.End ℂ V} (hB : VarLaws o G d B)
    (hu : InClass X (pack u x)) {i j : Fin k} (h : i < j) :
    M.vec (pack (hit o B i (hit o C j u)) x) + M.vec (pack (hit o C j (hit o B i u)) x) = 0 := by
  let a := hit o B i (hit o C j u)
  obtain ⟨F,hF,nF⟩ := slot M (repack hu a) i
  have e : hit o C j (hit o B i u) = update a i (o.par (B (u i))) := by
    funext m
    rcases lt_trichotomy m i with hm|rfl|hm
    · simp [hit,a,hm,hm.trans h,hm.ne]
    · simp [hit,h]
    · simp [a,hit,hm.ne',not_lt.mpr hm.le]
  have z := nF _ (hB.odd (u i))
  rw [map_add,hF,hF,add_comm] at z
  have e' : update a i (B (o.par (u i))) = a := by
    simpa only [show a i = B (o.par (u i)) by simp [a,hit,h]] using update_eq_self i a
  rw [e'] at z
  rw [e]
  exact z

variable {δ : Fin 2 → Module.End ℂ V} {j : (Field → ℂ) →ₗ[ℂ] V} {z y w : ℂ}
    (l : LabelLaws G j d δ (fun α => o.adjointVariation (δ α)) z y w)
    (v : ∀ D, IsVar o δ D → VarLaws o G d D)

lemma double (B C : Module.End ℂ V) (i : Fin k) (u : Fin k → V) :
    hit o B i (hit o C i u) = update u i (B (C (u i))) := by
  funext m
  rcases lt_trichotomy m i with hm|rfl|hm
  · simp [hit,hm,twice,hm.ne]
  · simp [hit]
  · simp [hit,hm.ne',not_lt.mpr hm.le]

def phase (μ : Fin 4) : ℂ := if μ = 3 then 1 else -I

include l v in
lemma anti_word (A : Generators M) (P : Charges M X δ) (α β : Fin 2) (hu : InClass X (pack u x)) :
    P.Q α (P.R β (M.vec (pack u x))) + P.R β (P.Q α (M.vec (pack u x))) =
      (2:ℂ) • ∑ μ, (sigma μ α β * phase μ) • A.D μ (M.vec (pack u x)) := by
  rw [P.adj _ _ hu,P.q _ _ hu,vary_pack,vary_pack,map_sum,map_sum]
  simp only [fun i => P.q α _ (repack hu (hit o (o.adjointVariation (δ β)) i u)),
    fun i => P.adj β _ (repack hu (hit o (δ α) i u)),vary_pack,fun μ => A.act μ _ hu.1,diff_pack]
  conv_lhs => lhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  simp only [Finset.smul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib,Finset.sum_eq_single i]
  · rw [double,double]
    obtain ⟨F,e,h⟩ := slot M hu i
    have he := h _ (l.algebra α β (u i))
    rw [map_sub,sub_eq_zero,map_add,map_smul,map_sum] at he
    simp only [map_smul] at he
    simpa only [Finset.smul_sum,e,phase] using he
  · intro m _ hm
    rcases lt_or_gt_of_ne hm with h|h
    · rw [add_comm]
      exact cancel M (v _ ⟨β,.inr rfl⟩) hu h
    · exact cancel M (v _ ⟨α,.inl rfl⟩) hu h
  · simp

end ClassSpace
end
end TargetReconstruction.Cone
