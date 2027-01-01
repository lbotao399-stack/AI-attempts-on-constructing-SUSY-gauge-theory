import TargetReconstruction.Cone.Star

namespace TargetReconstruction.Cone
open Matrix Complex MeasureTheory Filter Paper Function
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
noncomputable section
namespace Words
variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
    {k : ℕ} {x : Fin k → Space} {u : Fin k → V} {i j : Fin k}

open Flux (hit)
variable {d : Fin 4 → Module.End ℂ V} {D : Module.End ℂ V} {y : Fin k → Space}

def oddPart (o : Ops V) (D : Module.End ℂ V) : Module.End ℂ V :=
  (2:ℂ)⁻¹ • (D - o.par.comp (D.comp o.par))

theorem oddPart_odd (o : Ops V) (D : Module.End ℂ V) (v : V) :
    o.par (oddPart o D v) = -oddPart o D (o.par v) := by
  simp [oddPart,twice,← smul_neg]

theorem oddPart_eq (L : VarLaws o G d D) (v : V) : Same G (oddPart o D v) (D v) := by
  apply same_iff.mpr
  intro k i u x hx
  have e := eqSlot (oddEq L (o.par v)) hx i u
  rw [twice,MultilinearMap.map_update_neg] at e
  simp only [oddPart,LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    MultilinearMap.map_update_smul, MultilinearMap.map_update_sub, smul_eq_mul,e]
  ring

theorem total_odd (L : VarLaws o G d D) (hx : Injective x) (u : Fin k → V) :
    total o G (oddPart o D) x u = total o G D x u := by
  refine Finset.sum_congr rfl fun i _ => eqG hx fun n => ?_
  by_cases h : n = i
  · subst n
    simp only [hit,lt_self_iff_false,if_false,if_true]
    exact oddPart_eq L _
  simp only [hit,h,if_false]
  exact Same.refl _

-- The adjacent exchange proof is adapted from FluxInputs.EndsSwap.
set_option maxHeartbeats 700000 in
/-- Swapping before or after a variation gives the same correlation. -/
theorem cross_hit (E : RightAngles o G) (hy : Injective y) (ij : i.val + 1 = j.val)
    (hd : ∀ v, o.par (D v) = -D (o.par v)) (u : Fin k → V) (b : Bool)
    (hu : grade o b (u i)) (n : Fin k) :
    G k y (hit o D n u) = G k (y ∘ Equiv.swap i j)
      (hit o D (Equiv.swap i j n) (update u j (twist o b (u j)) ∘ Equiv.swap i j)) := by
  have ne : i ≠ j := by omega
  have lt : i < j := Fin.lt_def.mpr ij.le
  have nlt := not_lt.mpr lt.le
  let t := if n = i then !b else b
  have h : grade o t (hit o D n u i) := by
    by_cases e : n = i
    · subst n
      cases b <;> simp [grade] at hu <;> simp [grade,t,hit,hd,hu]
    by_cases q : i < n
    · cases b <;> simp [grade] at hu <;> simp [grade,t,hit,e,q,hu]
    simpa [t,hit,e,Ne.symm e,q] using hu
  rw [cross E hy ij _ _ h]
  let σ := Equiv.swap i j
  let v := update (hit o D n u) j (twist o t (hit o D n u j)) ∘ σ
  let w := hit o D (σ n) (update u j (twist o b (u j)) ∘ σ)
  change G k (y ∘ σ) v = G k (y ∘ σ) w
  have away (m : Fin k) (mi : m ≠ i) (mj : m ≠ j) : v m = w m := by
    simp only [v,w,σ,Function.comp_apply,Equiv.swap_apply_of_ne_of_ne mi mj,update_of_ne mj,
      hit,Equiv.swap_apply_def]
    split_ifs <;> first | rfl | omega
  by_cases q : n = j ∧ b = true
  · obtain ⟨rfl,rfl⟩ := q
    have h₁ : v i = -w i := by simp [v,w,σ,t,ne.symm,hit,twist,hd]
    have h₂ : v n = -w n := by
      simp [grade] at hu
      simp [v,w,σ,ne,hit,lt,nlt,ne.symm,hu]
    have e : v = update (update w i (-w i)) n (-w n) := by
      funext m
      by_cases a : m = i
      · simp [a,ne,h₁]
      by_cases d : m = n
      · simp [d,h₂]
      simp [a,d,away m a d]
    rw [e,MultilinearMap.map_update_neg, update_comm ne,MultilinearMap.map_update_neg,
      update_eq_self, update_eq_self,neg_neg]
  congr 1
  funext m
  by_cases a : m = i
  · subst m
    by_cases e : n = i
    · subst n
      cases b <;> simp [v,w,σ,t,hit,twist,lt,ne.symm,nlt,twice]
    by_cases f : n = j
    · subst n
      have : b = false := by cases b <;> simp_all
      simp [v,w,σ,t,hit,twist,this,ne.symm]
    cases b <;> simp [v,w,σ,t,hit,twist,e,Ne.symm f,Equiv.swap_apply_of_ne_of_ne e f] <;>
      split_ifs <;> first | rfl | omega
  by_cases d : m = j
  · subst m
    by_cases e : n = i
    · subst n; simp [v,w,σ,hit,ne]
    by_cases f : n = j
    · subst n
      have : b = false := by cases b <;> simp_all
      simp [this,grade] at hu
      simp [v,w,σ,hit,ne,lt,nlt,ne.symm,hu]
    simp [v,w,σ,hit,ne,Ne.symm e,Ne.symm f,Equiv.swap_apply_of_ne_of_ne e f]
    split_ifs <;> first | rfl | omega
  exact away m a d


theorem totalAdd (o : Ops V) (G : Points V) (D : Module.End ℂ V) (x : Fin k → Space)
    (u : Fin k → V) (i : Fin k) (a b : V) :
    total o G D x (update u i (a+b)) = total o G D x (update u i a) + total o G D x (update u i b) := by
  unfold total
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  let f (v : V) := if i < n then o.par v else if i = n then D v else v
  have e (v : V) : hit o D n (update u i v) = update (hit o D n u) i (f v) := by
    funext j
    by_cases h : j = i <;> simp [h,hit,f]
  rw [e,e,e,show f (a+b) = f a + f b by unfold f; split_ifs <;> simp, MultilinearMap.map_update_add]

theorem totalSwap (E : RightAngles o G) (hx : Injective x) (ij : i.val + 1 = j.val)
    (hd : ∀ v, o.par (D v) = -D (o.par v))
    (h : ∀ v, total o G D (x ∘ Equiv.swap i j) v = 0) (u : Fin k → V) :
    total o G D x u = 0 := by
  have e (v : Fin k → V) (b : Bool) (hv : grade o b (v i)) : total o G D x v = 0 := by
    rw [← h (update v j (twist o b (v j)) ∘ Equiv.swap i j)]
    unfold total
    rw [← Equiv.sum_comp (Equiv.swap i j) (fun n => G k (x ∘ Equiv.swap i j)
      (hit o D n (update v j (twist o b (v j)) ∘ Equiv.swap i j)))]
    exact Finset.sum_congr rfl fun n _ => cross_hit E hx ij hd v b hv n
  simpa using splitGrade o (fun a => total o G D x (update u i a)) (totalAdd o G D x u i)
    (fun a b ha => e _ b (by simpa using ha)) (u i)

end Words
open Words

/-- Extend the Ward identity by adjacent swaps and continuity in the times. -/
theorem orderNode : OrderNode := by
  intro V _ _ o G d D E L n h w hn hw
  subst n
  let x := fun i => (w.get i).2
  have hx : Injective x := inj w hw
  change total o G D x (fun i => (w.get i).1) = 0
  rw [← total_odd L hx]
  refine extend (fun y : Fin w.length → Space => ∀ u, total o G (oddPart o D) y u = 0)
    ?_ (fun _ hy _ _ ij => totalSwap E hy ij (oddPart_odd o D)) ?_ hx _
  · intro y hy v
    have hi : Injective y := fun _ _ e => hy.injective (congrArg (fun p : Space => p 3) e)
    rw [total_odd L hi,← wardPack]
    exact h _ (List.length_ofFn) (List.pairwise_ofFn.mpr fun _ _ hij => hy hij)
  intro z hz y ht he u
  have c : ContinuousAt (fun z => total o G (oddPart o D) z u) z := by
    unfold total
    generalize (Finset.univ : Finset (Fin w.length)) = s
    induction s using Finset.induction_on with
    | empty => simp [continuousAt_const]
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (cont E hz _).add ih
  exact tendsto_nhds_unique_of_eventuallyEq (c.tendsto.comp ht) tendsto_const_nhds
    (he.mono fun _ e => e u)

end
end TargetReconstruction.Cone
