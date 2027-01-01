import TargetReconstruction.FluxInputs.Nodes
import TargetReconstruction.Root.AlgebraBracket

namespace TargetReconstruction.Flux.Ends
open Complex MeasureTheory Filter Paper Function
open scoped Topology ContDiff SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {T : Theory V}
  {G : Points V} {k : ℕ} {D : Module.End ℂ V}

open Algebra
variable {i j : Fin k} {y : Fin k → Space}

/-- Only an odd left neighbour changes the right label. -/
def twist (o : Ops V) (b : Bool) (v : V) := if b then o.par v else v

/-- The sign of a homogeneous element is encoded by its oddness. -/
def grade (o : Ops V) (b : Bool) (v : V) := o.par v = if b then -v else v

/-- An adjacent swap with a homogeneous field acts by parity on the other field. -/
theorem cross (E : Euclidean o G) (hy : Injective y) (ij : i.val + 1 = j.val)
    (v : Fin k → V) (b : Bool) (hv : grade o b (v i)) :
    G k y v = G k (y ∘ Equiv.swap i j)
      (update v j (twist o b (v j)) ∘ Equiv.swap i j) := by
  cases b
  · simp only [twist, Bool.false_eq_true, if_false, update_eq_self]
    exact (E.even k i j ij v y hy hv).symm
  have ne : i ≠ j := by omega
  have sw (x : V) : update v j x ∘ Equiv.swap i j = update (v ∘ Equiv.swap i j) i x := by
    funext n
    by_cases e : n = i
    · simp [e]
    have h : Equiv.swap i j n ≠ j := fun a => e ((Equiv.swap i j).injective (a.trans (by simp)))
    simp [e,h]
  let u := update v j (v j + o.par (v j))
  let w := update v j (v j - o.par (v j))
  have a := E.even k i j ij (u ∘ Equiv.swap i j) (y ∘ Equiv.swap i j)
    (hy.comp (Equiv.swap _ _).injective) (by simp [u, par_twice, add_comm])
  have c := E.odd k i j ij w y hy (by simpa [w,ne] using (show o.par (v i) = -v i from hv))
    (by simp [w, par_twice])
  have ss : Equiv.swap i j ∘ Equiv.swap i j = id := by ext; simp
  rw [comp_assoc,comp_assoc,ss,comp_id,comp_id] at a
  have e : update (v ∘ Equiv.swap i j) i (v j) = v ∘ Equiv.swap i j := by simp
  simp only [u,w,twist,if_true,sw,MultilinearMap.map_update_add,MultilinearMap.map_update_sub,
    update_eq_self,e] at a c ⊢
  linear_combination (a + c) / 2

/-- Swapping before or after a variation gives the same correlation. -/
theorem cross_hit (E : Euclidean o G) (hy : Injective y) (ij : i.val + 1 = j.val)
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
    simp only [v,w,σ,comp_apply,Equiv.swap_apply_of_ne_of_ne mi mj,update_of_ne mj,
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
      cases b <;> simp [v,w,σ,t,hit,twist,lt,ne.symm,nlt,par_twice]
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

end
end TargetReconstruction.Flux.Ends
