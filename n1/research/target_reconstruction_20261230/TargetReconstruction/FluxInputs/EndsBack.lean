import TargetReconstruction.FluxInputs.EndsOrder
import TargetReconstruction.FluxInputs.EndsSwap

namespace TargetReconstruction.Flux.Ends
open Complex MeasureTheory Filter Paper Function
open scoped Topology ContDiff SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {T : Theory V}
  {G : Points V} {k : ℕ} {D : Module.End ℂ V}

/-- Taking twice the odd part of the variation avoids division on labels. -/
def oddPart (o : Ops V) (D : Module.End ℂ V) : Module.End ℂ V :=
  D - o.par.comp (D.comp o.par)

/-- The projected variation exchanges parity exactly. -/
theorem oddPart_par (o : Ops V) (D : Module.End ℂ V) (v : V) :
    o.par (oddPart o D v) = -oddPart o D (o.par v) := by
  simp [oddPart, Algebra.par_twice]

/-- A null discrepancy in the grading disappears from each correlation. -/
theorem twice_sum (hd : ∀ v, IsNull G (o.par (D v) + D (o.par v)))
    (y : Fin k → Space) (hy : Injective y) (u : Fin k → V) :
    ∑ i, G k y (hit o (oddPart o D) i u) = 2 * ∑ i, G k y (hit o D i u) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  let w := hit o D i u
  have self : update w i (D (u i)) = w := by
    have eq : w i = D (u i) := by simp [w,hit]
    rw [← eq,update_eq_self]
  have h := hd (o.par (u i)) k i w y hy
  rw [Algebra.par_twice,MultilinearMap.map_update_add,self] at h
  have e : hit o (oddPart o D) i u = update w i (D (u i) - o.par (D (o.par (u i)))) := by
    funext n
    by_cases a : n = i
    · simp [a,hit,oddPart]
    simp [w,a,hit]
  rw [e,MultilinearMap.map_update_sub,self]
  change _ = 2 * G k y w
  linear_combination -h

/-- The sum is additive in each label. -/
theorem sum_add (o : Ops V) (D : Module.End ℂ V) (G : Points V)
    (y : Fin k → Space) (u : Fin k → V) (i : Fin k) (a b : V) :
    ∑ n, G k y (hit o D n (update u i (a+b))) =
    ∑ n, G k y (hit o D n (update u i a)) + ∑ n, G k y (hit o D n (update u i b)) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  let f := fun v => if i < n then o.par v else if i = n then D v else v
  have h (v : V) : hit o D n (update u i v) = update (hit o D n u) i (f v) := by
    funext m
    by_cases e : m = i <;> simp [hit,f,e]
  have e : f (a+b) = f a + f b := by unfold f; split_ifs <;> simp
  rw [h,h,h,e,MultilinearMap.map_update_add]

/-- The vanishing sum passes through an adjacent exchange by splitting one label into parity parts. -/
theorem swap_step (E : Euclidean o G) (hd : ∀ v, o.par (D v) = -D (o.par v))
    (y : Fin k → Space) (hy : Injective y) (i j : Fin k) (ij : i.val + 1 = j.val)
    (H : ∀ u, ∑ n, G k (y ∘ Equiv.swap i j) (hit o D n u) = 0) (u : Fin k → V) :
    ∑ n, G k y (hit o D n u) = 0 := by
  have aux (v : Fin k → V) (b : Bool) (hv : grade o b (v i)) :
      ∑ n, G k y (hit o D n v) = 0 := by
    rw [← H (update v j (twist o b (v j)) ∘ Equiv.swap i j),
      ← Equiv.sum_comp (Equiv.swap i j)]
    refine Finset.sum_congr rfl fun n _ => ?_
    simpa using cross_hit E hy ij hd v b hv (Equiv.swap i j n)
  have a := aux (update u i (u i + o.par (u i))) false (by simp [grade,Algebra.par_twice,add_comm])
  have c := aux (update u i (u i - o.par (u i))) true (by simp [grade,Algebra.par_twice])
  have h := sum_add o D G y u i (u i + o.par (u i)) (u i - o.par (u i))
  rw [a,c,show u i + o.par (u i) + (u i - o.par (u i)) = u i + u i by abel,
    sum_add, update_eq_self] at h
  linear_combination h / 2

end
end TargetReconstruction.Flux.Ends

namespace TargetReconstruction.Flux
open Ends

/-- The real Ward identity continues to all distinct Euclidean configurations. -/
theorem backNode : BackNode := by
  intro V _ _ o G E T W C D hd H k u y hy
  have hz := sort y (fun x => ∀ v, ∑ i, G k x (hit o (oddPart o D) i v) = 0) hy
    (fun x hx ha v => by rw [twice_sum hd x hx, weakOrder E W C H v x hx ha,mul_zero])
    (swap_step E (oddPart_par o D)) u
  rw [twice_sum hd y hy] at hz
  exact (mul_eq_zero.mp hz).resolve_left (by norm_num)

end TargetReconstruction.Flux
