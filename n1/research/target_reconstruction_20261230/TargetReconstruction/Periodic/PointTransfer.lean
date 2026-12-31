import TargetReconstruction.Periodic.PointValue
import TargetReconstruction.Periodic.PointBump
import TargetReconstruction.Periodic.PointGeometry

/-! # Transfer of identities to point configurations -/

namespace TargetReconstruction.Periodic
open Matrix Complex MeasureTheory Filter Paper TargetReconstruction
open scoped Topology ContDiff SchwartzMap ComplexConjugate
noncomputable section

namespace Point
variable {V : Type}

variable {k : ℕ} {y y' : Fin k → Space}

theorem smear_timed (v : Fin k → V) (hy : Distinct y) :
    ∀ᶠ r in 𝓝[>] 0, Timed (smear r y v) := by
  have hs : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ i j, i < j → 2*r < |y i 3 - y j 3| := by
    simp only [eventually_all]
    intro i j hij
    have hp := abs_pos.mpr (sub_ne_zero.mpr (hy.ne hij.ne))
    filter_upwards [Ioo_mem_nhdsGT (half_pos hp)] with r hr
    linarith [hr.2]
  filter_upwards [hs,self_mem_nhdsWithin] with r h hr
  change 0 < r at hr
  refine ⟨?_,List.pairwise_ofFn.mpr ?_⟩
  · intro e he
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp he
    change HasCompactSupport ⇑(test r (y i))
    rw [show ⇑(test r (y i)) = fun x => (rho r (y i) x : ℂ) from funext (test_apply hr _)]
    exact compact hr _
  · intro i j hij
    rcases lt_abs.mp (h i j hij) with h|h
    · left; intro x hx z hz
      linarith [(abs_le.mp (test_dist hr (a := y i) hx)).1,
        (abs_le.mp (test_dist hr (a := y j) hz)).2]
    · right; intro x hx z hz
      linarith [(abs_le.mp (test_dist hr (a := y i) hx)).2,
        (abs_le.mp (test_dist hr (a := y j) hz)).1]

theorem ofFn_rel {R : V × Test → V × Test → Prop} {a b : Fin k → V × Test}
    (h : ∀ i, R (a i) (b i)) : List.Forall₂ R (List.ofFn a) (List.ofFn b) := by
  rw [List.ofFn_eq_map,List.ofFn_eq_map,List.forall₂_map_left_iff,List.forall₂_map_right_iff]
  exact List.forall₂_same.mpr fun i _ => h i

/-- Split off an adjacent pair in a list indexed by a finite interval. -/
theorem adjacent {i j : Fin k} (h : i.val + 1 = j.val) (f : Fin k → V) :
    ∃ u w, List.ofFn f = u ++ f i :: f j :: w ∧
      List.ofFn (f ∘ Equiv.swap i j) = u ++ f j :: f i :: w := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    cases i using Fin.cases with
    | zero =>
      cases k with
      | zero => omega
      | succ k =>
        have hj : j = (0 : Fin (k+1)).succ := by apply Fin.ext; simpa using h.symm
        subst j
        refine ⟨[],List.ofFn (fun n : Fin k => f n.succ.succ),?_,?_⟩
        · rw [List.ofFn_succ,List.ofFn_succ]; rfl
        · rw [List.ofFn_succ,List.ofFn_succ]
          simp only [Function.comp_apply,Equiv.swap_apply_left,Equiv.swap_apply_right,List.nil_append]
          congr 2
    | succ i =>
      cases j using Fin.cases with
      | zero => simp at h
      | succ j =>
        obtain ⟨u,w,h1,h2⟩ := ih (i := i) (j := j) (by simpa using h) (f ∘ Fin.succ)
        refine ⟨f 0 :: u,w,?_,?_⟩
        · rw [List.ofFn_succ]; exact congrArg (f 0 :: ·) h1
        · rw [List.ofFn_succ,Function.comp_apply,Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero i).symm (Fin.succ_ne_zero j).symm]
          have e : (fun n => (f ∘ Equiv.swap i.succ j.succ) n.succ) =
              (f ∘ Fin.succ) ∘ Equiv.swap i j := by
            funext n
            by_cases a : n = i
            · simp [a]
            by_cases b : n = j
            · simp [b]
            rw [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne (by simpa using a) (by simpa using b),
              Function.comp_apply,Equiv.swap_apply_of_ne_of_ne a b]; rfl
          rw [e,h2]; rfl

variable [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
    {d : ℕ → ℝ} {S : ℕ → Word V → ℂ}

theorem cont (q : PointLimit o G S) (v : Fin k → V) (hy : Function.Injective y) :
    ContinuousAt (fun x => G k x v) y :=
  (q.smooth k v).continuousOn.continuousAt ((inj_open k).mem_nhds hy)

/-- First take the limit of periods, then shrink the supports. -/
theorem transfer (p : PeriodicLaws o d S) (q : PointLimit o G S)
    (v v' : Fin k → V) (hy : Distinct y) (hy' : Distinct y')
    (F : ℂ → ℂ) (hf : Continuous F)
    (h : ∀ r > 0, ∀ i, Separate (d i) (smear r y v) →
      S i (smear r y' v') = F (S i (smear r y v))) :
    G k y' v' = F (G k y v) := by
  refine tendsto_nhds_unique_of_eventuallyEq (limit q.smooth v' (inj hy'))
    (hf.continuousAt.tendsto.comp (limit q.smooth v (inj hy))) ?_
  filter_upwards [smear_timed v hy,smear_timed v' hy',self_mem_nhdsWithin] with r h1 h2 hr
  refine tendsto_nhds_unique_of_eventuallyEq (q.limit _ h2)
    (hf.continuousAt.tendsto.comp (q.limit _ h1)) ?_
  filter_upwards [separate p.periods h1] with i hi
  exact h r hr i hi

theorem swap (p : PeriodicLaws o d S) (q : PointLimit o G S)
    {i j : Fin k} (hij : i.val + 1 = j.val) (v : Fin k → V) (hy : Function.Injective y)
    (F : ℂ → ℂ) (hf : Continuous F)
    (h : ∀ n u w (e f : V × Test), Separate (d n) (u ++ e :: f :: w) →
      e.1 = v i → f.1 = v j → S n (u ++ f :: e :: w) = F (S n (u ++ e :: f :: w))) :
    G k (y ∘ Equiv.swap i j) (v ∘ Equiv.swap i j) = F (G k y v) := by
  let s := Equiv.swap i j
  refine extend (.refl ℝ Space) y (F := fun x => G k (x ∘ s) (v ∘ s))
    (H := fun x => F (G k x v)) ?_ (hf.continuousAt.comp (cont q v hy)) ?_
  · exact (cont q _ (hy.comp s.injective)).comp (f := fun x => x ∘ s) ((continuous_pi fun i => continuous_apply (s i)).continuousAt)
  intro x hx _
  refine transfer p q _ _ hx (show Distinct (x ∘ s) from hx.comp s.injective) F hf ?_
  intro r _ n hn
  obtain ⟨u,w,ha,hb⟩ := adjacent hij (fun i => (v i,test r (x i)))
  rw [smear,ha] at hn
  change S n (List.ofFn ((fun i => (v i,test r (x i))) ∘ Equiv.swap i j)) = _
  rw [hb,smear,ha]
  exact h n _ _ _ _ hn rfl rfl

theorem translate (p : PeriodicLaws o d S) (q : PointLimit o G S) (a : Space)
    (v : Fin k → V) (hy : Function.Injective y) : G k (fun j => y j + a) v = G k y v := by
  have hi : Function.Injective (fun j => y j + a) := fun _ _ e => hy (add_right_cancel e)
  refine extend (.refl ℝ Space) y (F := fun x => G k (fun i => x i + a) v)
    ?_ (cont q v hy) ?_
  · exact (cont q v hi).comp (f := fun (x : Fin k → Space) i => x i + a) ((continuous_pi fun i => (continuous_apply i).add continuous_const).continuousAt)
  intro x hx _
  have ht : Distinct (fun i => x i + a) := by
    intro i j e
    apply hx
    simpa using e
  refine transfer p q v v hx ht id continuous_id ?_
  intro r hr i hi
  apply p.translation i a _ _ hi
  apply ofFn_rel
  intro j
  exact ⟨rfl,fun z => by simp [test_apply hr,rho]⟩

theorem rotate (p : PeriodicLaws o d S) (q : PointLimit o G S) {A B : SL2}
    (h : RightAngle A B) (hy : Function.Injective y)
    (he : ∀ j, quaternion (y' j) = A.val * quaternion (y j) * B.valᵀ) (v : Fin k → V) :
    G k y' (fun j => o.rot (A,B) (v j)) = G k y v := by
  obtain ⟨L,hL⟩ := turn h
  have eq : y' = L ∘ y := funext fun j => (hL _ _).mp (he j)
  rw [eq]
  let v' := fun j => o.rot (A,B) (v j)
  refine extend L y (F := fun x => G k (L ∘ x) v') ?_ (cont q v hy) ?_
  · exact (cont q v' (L.injective.comp hy)).comp (f := fun x => L ∘ x) ((continuous_pi fun i => L.continuous.comp (continuous_apply i)).continuousAt)
  intro x hx hx'
  refine transfer p q v v' hx hx' id continuous_id ?_
  intro r hr n hn
  apply p.rotation n A B h _ _ hn
  apply ofFn_rel
  intro j
  refine ⟨rfl,fun a b hab => ?_⟩
  rw [(hL _ _).mp hab]
  simp [test_apply hr,rho,raw,← map_sub]

end Point
end
end TargetReconstruction.Periodic
