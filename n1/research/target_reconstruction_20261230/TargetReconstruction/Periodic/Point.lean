import TargetReconstruction.Periodic.PointTransfer

/-! # Point identities and adjoints of null labels -/

namespace TargetReconstruction.Periodic
open Matrix Complex MeasureTheory Filter Paper TargetReconstruction
open scoped Topology ContDiff SchwartzMap ComplexConjugate
noncomputable section

namespace Point
variable {V : Type}

variable [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
    {d : ℕ → ℝ} {S : ℕ → Word V → ℂ} {k : ℕ} {y : Fin k → Space}

theorem double_null (p : PeriodicLaws o d S) (q : SmoothLimit G S) (v : V) :
    IsNull G (o.star (o.star v) - v) := by
  intro k i w y hy
  let u := Function.update w i (o.star (o.star v) - v)
  refine extend (.refl ℝ Space) y (H := fun _ => 0) (cont q u hy) continuousAt_const ?_
  intro x hx _
  refine transfer p q u u hx hx (fun _ => 0) continuous_const ?_
  intro r _ n hn
  have hm : (o.star (o.star v) - v,test r (x i)) ∈ smear r x u :=
    List.mem_ofFn.mpr ⟨i,by simp [u]⟩
  obtain ⟨a,b,he⟩ := List.append_of_mem hm
  rw [he] at hn ⊢
  exact p.star_star n v a b _ hn

/-- The adjoint of a label turned by a right angle. -/
theorem star_turn (p : PeriodicLaws o d S) (q : SmoothLimit G S) {A B A' B' : SL2}
    (h : RightAngle A B) (ha : IsConj B A') (hb : IsConj A B') (v : V) :
    IsNull G (o.star (o.rot (A,B) v) - o.rot (A',B') (o.star v)) := by
  intro k i w y hy
  let u := Function.update w i (o.star (o.rot (A,B) v) - o.rot (A',B') (o.star v))
  refine extend (.refl ℝ Space) y (H := fun _ => 0) (cont q u hy) continuousAt_const ?_
  intro x hx _
  refine transfer p q u u hx hx (fun _ => 0) continuous_const ?_
  intro r _ n hn
  have hm : (o.star (o.rot (A,B) v) - o.rot (A',B') (o.star v),test r (x i)) ∈ smear r x u :=
    List.mem_ofFn.mpr ⟨i,by simp [u]⟩
  obtain ⟨a,b,he⟩ := List.append_of_mem hm
  rw [he] at hn ⊢
  exact p.star_rot n A B A' B' h ha hb v a b _ hn

def reflectedPoints (y : Fin k → Space) := fun i : Fin k => mirror 3 (y i.rev)

theorem reflected_distinct (h : Distinct y) : Distinct (reflectedPoints y) := by
  intro i j e
  apply Fin.rev_injective
  apply h
  simpa [reflectedPoints,mirror_apply] using e

theorem smear_reflected (o : Ops V) (v : Fin k → V) (y : Fin k → Space)
    {r : ℝ} (hr : 0 < r) :
    Reflected o (smear r y v)
      (smear r (reflectedPoints y) (fun i => o.star (v i.rev))) := by
  simp only [Reflected,smear,List.ofFn_eq_map,← List.map_reverse,List.finRange_reverse,
    List.map_map,List.forall₂_map_left_iff,List.forall₂_map_right_iff,
    Function.comp_apply,Fin.rev_rev,reflectedPoints]
  refine List.forall₂_same.mpr fun i _ => ⟨rfl,fun x => ?_⟩
  simp [test_apply hr,flip_eq_mirror,rho,raw,← map_sub]

theorem real_points (p : PeriodicLaws o d S) (q : SmoothLimit G S)
    (v : Fin k → V) (hy : Distinct y) :
    G k (reflectedPoints y) (fun i => o.star (v i.rev)) = conj (G k y v) := by
  let u := fun i : Fin k => o.star (v i.rev)
  have hy' := reflected_distinct hy
  refine tendsto_nhds_unique_of_eventuallyEq (limit q.smooth u (inj hy'))
    (continuous_conj.continuousAt.tendsto.comp (limit q.smooth v (inj hy))) ?_
  filter_upwards [smear_timed v hy,smear_timed u hy',self_mem_nhdsWithin] with r h h' hr
  exact real_timed p q h h' (smear_reflected o v y hr)

/-- In the reflected slot the double adjoint can be replaced by the original null label. -/
theorem null_star (p : PeriodicLaws o d S) (q : SmoothLimit G S) (v : V)
    (hv : IsNull G v) : IsNull G (o.star v) := by
  intro k i w y hy
  let u := Function.update w i (o.star v)
  refine extend (.refl ℝ Space) y (H := fun _ => 0) (cont q u hy) continuousAt_const ?_
  intro x hx _
  let z := fun j : Fin k => o.star (u j.rev)
  have hi := inj (reflected_distinct hx)
  have hz := double_null p q v k i.rev z (reflectedPoints x) hi
  rw [MultilinearMap.map_update_sub,hv k i.rev z _ hi,sub_zero] at hz
  have e : o.star (o.star v) = z i.rev := by simp [z,u]
  rw [e,Function.update_eq_self] at hz
  have hr := real_points p q u hx
  exact (map_eq_zero_iff _ (starRingEnd ℂ).injective).mp (hr.symm.trans hz)

end Point

theorem pointNode : PointNode := by
  intro V _ _ o G d S p q l
  refine ⟨?_,?_,?_,?_,?_,Point.null_star p q,Point.double_null p q,
    fun _ _ _ _ h a b v => Point.star_turn p q h a b v⟩
  · intro y v
    refine tendsto_nhds_unique_of_eventuallyEq
      (Point.limit q.smooth v (y := y) (Function.injective_of_subsingleton _)) tendsto_const_nhds ?_
    exact .of_forall fun r => by simpa [Point.smear] using l.empty
  · intro k i j hij v y hy he
    refine Point.swap p q hij v hy id continuous_id ?_
    intro n u w a b hn ha _
    exact p.even n u w a b hn (by rw [ha,he])
  · intro k i j hij v y hy he hf
    refine Point.swap p q hij v hy Neg.neg continuous_neg ?_
    intro n u w a b hn ha hb
    exact p.odd n u w a b hn (by rw [ha,he]) (by rw [hb,hf])
  · intro k a y v hy
    exact Point.translate p q a v hy
  · intro k A B h y y' hy he v
    exact Point.rotate p q h hy he v

end
end TargetReconstruction.Periodic
