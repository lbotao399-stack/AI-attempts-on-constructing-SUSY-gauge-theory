import TargetReconstruction.AlgebraFromLower.Nodes

/-! Words with one chosen position and the two tests for a null field. -/

namespace TargetReconstruction.LowerAlgebra
open Complex MeasureTheory Filter Paper TargetReconstruction.Words TargetReconstruction.Lower
open scoped Topology ContDiff
noncomputable section
namespace A_Calc

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V}
  {W : Word V → ℂ} {G : Points V} {k : ℕ}

omit [AddCommGroup V] [Module ℂ V] in
theorem slot (u u' : Word V) (a : V) (f : Test) :
    ∃ (n : ℕ) (i : Fin n) (v : Fin n → V) (g : Fin n → Test),
      v i = a ∧ g i = f ∧ ∀ b h, word (Function.update v i b) (Function.update g i h) =
        u ++ (b,h) :: u' := by
  let w := u ++ (a,f) :: u'
  let i : Fin w.length := ⟨u.length, by simp [w]⟩
  have hi : w.get i = (a,f) := by
    simp [List.get_eq_getElem, w, i, List.getElem_append_right]
  refine ⟨w.length, i, fun j => (w.get j).1, fun j => (w.get j).2,
    congrArg Prod.fst hi, congrArg Prod.snd hi, fun b h => ?_⟩
  have he : w.set i.val (b,h) = u ++ (b,h) :: u' := by simp [w, i]
  rw [← he]
  apply List.ext_getElem (by simp [word])
  intro j hj hj'
  simp only [word, List.getElem_ofFn, Function.update_apply, List.getElem_set,
    List.get_eq_getElem, Fin.ext_iff]
  by_cases e : j = i.val <;> simp [e, Ne.symm]

theorem evalWord (s : Smooth W G) {v : Fin k → V} {g : Fin k → Test}
    (h : Disjoined (word v g)) :
    W (word v g) = ∫ x : Fin k → Space, (∏ j, g j (x j)) * G k x v :=
  (s.value _ h).trans (Periodic.Point.value_fn _ _)

omit [AddCommGroup V] [Module ℂ V] in
theorem labels (v' : Fin k → V) {v : Fin k → V} {g : Fin k → Test}
    (h : Disjoined (word v g)) : Disjoined (word v' g) := by
  refine ⟨?_, List.pairwise_ofFn.mpr fun {_ _} hij => List.pairwise_ofFn.mp h.2 hij⟩
  intro e he
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp he
  exact Assembly.compact h i

theorem zero (s : Smooth W G) (a : V) (ha : IsNull G a)
    (u u' : Word V) (f : Test) (h : Disjoined (u ++ (a,f) :: u')) :
    W (u ++ (a,f) :: u') = 0 := by
  obtain ⟨k,i,v,g,rfl,rfl,hw⟩ := slot u u' a f
  have e := hw (v i) (g i)
  rw [Function.update_eq_self, Function.update_eq_self] at e
  rw [← e] at h ⊢
  rw [evalWord s h]
  apply integral_eq_zero_of_ae
  refine .of_forall fun x => ?_
  change (∏ j, g j (x j)) * G k x v = 0
  by_cases hp : (∏ j, g j (x j)) = 0
  · rw [hp, zero_mul]
  have hn := ha k i v x (Assembly.injective h (Assembly.mem_box hp))
  rw [Function.update_eq_self] at hn
  rw [hn, mul_zero]

theorem isNull (s : Smooth W G) (a : V)
    (h : ∀ (u u' : Word V) (f : Test), Disjoined (u ++ (a,f) :: u') →
      W (u ++ (a,f) :: u') = 0) : IsNull G a := by
  intro k i v x hx
  refine tendsto_nhds_unique_of_eventuallyEq
    (Periodic.Point.limit (G := G) s.smooth (Function.update v i a) hx) tendsto_const_nhds ?_
  filter_upwards [Assembly.disjoined hx (Function.update v i a)] with r hr
  rw [← s.value _ hr]
  obtain ⟨u,u',hu⟩ := Assembly.slot
    (fun b j => (Function.update v i b j, Periodic.Point.test r (x j))) i
    (by intro b c j hj; simp [hj]) a
  have e : Periodic.Point.smear r x (Function.update v i a) =
      u ++ (a,Periodic.Point.test r (x i)) :: u' := by
    simpa only [Periodic.Point.smear, Function.update_self] using hu a
  rw [e] at hr ⊢
  exact h _ _ _ hr

end A_Calc
end
end TargetReconstruction.LowerAlgebra
