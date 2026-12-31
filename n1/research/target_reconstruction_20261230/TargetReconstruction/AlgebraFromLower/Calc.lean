import TargetReconstruction.AlgebraFromLower.CalcB

/-! Parity and exchange of the first two odd fields. -/

namespace TargetReconstruction.LowerAlgebra
open Complex MeasureTheory Filter Paper TargetReconstruction.Words TargetReconstruction.Lower
open scoped Topology ContDiff
noncomputable section
namespace A_Calc

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V}
  {W : Word V → ℂ} {G : Points V} {k : ℕ}

theorem par (s : Smooth W G) (q : QuarterAngles o G) (w : Word V)
    (h : Disjoined w) : W (parW o w) = W w := by
  let v := fun i => (w.get i).1
  let g := fun i => (w.get i).2
  have e : word v g = w := List.ofFn_get w
  have hp : parW o w = word (o.par ∘ v) g := by
    refine (congrArg (parW o) e.symm).trans ?_
    unfold parW
    rw [word, List.map_ofFn]
    rfl
  have h' : Disjoined (word v g) := e.symm ▸ h
  refine Eq.trans ?_ (congrArg W e)
  rw [hp, evalWord s (labels _ h'), evalWord s h']
  apply integral_congr_ae
  refine .of_forall fun x => ?_
  change tests g x * G _ x (o.par ∘ v) = tests g x * G _ x v
  by_cases hz : tests g x = 0
  · simp [hz]
  rw [LabelTurns.Laws.parG' q (Assembly.injective h' (Assembly.mem_box hz)) v]

theorem exchange (s : Smooth W G) (q : QuarterAngles o G)
    (v : Fin k → V) (g : Fin k → Test) (i j : Fin k) (hij : i.val + 1 = j.val)
    (hi : o.par (v i) = -v i) (hj : o.par (v j) = -v j)
    (h : Disjoined (word v g)) (h' : Disjoined (word (v ∘ Equiv.swap i j) (g ∘ Equiv.swap i j))) :
    W (word (v ∘ Equiv.swap i j) (g ∘ Equiv.swap i j)) = -W (word v g) := by
  let e := Equiv.swap i j
  let F := fun x => tests (g ∘ e) x * G k x (v ∘ e)
  have he : (∫ x, F (x ∘ e)) = ∫ x, F x :=
    ((volume_measurePreserving_piCongrLeft (fun _ => Space) e).symm _).integral_comp' F
  rw [evalWord s h', evalWord s h, ← integral_neg]
  refine he.symm.trans (integral_congr_ae (.of_forall fun x => ?_))
  change tests (g ∘ e) (x ∘ e) * G k (x ∘ e) (v ∘ e) = -(tests g x * G k x v)
  have ht : tests (g ∘ e) (x ∘ e) = tests g x := Equiv.prod_comp e (fun i => g i (x i))
  rw [ht]
  by_cases hz : tests g x = 0
  · simp [hz]
  have hx := Assembly.injective h (Assembly.mem_box hz)
  rw [q.odd k i j hij v x hx hi hj, mul_neg]

omit [AddCommGroup V] [Module ℂ V] in
theorem switch {a b : V} {g h : Test} {w : Word V}
    (hw : Disjoined ((a,g) :: (b,h) :: w)) : Disjoined ((b,h) :: (a,g) :: w) := by
  have p : ((a,g) :: (b,h) :: w).Perm ((b,h) :: (a,g) :: w) := List.Perm.swap _ _ _
  exact ⟨fun x hx => hw.1 x (p.mem_iff.mpr hx),
    (p.pairwise_iff (fun {_ _} h => Disjoint.symm h)).mp hw.2⟩

theorem swapOdd (s : Smooth W G) (q : QuarterAngles o G)
    (a b : V) (g h : Test) (w : Word V) (ha : o.par a = -a) (hb : o.par b = -b)
    (hw : Disjoined ((a,g) :: (b,h) :: w)) :
    W ((a,g) :: (b,h) :: w) = -W ((b,h) :: (a,g) :: w) := by
  let u := (a,g) :: (b,h) :: w
  let v := fun i : Fin (w.length + 2) => (u.get i).1
  let f := fun i : Fin (w.length + 2) => (u.get i).2
  let e := Equiv.swap (0 : Fin (w.length + 2)) 1
  have h1 : word v f = (a,g) :: (b,h) :: w := List.ofFn_get u
  have h2 : word (v ∘ e) (f ∘ e) = (b,h) :: (a,g) :: w := by
    have h0 : e 0 = 1 := Equiv.swap_apply_left _ _
    have h1' : e (Fin.succ 0) = 0 := Equiv.swap_apply_right _ _
    have hs (i : Fin w.length) : e i.succ.succ = i.succ.succ :=
      Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (fun he => Fin.succ_ne_zero i (Fin.succ_inj.mp he))
    rw [word, List.ofFn_succ, List.ofFn_succ]
    simp only [Function.comp_apply, h0, h1', hs]
    exact congrArg ((b,h) :: ·) (congrArg ((a,g) :: ·) (List.ofFn_get w))
  have H := exchange s q v f 0 1 rfl ha hb (by rw [h1]; exact hw)
    (by rw [h2]; exact switch hw)
  rw [h1, h2] at H
  rw [H, neg_neg]

def oddPart (o : Ops V) (a : V) := (-1/2 : ℂ) • (o.par a + a) + a

theorem oddParity (o : Ops V) (a : V) : o.par (oddPart o a) = -oddPart o a := by
  simp only [oddPart, map_add, map_smul, Cone.Words.twice]
  module

theorem replaceOdd (s : Smooth W G) (l : SmearedLaws W)
    {a : V} (ha : IsNull G (o.par a + a)) (u u' : Word V) (f : Test)
    (h : Disjoined (u ++ (a,f) :: u')) :
    W (u ++ (oddPart o a,f) :: u') = W (u ++ (a,f) :: u') := by
  rw [oddPart, l.linear_label u u' _ _ _ _ (relabel h), zero s _ ha _ _ _ (relabel h),
    mul_zero, zero_add]

theorem project (s : Smooth W G) (l : SmearedLaws W)
    {a b : V} {g h : Test} {w : Word V}
    (ha : IsNull G (o.par a + a)) (hb : IsNull G (o.par b + b))
    (hw : Disjoined ((a,g) :: (b,h) :: w)) :
    Disjoined ((oddPart o a,g) :: (oddPart o b,h) :: w) ∧
    W ((oddPart o a,g) :: (oddPart o b,h) :: w) = W ((a,g) :: (b,h) :: w) := by
  have h1 : Disjoined ((oddPart o a,g) :: (b,h) :: w) :=
    relabel (u := []) (u' := (b,h) :: w) (a := a) (f := g) hw
  exact ⟨relabel (u := [(oddPart o a,g)]) (u' := w) (a := b) (f := h) h1,
    (replaceOdd s l hb [(oddPart o a,g)] w h h1).trans (replaceOdd s l ha [] ((b,h) :: w) g hw)⟩

theorem swap (s : Smooth W G) (q : QuarterAngles o G) (l : SmearedLaws W)
    (a b : V) (g h : Test) (w : Word V)
    (ha : IsNull G (o.par a + a)) (hb : IsNull G (o.par b + b))
    (hw : Disjoined ((a,g) :: (b,h) :: w)) :
    W ((a,g) :: (b,h) :: w) = -W ((b,h) :: (a,g) :: w) := by
  obtain ⟨hp,ep⟩ := project s l ha hb hw
  rw [← ep, ← (project s l hb ha (switch hw)).2]
  exact swapOdd s q _ _ _ _ _ (oddParity _ _) (oddParity _ _) hp

end A_Calc

theorem calcNode : CalcNode := by
  intro V _ _ o W G d l m s q hd
  exact ⟨l, m, A_Calc.zero s, A_Calc.isNull s, A_Calc.derivative s hd,
    A_Calc.par s q, A_Calc.swap s q l⟩

end
end TargetReconstruction.LowerAlgebra
