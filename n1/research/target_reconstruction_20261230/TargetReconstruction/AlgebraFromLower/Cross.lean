import TargetReconstruction.AlgebraFromLower.Nodes
import TargetReconstruction.Periodic.WordNLabels

namespace TargetReconstruction.LowerAlgebra
open Paper

namespace A_Small
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V}
  {W : Word V → ℂ} {G : Points V} {d : Fin 4 → V →ₗ[ℂ] V}

/-- A hit changes only labels, so all supports stay disjoint. -/
theorem hitDisjoined {D : V →ₗ[ℂ] V} {u w z u' : Word V}
    (h : Disjoined (u ++ (w ++ u'))) (hz : z ∈ hits o D w) :
    Disjoined (u ++ (z ++ u')) := by
  induction w generalizing u z with
  | nil => simp [hits] at hz
  | cons e w ih =>
    obtain ⟨v,f⟩ := e
    rw [hits,List.mem_cons] at hz
    rw [List.cons_append] at h
    rcases hz with rfl | hz
    · rw [List.cons_append]
      exact relabel h
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
    have hd : Disjoined ((u ++ [(o.par v,f)]) ++ (w ++ u')) := by
      rw [List.append_assoc,List.singleton_append]
      exact relabel h
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using ih hd hy

/-- Sum over tails with a prescribed first field. -/
def headSum (F : Word V → ℂ) (v : V) (f : Test) (l : List (Word V)) : ℂ :=
  (l.map fun z => F ((v,f) :: z)).sum

theorem hitTails (o : Ops V) (D : V →ₗ[ℂ] V) (F : Word V → ℂ) (v : V) (f : Test)
    (l : List (Word V)) :
    (((l.map ((o.par v,f) :: ·)).flatMap (hits o D)).map F).sum =
      headSum F (D (o.par v)) f l + headSum F v f (l.flatMap (hits o D)) := by
  unfold headSum
  induction l with
  | nil => simp
  | cons z l ih =>
    simp only [List.map_cons,List.flatMap_cons,hits,Periodic.WordN.par_par,
      List.map_append,List.sum_append,List.sum_cons,List.map_map,Function.comp_def,ih]
    abel

/-- Separate the cases where the first, second, both or neither hit the head. -/
theorem expand (o : Ops V) (D D' : V →ₗ[ℂ] V) (F : Word V → ℂ) (v : V) (f : Test)
    (w : Word V) :
    (((hits o D' ((v,f) :: w)).flatMap (hits o D)).map F).sum =
      (F ((D (D' v),f) :: w) + headSum F (o.par (D' v)) f (hits o D w)) +
      (headSum F (D (o.par v)) f (hits o D' w) +
        headSum F v f ((hits o D' w).flatMap (hits o D))) := by
  rw [hits,List.flatMap_cons,List.map_append,List.sum_append,hitTails,hits]
  simp only [List.map_cons,List.sum_cons,List.map_map,Function.comp_def,headSum]

theorem addLabel (c : Calc o W G d) {u t : Word V} {v : V} {f : Test}
    (h : Disjoined (u ++ (v,f) :: t)) (a b : V) :
    W (u ++ (a,f) :: t) + W (u ++ (b,f) :: t) = W (u ++ (a+b,f) :: t) := by
  simpa only [one_smul,one_mul] using (c.laws.linear_label u t 1 a b f (relabel h)).symm

theorem cancel (c : Calc o W G d) (D : V →ₗ[ℂ] V) {u w u' : Word V} {v a b : V} {f : Test}
    (h : Disjoined (u ++ (v,f) :: (w ++ u'))) (hn : IsNull G (a+b)) :
    headSum (fun z => W (u ++ (z ++ u'))) a f (hits o D w) +
    headSum (fun z => W (u ++ (z ++ u'))) b f (hits o D w) = 0 := by
  unfold headSum
  rw [← List.sum_map_add]
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
  have hd : Disjoined ((u ++ [(v,f)]) ++ (w ++ u')) := by
    simpa only [List.append_assoc,List.singleton_append] using h
  have ht := hitDisjoined hd hz
  rw [List.append_assoc,List.singleton_append] at ht
  simp only [List.cons_append]
  rw [addLabel c ht]
  exact c.zero _ hn _ _ _ (relabel ht)

/-- Pair the two mixed sums across the two orders. -/
theorem collect {a b c d e f g h i j : ℂ}
    (first : a + e = i) (left : b + g = 0) (right : f + c = 0) (tail : d + h = j) :
    (a + b + (c + d)) + (e + f + (g + h)) = i + j := by
  calc
    _ = (a + e) + (b + g) + (f + c) + (d + h) := by abel
    _ = _ := by rw [first,left,right,tail,add_zero,add_zero]

end
end A_Small

open A_Small in
theorem crossNode : CrossNode := by
  intro V _ _ o W G d D D' c odd odd' u w u' hd
  simp only [List.append_assoc] at hd ⊢
  induction w generalizing u with
  | nil => simp [hits,spots]
  | cons e w ih =>
    obtain ⟨v,f⟩ := e
    rw [List.cons_append] at hd
    rw [expand,expand,spots,List.map_cons,List.sum_cons]
    apply collect
    · exact addLabel c hd _ _
    · exact cancel c D hd (odd' v)
    · exact cancel c D' hd (odd v)
    · have h : Disjoined ((u ++ [(v,f)]) ++ (w ++ u')) := by
        simpa only [List.append_assoc,List.singleton_append] using hd
      simpa only [headSum,List.map_map,Function.comp_def,List.append_assoc,
        List.cons_append,List.nil_append] using ih _ h

end TargetReconstruction.LowerAlgebra
