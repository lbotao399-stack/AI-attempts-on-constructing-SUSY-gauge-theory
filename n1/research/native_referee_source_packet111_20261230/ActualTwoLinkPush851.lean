import Paper.Variation

noncomputable section
namespace Paper.ActualFirstLinkPush851
variable {N : ℕ+}

theorem first_ne_of_coarse_ne {x y:Lattice N} {i j:Fin 4}
    (h:(y,j)≠(x,i)) : ((fineSite y,j):Lattice (N*2)×Fin 4)≠(fineSite x,i) := by
  intro e
  apply h
  exact Prod.ext (site_injective (congrArg Prod.fst e)) (congrArg (fun z:Lattice (N*2)×Fin 4=>z.2) e)

theorem second_ne_first (x y:Lattice N) (i j:Fin 4) :
    ((fineSite y+unitStep j,j):Lattice (N*2)×Fin 4)≠(fineSite x,i) :=
  fun e=>site_odd x y j (congrArg Prod.fst e)

theorem fermionLinks_turn_first (x:Lattice N) (i:Fin 4) (a:Fin 3) (t:ℝ)
    (U:GaugeField (N*2)) :
    fermionLinks (turnLink (fineSite x,i) a t U)=turnLink (x,i) a t (fermionLinks U) := by
  funext e
  rcases e with ⟨y,j⟩
  by_cases h:(y,j)=(x,i)
  · have hy:y=x:=congrArg Prod.fst h
    have hj:j=i:=congrArg Prod.snd h
    subst y
    subst j
    unfold fermionLinks turnLink
    rw [Function.update_self,Function.update_of_ne (second_ne_first x x i i),Function.update_self,mul_assoc]
  · unfold fermionLinks turnLink
    rw [Function.update_of_ne (first_ne_of_coarse_ne h),
      Function.update_of_ne (second_ne_first x y i j),Function.update_of_ne h]

def turnRight {K:ℕ+} (e:Lattice K×Fin 4) (a:Fin 3) (t:ℝ) (U:GaugeField K):GaugeField K :=
  Function.update U e (U e * arc a t)

theorem first_ne_second (x y:Lattice N) (i j:Fin 4) :
    ((fineSite y,j):Lattice (N*2)×Fin 4)≠(fineSite x+unitStep i,i) :=
  fun e=>site_odd y x i (congrArg Prod.fst e).symm

theorem second_ne_of_coarse_ne {x y:Lattice N} {i j:Fin 4}
    (h:(y,j)≠(x,i)) :
    ((fineSite y+unitStep j,j):Lattice (N*2)×Fin 4)≠(fineSite x+unitStep i,i) := by
  intro e
  have hj:j=i := congrArg (fun z:Lattice (N*2)×Fin 4=>z.2) e
  subst j
  have he:fineSite y+unitStep i=fineSite x+unitStep i:=congrArg Prod.fst e
  exact h (Prod.ext (site_injective (add_right_cancel he)) rfl)

theorem fermionLinks_turn_second_right (x:Lattice N) (i:Fin 4) (a:Fin 3) (t:ℝ)
    (U:GaugeField (N*2)) :
    fermionLinks (turnRight (fineSite x+unitStep i,i) a t U)=turnRight (x,i) a t (fermionLinks U) := by
  funext e
  rcases e with ⟨y,j⟩
  by_cases h:(y,j)=(x,i)
  · have hy:y=x:=congrArg Prod.fst h
    have hj:j=i:=congrArg Prod.snd h
    subst y
    subst j
    unfold fermionLinks turnRight
    rw [Function.update_of_ne (first_ne_second x x i i),Function.update_self,Function.update_self,mul_assoc]
  · unfold fermionLinks turnRight
    rw [Function.update_of_ne (first_ne_second x y i j),
      Function.update_of_ne (second_ne_of_coarse_ne h),Function.update_of_ne h]

#print axioms first_ne_of_coarse_ne
#print axioms second_ne_first
#print axioms fermionLinks_turn_first

#print axioms first_ne_second
#print axioms second_ne_of_coarse_ne
#print axioms fermionLinks_turn_second_right
end Paper.ActualFirstLinkPush851
