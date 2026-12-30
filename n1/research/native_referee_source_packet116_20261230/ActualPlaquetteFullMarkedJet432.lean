import ActualPlaquetteMarkedJet432
noncomputable section
open Matrix Paper ActualGaugeScalarJet432 ActualStrengthForce432 ActualPlaquetteOccurrence432 ActualPlaquetteMarkedJet432
namespace ActualPlaquetteFullMarkedJet432
variable {N:ℕ+}
abbrev Lnk (N:ℕ+) := ActualPlaquetteOccurrence432.Link N

def turning (U:GaugeField N) (e:Lnk N) (f:ℝ→SU2) (t:ℝ) : GaugeField N:=
 Function.update U e (f t*U e)

/-- The exact complete plaquette coefficient derivative for one new
outer operator, when it reads one of the literal four stored links. -/
theorem actual_word_mark_jet (U:GaugeField N) (x:Paper.Lattice N) (i j:Fin 4) (hij:i≠j) (hn:1<N.val)
 (events:List (Event N)) (e:Lnk N) (a:Fin 3) (f:ℝ→SU2) (hf:Jet f (Complex.I • Paper.pauli a))
 (he:e∈reads x i j) :
 Jet (fun t=>markedWord (turning U e f t) x i j events)
   (markedWord U x i j ((e,a)::events)).val := by
  let e1:Lnk N:=(x,i)
  let e2:Lnk N:=(x+unitStep i,j)
  let e3:Lnk N:=(x+unitStep j,i)
  let e4:Lnk N:=(x,j)
  have h12:e1≠e2:=fun h=>hij (congrArg Prod.snd h)
  have h13:e1≠e3:=fun h=>actual_step_not_self x j hn (congrArg Prod.fst h).symm
  have h14:e1≠e4:=fun h=>hij (congrArg Prod.snd h)
  have h23:e2≠e3:=fun h=>hij (congrArg Prod.snd h).symm
  have h24:e2≠e4:=fun h=>actual_step_not_self x i hn (congrArg Prod.fst h)
  have h34:e3≠e4:=fun h=>hij (congrArg Prod.snd h)
  have hread:e=e1∨e=e2∨e=e3∨e=e4 := by simpa [reads,e1,e2,e3,e4] using he
  let A:=markedForward U events e1
  let B:=markedForward U events e2
  let C:=markedBackward U events e3
  let D:=markedBackward U events e4
  rcases hread with he|he|he|he
  · subst e
    have h:=jright _ B _ (actual_forward_mark_jet U events e1 a f hf)
    have h':=jright _ C _ h
    have h'':=jright _ D _ h'
    change Jet (fun t=>markedForward (turning U e1 f t) events e1 * B * C * D)
      (markedForward U ((e1,a)::events) e1*B*C*D).val at h''
    change Jet (fun t=>markedForward (turning U e1 f t) events e1 * markedForward (turning U e1 f t) events e2 *
      markedBackward (turning U e1 f t) events e3 * markedBackward (turning U e1 f t) events e4)
      (markedForward U ((e1,a)::events) e1*markedForward U ((e1,a)::events) e2*
       markedBackward U ((e1,a)::events) e3*markedBackward U ((e1,a)::events) e4).val
    simpa only [turning,B,C,D,forward_turn_other U events e1 e2 _ h12.symm,
      backward_turn_other U events e1 e3 _ h13.symm,backward_turn_other U events e1 e4 _ h14.symm,
      forward_cons_other U events e1 e2 a h12,backward_cons_other U events e1 e3 a h13,
      backward_cons_other U events e1 e4 a h14] using h''
  · subst e
    have h:=jleft A _ _ (actual_forward_mark_jet U events e2 a f hf)
    have h':=jright _ C _ h
    have h'':=jright _ D _ h'
    change Jet (fun t=>A*markedForward (turning U e2 f t) events e2*C*D)
      (A*markedForward U ((e2,a)::events) e2*C*D).val at h''
    change Jet (fun t=>markedForward (turning U e2 f t) events e1*markedForward (turning U e2 f t) events e2*
      markedBackward (turning U e2 f t) events e3*markedBackward (turning U e2 f t) events e4)
      (markedForward U ((e2,a)::events) e1*markedForward U ((e2,a)::events) e2*
       markedBackward U ((e2,a)::events) e3*markedBackward U ((e2,a)::events) e4).val
    simpa only [turning,A,C,D,forward_turn_other U events e2 e1 _ h12,
      backward_turn_other U events e2 e3 _ h23.symm,backward_turn_other U events e2 e4 _ h24.symm,
      forward_cons_other U events e2 e1 a h12.symm,backward_cons_other U events e2 e3 a h23,
      backward_cons_other U events e2 e4 a h24] using h''
  · subst e
    have h:=jleft (A*B) _ _ (actual_backward_mark_jet U events e3 a f hf)
    have h':=jright _ D _ h
    change Jet (fun t=>A*B*markedBackward (turning U e3 f t) events e3*D)
      (A*B*markedBackward U ((e3,a)::events) e3*D).val at h'
    change Jet (fun t=>markedForward (turning U e3 f t) events e1*markedForward (turning U e3 f t) events e2*
      markedBackward (turning U e3 f t) events e3*markedBackward (turning U e3 f t) events e4)
      (markedForward U ((e3,a)::events) e1*markedForward U ((e3,a)::events) e2*
       markedBackward U ((e3,a)::events) e3*markedBackward U ((e3,a)::events) e4).val
    simpa only [turning,A,B,D,forward_turn_other U events e3 e1 _ h13,
      forward_turn_other U events e3 e2 _ h23,backward_turn_other U events e3 e4 _ h34.symm,
      forward_cons_other U events e3 e1 a h13.symm,forward_cons_other U events e3 e2 a h23.symm,
      backward_cons_other U events e3 e4 a h34] using h'
  · subst e
    have h:=jleft (A*B*C) _ _ (actual_backward_mark_jet U events e4 a f hf)
    change Jet (fun t=>A*B*C*markedBackward (turning U e4 f t) events e4)
      (A*B*C*markedBackward U ((e4,a)::events) e4).val at h
    change Jet (fun t=>markedForward (turning U e4 f t) events e1*markedForward (turning U e4 f t) events e2*
      markedBackward (turning U e4 f t) events e3*markedBackward (turning U e4 f t) events e4)
      (markedForward U ((e4,a)::events) e1*markedForward U ((e4,a)::events) e2*
       markedBackward U ((e4,a)::events) e3*markedBackward U ((e4,a)::events) e4).val
    simpa only [turning,A,B,C,forward_turn_other U events e4 e1 _ h14,
      forward_turn_other U events e4 e2 _ h24,backward_turn_other U events e4 e3 _ h34,
      forward_cons_other U events e4 e1 a h14.symm,forward_cons_other U events e4 e2 a h24.symm,
      backward_cons_other U events e4 e3 a h34.symm] using h

theorem actual_word_absent_turn (U:GaugeField N) (x:Paper.Lattice N) (i j:Fin 4)
 (events:List (Event N)) (e:Lnk N) (f:ℝ→SU2) (he:e∉reads x i j) (t:ℝ) :
 markedWord (turning U e f t) x i j events=markedWord U x i j events := by
  have h1:(x,i)≠e:=fun h=>he (by simp [reads,h.symm])
  have h2:(x+unitStep i,j)≠e:=fun h=>he (by simp [reads,h.symm])
  have h3:(x+unitStep j,i)≠e:=fun h=>he (by simp [reads,h.symm])
  have h4:(x,j)≠e:=fun h=>he (by simp [reads,h.symm])
  simp only [markedWord,turning,forward_turn_other U events e _ _ h1,
    forward_turn_other U events e _ _ h2,backward_turn_other U events e _ _ h3,
    backward_turn_other U events e _ _ h4]

/-- Native arbitrary-order coefficient recurrence for the actual trace;
absent earlier or current event is rigorously zero. -/
theorem actual_traceMark_deriv (U:GaugeField N) (x:Paper.Lattice N) (i j:Fin 4) (hij:i≠j) (hn:1<N.val)
 (events:List (Event N)) (e:Lnk N) (a:Fin 3) (f:ℝ→SU2) (hf:Jet f (Complex.I • Paper.pauli a)) :
 HasDerivAt (fun t=>traceMark (turning U e f t) x i j events) (traceMark U x i j ((e,a)::events)) 0 := by
  classical
  by_cases hprev:∀ ev∈events,ev.1∈reads x i j
  · by_cases he:e∈reads x i j
    · have hnew:∀ ev∈(e,a)::events,ev.1∈reads x i j:=by
        intro ev hev
        rcases List.mem_cons.mp hev with hh|hh
        · subst ev; exact he
        · exact hprev ev hh
      have h:=actual_word_mark_jet U x i j hij hn events e a f hf he
      have ht:=HasDerivAt.fun_sum (u:=Finset.univ) (fun i (_:i∈Finset.univ)=>h i i)
      change HasDerivAt (fun t=>trace (markedWord (turning U e f t) x i j events).val)
          (trace (markedWord U x i j ((e,a)::events)).val) 0 at ht
      simpa only [traceMark,if_pos hprev,if_pos hnew] using ht
    · have hnw:¬∀ ev∈(e,a)::events,ev.1∈reads x i j:=fun hh=>he (hh (e,a) (List.mem_cons_self))
      simpa only [traceMark,if_pos hprev,if_neg hnw,actual_word_absent_turn U x i j events e f he] using
        hasDerivAt_const (0:ℝ) (trace (markedWord U x i j events).val)
  · have hnw:¬∀ ev∈(e,a)::events,ev.1∈reads x i j:=fun hh=>hprev (fun ev hev=>hh ev (List.mem_cons_of_mem _ hev))
    simpa only [traceMark,if_neg hprev,if_neg hnw] using hasDerivAt_const (0:ℝ) (0:ℂ)

/-- The same complete recurrence for the literal physical strength color,
including the fixed Pauli factor and exact 1/(2i). -/
theorem actual_strengthMark_deriv (U:GaugeField N) (x:Paper.Lattice N) (i j:Fin 4) (hij:i≠j) (hn:1<N.val)
 (events:List (Event N)) (e:Lnk N) (a b:Fin 3) (f:ℝ→SU2) (hf:Jet f (Complex.I • Paper.pauli a)) :
 HasDerivAt (fun t=>strengthMark3 (turning U e f t) x i j b events) (strengthMark3 U x i j b ((e,a)::events)) 0 := by
  classical
  by_cases hprev:∀ ev∈events,ev.1∈reads x i j
  · by_cases he:e∈reads x i j
    · have hnew:∀ ev∈(e,a)::events,ev.1∈reads x i j:=by
        intro ev hev
        rcases List.mem_cons.mp hev with hh|hh
        · subst ev; exact he
        · exact hprev ev hh
      have h:=actual_word_mark_jet U x i j hij hn events e a f hf he
      have ht:=HasDerivAt.fun_sum (u:=Finset.univ) (fun i (_:i∈Finset.univ)=>
        HasDerivAt.fun_sum (u:=Finset.univ) (fun j (_:j∈Finset.univ)=>(h j i).const_mul (Paper.pauli b i j)))
      change HasDerivAt (fun t=>trace (Paper.pauli b*(markedWord (turning U e f t) x i j events).val))
        (trace (Paper.pauli b*(markedWord U x i j ((e,a)::events)).val)) 0 at ht
      have hv:=ht.div_const (2*Complex.I)
      change HasDerivAt (fun t=>strengthColor (markedWord (turning U e f t) x i j events) b)
        (strengthColor (markedWord U x i j ((e,a)::events)) b) 0 at hv
      simpa only [strengthMark3,if_pos hprev,if_pos hnew] using hv
    · have hnw:¬∀ ev∈(e,a)::events,ev.1∈reads x i j:=fun hh=>he (hh (e,a) List.mem_cons_self)
      simpa only [strengthMark3,if_pos hprev,if_neg hnw,actual_word_absent_turn U x i j events e f he] using
        hasDerivAt_const (0:ℝ) (strengthColor (markedWord U x i j events) b)
  · have hnw:¬∀ ev∈(e,a)::events,ev.1∈reads x i j:=fun hh=>hprev (fun ev hev=>hh ev (List.mem_cons_of_mem _ hev))
    simpa only [strengthMark3,if_neg hprev,if_neg hnw] using hasDerivAt_const (0:ℝ) (0:ℂ)

#print axioms actual_word_mark_jet
#print axioms actual_word_absent_turn
#print axioms actual_traceMark_deriv
#print axioms actual_strengthMark_deriv
end ActualPlaquetteFullMarkedJet432
