import ActualPauliContact432
noncomputable section
open Matrix Paper ActualGaugeScalarJet432 ActualStrengthForce432
namespace ActualPlaquetteOccurrence432

/-- Actual signed Pauli insertion is itself a special unitary matrix. -/
def signedPauli (a:Fin 3) (back:Bool) : SU2 :=
 ⟨(if back then (-Complex.I:ℂ) else Complex.I) • Paper.pauli a,by
   rw [mem_specialUnitaryGroup_iff,mem_unitaryGroup_iff]
   constructor
   · ext i j; cases back <;> fin_cases a <;> fin_cases i <;> fin_cases j <;>
       norm_num [Paper.pauli,Matrix.mul_apply,Fin.sum_univ_two,Matrix.star_apply,Complex.I_mul_I]
   · cases back <;> fin_cases a <;>
       norm_num [Paper.pauli,Matrix.det_fin_two,Complex.I_mul_I]⟩

theorem actual_SU2_row_normsq (g:SU2) (i:Fin 2) :
 Complex.normSq (g.val i 0)+Complex.normSq (g.val i 1)=1 := by
  have hu:g.val*star g.val=1:=(mem_unitaryGroup_iff.mp (mem_specialUnitaryGroup_iff.mp g.property).1)
  have hh:=congrArg (fun M:Fund=>(M i i).re) hu
  simpa [Matrix.mul_apply,Fin.sum_univ_two,Matrix.star_apply,Complex.mul_re,Complex.normSq_apply] using hh

theorem actual_SU2_diag_norm (g:SU2) (i:Fin 2) : ‖g.val i i‖≤1 := by
  have h:=actual_SU2_row_normsq g i
  rw [Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq] at h
  fin_cases i
  · change ‖g.val 0 0‖^2+‖g.val 0 1‖^2=1 at h
    change ‖g.val 0 0‖≤1
    exact (sq_le_one_iff₀ (norm_nonneg _)).1 (by linarith [sq_nonneg ‖g.val 0 1‖])
  · change ‖g.val 1 0‖^2+‖g.val 1 1‖^2=1 at h
    change ‖g.val 1 1‖≤1
    exact (sq_le_one_iff₀ (norm_nonneg _)).1 (by linarith [sq_nonneg ‖g.val 1 0‖])

theorem actual_SU2_trace_bound (g:SU2) : ‖trace g.val‖≤2 := by
  rw [trace_fin_two]
  have h0:=actual_SU2_diag_norm g 0
  have h1:=actual_SU2_diag_norm g 1
  exact (norm_add_le _ _).trans (by linarith)

theorem actual_strength_color_bound (g:SU2) (a:Fin 3) : ‖strengthColor g a‖≤1 := by
  let h:=signedPauli a false *g
  have hh:trace h.val=Complex.I*trace (Paper.pauli a*g.val):=by
    change trace ((Complex.I • Paper.pauli a)*g.val)=_
    rw [smul_mul_assoc,trace_smul,smul_eq_mul]
  have hz:=actual_SU2_trace_bound h
  rw [hh,norm_mul,Complex.norm_I,one_mul] at hz
  unfold strengthColor
  rw [norm_div,norm_mul,Complex.norm_I,mul_one]
  norm_num
  linarith

variable {N:ℕ+}
abbrev Link (N:ℕ+) := Paper.Lattice N×Fin 4
abbrev Event (N:ℕ+) := Link N×Fin 3

def reads (x:Paper.Lattice N) (i j:Fin 4) : List (Link N) :=
 [(x,i),(x+unitStep i,j),(x+unitStep j,i),(x,j)]

theorem actual_read_nodup (x:Paper.Lattice N) (i j:Fin 4) (hij:i≠j) (hN:1<N.val) :
 (reads x i j).Nodup := by
  have hi:=actual_step_not_self x i hN
  have hj:=actual_step_not_self x j hN
  simp [reads,Prod.mk.injEq,hij,Ne.symm hij,hi,Ne.symm hi,hj,Ne.symm hj]

def marksAt (events:List (Event N)) (e:Link N) : List (Fin 3) :=
 (events.filter (fun v=>decide (v.1=e))).map Prod.snd

/-- Literal coefficient order for a forward occurrence: outer-to-inner
operator list is reversed to left generator multiplication. -/
def markedForward (U:GaugeField N) (events:List (Event N)) (e:Link N) : SU2 :=
 ((marksAt events e).reverse.map (fun a=>signedPauli a false)).prod * U e
/-- At the inverse occurrence the minus generators multiply on its
right in the actual operator list order. -/
def markedBackward (U:GaugeField N) (events:List (Event N)) (e:Link N) : SU2 :=
 (U e)⁻¹ * ((marksAt events e).map (fun a=>signedPauli a true)).prod

def markedWord (U:GaugeField N) (x:Paper.Lattice N) (i j:Fin 4) (events:List (Event N)) : SU2 :=
 markedForward U events (x,i) * markedForward U events (x+unitStep i,j) *
 markedBackward U events (x+unitStep j,i) * markedBackward U events (x,j)

def traceMark (U:GaugeField N) (x:Paper.Lattice N) (i j:Fin 4) (events:List (Event N)) : ℂ :=
 if ∀ ev∈events,ev.1∈reads x i j then trace (markedWord U x i j events).val else 0

/-- Genuine literal finite occurrence coefficient; no volume or
number-of-derivative-events factor. -/
theorem actual_traceMark_bound (U:GaugeField N) (x:Paper.Lattice N) (i j:Fin 4) (events:List (Event N)) :
 ‖traceMark U x i j events‖≤2 := by
  unfold traceMark
  split
  · exact actual_SU2_trace_bound _
  · norm_num

def strengthMark3 (U:GaugeField N) (x:Paper.Lattice N) (i j:Fin 4) (a:Fin 3) (events:List (Event N)) : ℂ :=
 if ∀ ev∈events,ev.1∈reads x i j then strengthColor (markedWord U x i j events) a else 0

theorem actual_strengthMark_bound (U:GaugeField N) (x:Paper.Lattice N) (i j:Fin 4) (a:Fin 3) (events:List (Event N)) :
 ‖strengthMark3 U x i j a events‖≤1 := by
  unfold strengthMark3
  split
  · exact actual_strength_color_bound _ _
  · norm_num

#print axioms signedPauli
#print axioms actual_SU2_trace_bound
#print axioms actual_strength_color_bound
#print axioms actual_read_nodup
#print axioms actual_traceMark_bound
#print axioms actual_strengthMark_bound
end ActualPlaquetteOccurrence432
