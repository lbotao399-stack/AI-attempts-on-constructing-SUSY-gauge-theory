import ActualHistoryExteriorLiftMax432

/-! Actual four-axis recursive lift exactness on its genuine local
analytic box. The receipts below contain only open/evaluation/line
geometry and actual differentiability/integrability for the literal
recursive functions, not an assumed contraction or arbitrary lift.
This is the native induction source; analytic receipts from actual
symbol holomorphy still separate. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Step17Source.Occupied.HardTwo
open MeasureTheory Set Filter
open scoped Topology BigOperators

structure ActualHistLiftLocalDomain432 (D:Set HistMomentum):Prop where
  isOpen:IsOpen D
  evaluation:∀p∈D,∀a:Fin 4,Function.update p a 0∈D
  line:∀p∈D,∀a:Fin 4,∀t∈uIcc (0:ℝ) 1,histMomentumLine p a t∈D
  strip:∀p∈D,∀a:Fin 4,|(p a).re|<2*Real.pi

def ActualHistExteriorClosedLocal432 (ε:ℤ)(d:ℕ)(D:Set HistMomentum)(u:HistExteriorSymbol):Prop:=
  ∀p∈D,∀J:Finset (Fin 4),(∀b∈J,b.val<d)→histExteriorContract ε d u p J=0

/-- Actual analytic tests for the no-max branch's literal derivative
and integral line. -/
def ActualHistLiftNoMaxLine432 (ε:ℤ)(d:ℕ)(hd:d<4)
    (D:Set HistMomentum)(u:HistExteriorSymbol):Prop:=
  let a:Fin 4:=⟨d,hd⟩
  let v0:=actualHistExteriorEvalLower432 ε d hd u
  ∀p∈D,∀J:Finset (Fin 4),(∀b∈J,b.val<d)→
    (∀t∈uIcc (0:ℝ) 1,DifferentiableAt ℂ
      (fun z:ℂ=>u (Function.update p a z) J-
        histExteriorContract ε d v0 (Function.update p a z) J) ((t:ℂ)*p a)) ∧
    ContinuousOn (fun t:ℝ=>histMomentumPartial
      (fun q=>u q J-histExteriorContract ε d v0 q J) a (histMomentumLine p a t)) (uIcc 0 1)

/-- Analytic tests for the exact max branch. No assumption that any
contraction or tensor factorization is already known. -/
def ActualHistLiftMaxLine432 (ε:ℤ)(d:ℕ)(hd:d<4)
    (D:Set HistMomentum)(u:HistExteriorSymbol):Prop:=
  let a:Fin 4:=⟨d,hd⟩
  let v0:=actualHistExteriorEvalLower432 ε d hd u
  let F:HistExteriorSymbol:=fun q J=>u q J-histExteriorContract ε d v0 q J
  ∀p∈D,∀K:Finset (Fin 4),(∀b∈K,b.val<d)→
    (∀t∈uIcc (0:ℝ) 1,DifferentiableAt ℂ
      (fun z:ℂ=>u (Function.update p a z) (insert a K)) ((t:ℂ)*p a)) ∧
    ContinuousOn (fun t:ℝ=>histMomentumPartial
      (histExteriorCoordinateMul432 ε a (fun q=>u q (insert a K))) a (histMomentumLine p a t)) (uIcc 0 1) ∧
    (∀b:Fin 4,∀t∈uIcc (0:ℝ) 1,DifferentiableAt ℂ
      (fun z:ℂ=>actualHistExteriorContractCoeff432 ε d
        (Function.update (histMomentumLine p a t) a z) K b*
        F (Function.update (histMomentumLine p a t) a z) (insert b K))
      (histMomentumLine p a t a)) ∧
    (∀b:Fin 4,IntervalIntegrable (fun t:ℝ=>histMomentumPartial
      (fun q=>actualHistExteriorContractCoeff432 ε d q K b*F q (insert b K))
      a (histMomentumLine p a t)) volume 0 1)

/-- Recursive actual analytic line data at all active prefixes. -/
def ActualHistLiftLineReceipts432 (ε:ℤ)(D:Set HistMomentum):ℕ→HistExteriorSymbol→Prop
  | 0,_=>True
  | d+1,u=>if hd:d<4 then
      ActualHistLiftNoMaxLine432 ε d hd D u ∧ ActualHistLiftMaxLine432 ε d hd D u ∧
      ActualHistLiftLineReceipts432 ε D d (fun p J=>u (Function.update p (⟨d,hd⟩:Fin 4) 0) J)
    else True

/-- Lower contraction commutes with evaluation of the excluded
maximum coordinate, at actual same stored subset. -/
theorem actualHistExteriorLowerEval432 (ε:ℤ)(d:ℕ)(hd:d<4)
    (u:HistExteriorSymbol)(p:HistMomentum)(J:Finset (Fin 4)):
    let a:Fin 4:=⟨d,hd⟩
    histExteriorContract ε d (fun q K=>u (Function.update q a 0) K) p J=
      histExteriorContract ε d u (Function.update p a 0) J:=by
  let a:Fin 4:=⟨d,hd⟩
  unfold histExteriorContract
  apply Finset.sum_congr rfl
  intro b _
  by_cases h:b.val<d ∧ b∉J
  · have hba:b≠a:=by intro e; subst b; exact (lt_irrefl d) h.1
    have hba' : b ≠ (⟨d,hd⟩:Fin 4) := hba
    simp [h,Function.update_of_ne hba']
  · simp [h]

/-- One native algebraic recursion on the actual open local domain.
At maximum-containing J use local congruence on the struck line,
not false global continuation of a singular principal split. -/
theorem actualHistExteriorLiftContractLocal432 (ε:ℤ)(hε:ε=1 ∨ ε= -1)
    (D:Set HistMomentum)(hDom:ActualHistLiftLocalDomain432 D)
    (d r:ℕ)(hd:d≤4)(hr:0<r)(u:HistExteriorSymbol)
    (hu:ActualHistDegreeSupported432 r u)
    (hclosed:ActualHistExteriorClosedLocal432 ε d D u)
    (hLine:ActualHistLiftLineReceipts432 ε D d u):
    ∀p∈D,∀J:Finset (Fin 4),(∀b∈J,b.val<d)→
      histExteriorContract ε d (histExteriorLift ε d u) p J=u p J:=by
  induction d generalizing u with
  | zero=>
    intro p hp J hJ
    have hEmpty:J=∅:=by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro b hb
      exact (Nat.not_lt_zero _) (hJ b hb)
    have hZero:u p J=0:=by apply hu; rw [hEmpty,Finset.card_empty]; omega
    simp [histExteriorContract,hZero]
  | succ d ih=>
    have hd':d<4:=by omega
    let a:Fin 4:=⟨d,hd'⟩
    let u0:HistExteriorSymbol:=fun q J=>u (Function.update q a 0) J
    rw [ActualHistLiftLineReceipts432] at hLine
    simp only [dif_pos hd'] at hLine
    have hu0:ActualHistDegreeSupported432 r u0:=by
      intro q J hJ
      exact hu _ J hJ
    have hc0:ActualHistExteriorClosedLocal432 ε d D u0:=by
      intro q hq J hJ
      rw [actualHistExteriorLowerEval432 ε d hd' u q J]
      have h:=hclosed (Function.update q a 0) (hDom.evaluation q hq a) J
        (fun b hb=>Nat.lt_succ_of_lt (hJ b hb))
      rw [actualHistExteriorContractPrefixSplit432 ε d hd' u _ J hJ] at h
      simpa [histExteriorCoordinate432,a] using h
    have hInd:=ih (by omega) u0 hu0 hc0 hLine.2.2
    intro p hp J hJ
    by_cases ha:a∈J
    · let K:=J.erase a
      have hJK:J=insert a K:=by symm; exact Finset.insert_erase ha
      have hK:∀b∈K,b.val<d:=by
        intro b hb
        have hmem:=Finset.mem_erase.mp hb
        have hlt:=hJ b hmem.2
        have hne:b.val≠d:=fun h=>hmem.1 (Fin.ext h)
        omega
      have hc:∀t∈uIcc (0:ℝ) 1,∀ᶠ z in 𝓝 ((t:ℂ)*p a),
          histExteriorContract ε (d+1) u (Function.update p a z) K=0:=by
        intro t ht
        have hcont:Continuous (fun z:ℂ=>Function.update p a z):=by
          apply continuous_pi
          intro j
          by_cases h:j=a
          · subst j
            have he : (fun z:ℂ=>Function.update p a z a) = id := by funext z; simp
            rw [he]
            exact continuous_id
          · simpa only [Function.update_of_ne h] using (continuous_const:Continuous fun _:ℂ=>p j)
        have hmem:∀ᶠ z in 𝓝 ((t:ℂ)*p a),Function.update p a z∈D:=
          hcont.continuousAt.eventually (hDom.isOpen.mem_nhds (hDom.line p hp a t ht))
        filter_upwards [hmem] with z hz
        exact hclosed _ hz K (fun b hb=>Nat.lt_succ_of_lt (hK b hb))
      obtain ⟨hD,hC,hDc,hIc⟩:=hLine.2.1 p hp K hK
      rw [hJK]
      exact actualHistExteriorLiftMaxContract432 ε hε d hd' u p K hK hc
        (hDom.strip p hp a) hD hC hDc hIc
    · have hJ':∀b∈J,b.val<d:=by
        intro b hb
        have hlt:=hJ b hb
        have hne:b.val≠d:=fun h=>ha ((Fin.ext h: b=a) ▸ hb)
        omega
      have hLower0:histExteriorContract ε d (actualHistExteriorEvalLower432 ε d hd' u)
          (Function.update p a 0) J=u (Function.update p a 0) J:=by
        have h:=hInd (Function.update p a 0) (hDom.evaluation p hp a) J hJ'
        simpa [u0,actualHistExteriorEvalLower432,Function.update_idem] using h
      obtain ⟨hD,hC⟩:=hLine.1 p hp J hJ'
      exact actualHistExteriorLiftNoMaxContract432 ε hε d hd' u p J hJ'
        (hDom.strip p hp a) hLower0 hD hC

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHistExteriorLiftContractLocal432
