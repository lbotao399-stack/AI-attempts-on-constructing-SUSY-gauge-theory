import ActualHistoryFilterProbabilityPrice432

/-! Actual incremental prefix-box exponent is paid by the
literal geometric roster mass, not by number of factors.
Works for forward and reverse physical alias momentum. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators

theorem actualHistBoxListProbabilityCap432 (ns:List ℕ)(hN:∀n∈ns,0<n)
    (k:HistMomentum):
    ‖(ns.map (fun n=>histBox n k)).prod‖≤
      Real.exp (((ns.map (fun n=>(n:ℝ))).sum)*(∑i:Fin 4,|(k i).im|)):=by
  induction ns with
  | nil=>simp
  | cons n ns ih=>
    simp only [List.map_id_fun',id_eq,List.bind_eq_flatMap,List.map_cons,List.prod_cons,List.sum_cons,List.flatMap_cons,List.pure_def,List.singleton_append] at ih ⊢
    rw [norm_mul, add_mul, Real.exp_add]
    exact mul_le_mul (actualHistBoxProbabilityCap432 n (hN n (by simp)) k)
      (ih (fun m hm=>hN m (by simp [hm]))) (norm_nonneg _) (Real.exp_pos _).le

theorem actualHistBoxRosterExtraUniformPrice432 (r:ActualHistBoxRoster432)
    (hR:ActualHistBoxRosterWidths432 r)(hM:actualHistBoxRosterRatioMass432 r≤1)
    (k:HistMomentum)(η:ℝ)(hη:0≤η)(hk:∀i,|(k i).im|≤η/(r.width:ℝ)):
    ‖r.extraValue k‖≤Real.exp (4*η):=by
  have hW:0<(r.width:ℝ):=by exact_mod_cast hR.1
  have hsum:(∑i:Fin 4,|(k i).im|)≤4*η/(r.width:ℝ):=by
    calc
      _≤∑i:Fin 4,η/(r.width:ℝ):=Finset.sum_le_sum (fun i _=>hk i)
      _=_:=by simp [nsmul_eq_mul,mul_div_assoc]
  have hnum:actualHistBoxRosterWidthSum432 r≤r.width:=by
    simpa using (div_le_iff₀ hW).mp hM
  have hnum0:0≤actualHistBoxRosterWidthSum432 r:=by
    unfold actualHistBoxRosterWidthSum432
    generalize r.extra = xs
    induction xs with
    | nil => simp
    | cons n ns ih =>
      simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.pure_def,List.singleton_append]
      exact add_nonneg (Nat.cast_nonneg n) ih
  apply (actualHistBoxListProbabilityCap432 r.extra
    (fun n hn=>(hR.2 n hn).1) k).trans
  apply Real.exp_le_exp.mpr
  change actualHistBoxRosterWidthSum432 r*(∑i:Fin 4,|(k i).im|)≤4*η
  calc
    _≤actualHistBoxRosterWidthSum432 r*(4*η/(r.width:ℝ)):=
      mul_le_mul_of_nonneg_left hsum hnum0
    _≤(r.width:ℝ)*(4*η/(r.width:ℝ)):=
      mul_le_mul_of_nonneg_right hnum (by positivity)
    _=_:=by field_simp

theorem actualHistBoxRosterExtraAliasPrice432 (r:ActualHistBoxRoster432)
    (hR:ActualHistBoxRosterWidths432 r)(hM:actualHistBoxRosterRatioMass432 r≤1)
    (p:HistMomentum)(l:HistAlias r.width)(η:ℝ)(hη:0≤η)
    (hp:∀i,|(p i).im|≤η):
    ‖r.extraValue (histAliasMomentum r.width p l)‖≤Real.exp (4*η)∧
    ‖r.extraValue (-histAliasMomentum r.width p l)‖≤Real.exp (4*η):=by
  have hW:0<(r.width:ℝ):=by exact_mod_cast hR.1
  have hk:∀i,|(histAliasMomentum r.width p l i).im|≤η/(r.width:ℝ):=by
    intro i
    rw [actualHistAliasImag432 r.width hR.1 p l i,abs_div,abs_of_pos hW]
    exact div_le_div_of_nonneg_right (hp i) hW.le
  exact ⟨actualHistBoxRosterExtraUniformPrice432 r hR hM _ η hη hk,
    actualHistBoxRosterExtraUniformPrice432 r hR hM _ η hη
      (by intro i; simpa using hk i)⟩

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHistBoxRosterExtraAliasPrice432
