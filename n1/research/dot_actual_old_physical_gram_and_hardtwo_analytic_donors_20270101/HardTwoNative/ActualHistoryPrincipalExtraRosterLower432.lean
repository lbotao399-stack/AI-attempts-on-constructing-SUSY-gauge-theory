import ActualHistoryPrincipalExtraLower432

/-! Actual incremental prefix boxes have a uniform real
principal lower. Products are paid by actual ratio mass ≤1,
not by number of preceding regulator stages. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo

theorem actualHistPrincipalPrefixBoxLinearLower432
    (n P:ℕ)(hn:0<n)(hP:0<P)(hsmall:3*n≤P)
    (p:HistMomentum)(hr:∀i,(p i).im=0)(hx:∀i,|(p i).re|≤3*Real.pi/2):
    Real.exp (-36*(n:ℝ)/(P:ℝ))≤‖histBox n (histScale P p)‖:=by
  have hPr:0<(P:ℝ):=by exact_mod_cast hP
  have hsm:(3:ℝ)*n≤P:=by exact_mod_cast hsmall
  have hratio0:0≤(n:ℝ)/(P:ℝ):=by positivity
  have hratio1:(n:ℝ)/(P:ℝ)≤1:=(div_le_iff₀ hPr).mpr (by linarith)
  apply le_trans _ (actualHistPrincipalPrefixBoxLower432 n P hn hP hsmall p hr hx)
  apply Real.exp_le_exp.mpr
  have hsq:((n:ℝ)/(P:ℝ))^2≤(n:ℝ)/(P:ℝ):=by
    rw [pow_two]
    exact mul_le_of_le_one_right hratio0 hratio1
  rw [show -36*(n:ℝ)/(P:ℝ)=(-36)*((n:ℝ)/(P:ℝ)) by ring]
  exact mul_le_mul_of_nonpos_left hsq (by norm_num)

theorem actualHistPrincipalPrefixListLower432
    (ns:List ℕ)(P:ℕ)(hP:0<P)(hN:∀n∈ns,0<n ∧ 3*n≤P)
    (p:HistMomentum)(hr:∀i,(p i).im=0)(hx:∀i,|(p i).re|≤3*Real.pi/2):
    Real.exp (-36*(ns.map (fun n=>(n:ℝ))).sum/(P:ℝ))≤
      ‖(ns.map (fun n=>histBox n (histScale P p))).prod‖:=by
  induction ns with
  | nil=>simp
  | cons n ns ih=>
    have hn:=hN n (by simp)
    have htail:=ih (fun m hm=>hN m (by simp [hm]))
    simp only [List.map_cons,List.sum_cons,List.prod_cons,norm_mul,List.map_map,Function.comp_def,List.map_id]
    change Real.exp (-36*((n:ℝ)+(ns.map (fun m=>(m:ℝ))).sum)/(P:ℝ))≤_
    rw [show -36*((n:ℝ)+(ns.map (fun m=>(m:ℝ))).sum)/(P:ℝ)=
      -36*(n:ℝ)/(P:ℝ)+ -36*(ns.map (fun m=>(m:ℝ))).sum/(P:ℝ) by ring,
      Real.exp_add]
    exact mul_le_mul (actualHistPrincipalPrefixBoxLinearLower432 n P hn.1 hP hn.2 p hr hx)
      htail (Real.exp_pos _).le (norm_nonneg _)

theorem actualHistPrincipalExtraRosterLower432 (r:ActualHistBoxRoster432)
    (hR:ActualHistBoxRosterWidths432 r)(hM:actualHistBoxRosterRatioMass432 r≤1)
    (p:HistMomentum)(hr:∀i,(p i).im=0)(hx:∀i,|(p i).re|≤3*Real.pi/2):
    Real.exp (-36)≤‖r.extraValue (histScale r.width p)‖:=by
  apply le_trans _ (actualHistPrincipalPrefixListLower432 r.extra r.width hR.1 hR.2 p hr hx)
  apply Real.exp_le_exp.mpr
  change -36≤-36*actualHistBoxRosterWidthSum432 r/(r.width:ℝ)
  unfold actualHistBoxRosterRatioMass432 at hM
  rw [show -36*actualHistBoxRosterWidthSum432 r/(r.width:ℝ)=(-36)*(actualHistBoxRosterWidthSum432 r/(r.width:ℝ)) by ring]
  nlinarith [mul_le_mul_of_nonpos_left hM (show (-36:ℝ)≤0 by norm_num)]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHistPrincipalExtraRosterLower432
