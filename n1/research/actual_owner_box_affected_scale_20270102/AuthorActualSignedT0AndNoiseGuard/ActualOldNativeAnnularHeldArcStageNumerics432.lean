import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic
namespace Step17Source.Occupied.Marked

/-- Fixed-stage actual held local insertion arc smallness, with true
coarse copied weak gauge bound and actual local physical direction.
The width choice is made only after fixed stage L,K and local
frozen/active cap B. No physical period factor. -/
theorem actualOldNativeAnnularHeldArcStageNumerics432
    (K D:ℕ)(B Crel dchart δF δQ εweak:ℝ)
    (hB:0≤B)(hC:0≤Crel)(hd:0<dchart)(hF:0<δF)(hQ:0<δQ)(hε:0<εweak):
    ∃t0:ℝ,0<t0∧∀t tc a:ℝ,0≤t→t≤t0→0≤tc→tc≤2*t→0≤a→a≤B*t→
      let E:=(K:ℝ)*(6*tc*(2*(D:ℝ)+2)+2*a)
      Crel*t<dchart∧3*E<1∧3*E<δF∧3*E<εweak∧(25*E)^2/2<δQ:=by
  let M:ℝ:=(K:ℝ)*(12*(2*(D:ℝ)+2)+2*B)
  let q:=min dchart (min 1 (min δF (min εweak (Real.sqrt (2*δQ)/25))))
  have hM:0≤M:=by dsimp [M];positivity
  have hq:0<q:=lt_min hd (lt_min (by norm_num) (lt_min hF (lt_min hε (by positivity))))
  let t0:=q/(2*(1+Crel+3*M))
  have hT:0<t0:=div_pos hq (by positivity)
  refine ⟨t0,hT,?_⟩
  intro t tc a ht ht0 htc htc2 ha haB E
  have hE:0≤E:=by dsimp [E];positivity
  have hEM:E≤M*t:=by
    unfold E M
    calc
      _≤(K:ℝ)*(6*(2*t)*(2*(D:ℝ)+2)+2*(B*t)):=by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        gcongr
      _=_:=by ring
  have hCt:Crel*t<q:=by
    refine (mul_le_mul_of_nonneg_left ht0 hC).trans_lt ?_
    unfold t0
    rw [←mul_div_assoc]
    apply (div_lt_iff₀ (by positivity:0<2*(1+Crel+3*M))).2
    nlinarith [mul_nonneg hC hq.le,mul_nonneg hM hq.le]
  have hMt:3*E<q:=by
    refine (mul_le_mul_of_nonneg_left hEM (by norm_num)).trans_lt ?_
    rw [←mul_assoc]
    refine (mul_le_mul_of_nonneg_left ht0 (by positivity:0≤3*M)).trans_lt ?_
    unfold t0
    rw [←mul_div_assoc]
    apply (div_lt_iff₀ (by positivity:0<2*(1+Crel+3*M))).2
    nlinarith [mul_nonneg hC hq.le,mul_nonneg hM hq.le]
  have hqd:q≤dchart:=min_le_left _ _
  have hq1:q≤1:=(min_le_right _ _).trans (min_le_left _ _)
  have hqF:q≤δF:=((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hqε:q≤εweak:=(((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hqQ:q≤Real.sqrt (2*δQ)/25:=(((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hQbound:25*E<Real.sqrt (2*δQ):=by
    have h:=hMt.trans_le hqQ
    linarith
  have hsq: (25*E)^2<(Real.sqrt (2*δQ))^2:=
    (sq_lt_sq₀ (by positivity) (Real.sqrt_nonneg _)).2 hQbound
  rw [Real.sq_sqrt (by positivity:0≤2*δQ)] at hsq
  exact ⟨hCt.trans_le hqd,hMt.trans_le hq1,hMt.trans_le hqF,hMt.trans_le hqε,by linarith⟩
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAnnularHeldArcStageNumerics432
