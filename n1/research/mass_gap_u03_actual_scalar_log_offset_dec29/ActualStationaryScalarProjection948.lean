import Mathlib

/-! Original Stationary §4: bounded ordinary-moment subtraction
on the actual rooted scalar curvature coefficients. Winding labels
retain their weights and never enter the ordinary plaquette moment. -/
noncomputable section
namespace XuGap.ActualStationaryScalarProjection948
open scoped BigOperators
variable {L K:Type*}

def moment (c:L→ℝ) (ordinary:L→Prop) [DecidablePred ordinary]:ℝ :=
  ∑' l,if ordinary l then c l else 0

def budget (c w:L→ℝ):ℝ:=∑' l,|c l|  * w l

theorem moment_abs_le (c w:L→ℝ) (ordinary:L→Prop) [DecidablePred ordinary]
    (hw:∀ l,1≤w l) (hs:Summable (fun l=>|c l|  * w l)) :
    |moment c ordinary|≤budget c w := by
  have hdom (l:L) : ‖if ordinary l then c l else 0‖≤|c l|  * w l := by
    by_cases h:ordinary l
    · simp only [if_pos h,Real.norm_eq_abs]
      exact le_mul_of_one_le_right (abs_nonneg _) (hw l)
    · simp [h]
      exact mul_nonneg (abs_nonneg _) (zero_le_one.trans (hw l))
  have hsum:Summable (fun l=>‖if ordinary l then c l else 0‖) :=
    Summable.of_nonneg_of_le (fun _=>norm_nonneg _) hdom hs
  exact (norm_tsum_le_tsum_norm hsum).trans (hsum.tsum_le_tsum hdom hs)

def projected (c:L→ℝ) (g:K→ℝ) (m:ℝ) : L⊕K→ℝ :=
  Sum.elim c (fun k=> -2*m*g k)

def ordinarySum (p:L→Prop) (q:K→Prop) : L⊕K→Prop := Sum.elim p q

def weightSum (w:L→ℝ) (v:K→ℝ) : L⊕K→ℝ:=Sum.elim w v

theorem projection_exact (c:L→ℝ) (g:K→ℝ) (p:L→Prop) (q:K→Prop)
    [DecidablePred p] [DecidablePred q] [DecidablePred (ordinarySum p q)]
    (hc:Summable (fun l=>if p l then c l else 0))
    (hg:Summable (fun k=>if q k then g k else 0))
    (hm:moment g q=1/2) :
    moment (projected c g (moment c p)) (ordinarySum p q)=0 := by
  let f:L⊕K→ℝ:=fun t=>if ordinarySum p q t then projected c g (moment c p) t else 0
  have eL (l:L): f (Sum.inl l)=if p l then c l else 0 := by
    by_cases h:p l <;> simp [f,ordinarySum,projected,h]
  have hL:Summable (f ∘ Sum.inl):=hc.congr (fun l=>(eL l).symm)
  have hR:Summable (f ∘ Sum.inr) := by
    refine (hg.mul_left (-2*moment c p)).congr ?_
    intro k
    by_cases h:q k <;> simp [f,ordinarySum,projected,h]
  change ∑' t,f t=0
  rw [Summable.tsum_sum hL hR]
  have e : (∑' k,f (Sum.inr k))=(-2*moment c p)*moment g q := by
    have he (k:K): f (Sum.inr k)=(-2*moment c p)*(if q k then g k else 0) := by
      by_cases h:q k <;> simp [f,ordinarySum,projected,h]
    simp_rw [he,tsum_mul_left,moment]
  rw [e,hm]
  simp_rw [eL]
  change moment c p+ -2*moment c p*(1/2)=0
  ring

theorem projection_budget (c w:L→ℝ) (g v:K→ℝ) (m B:ℝ)
    (hc:Summable (fun l=>|c l|  * w l))
    (hg:Summable (fun k=>|g k|  * v k))
    (hB:|m|≤B) (hv:∀ k,0≤v k) :
    Summable (fun t=>|(projected c g m) t| *(weightSum w v) t) ∧
    budget (projected c g m) (weightSum w v) ≤ budget c w+2*B*budget g v := by
  let f:L⊕K→ℝ:=fun t=>|projected c g m t| *weightSum w v t
  have e (k:K):f (Sum.inr k)=2*|m| *(|g k|  * v k) := by
    simp [f,projected,weightSum,abs_mul]
    ring
  have hL:Summable (f ∘ Sum.inl):=hc
  have hR:Summable (f ∘ Sum.inr) := (hg.mul_left (2*|m|)).congr (fun k=>(e k).symm)
  refine ⟨Summable.sum f hL hR,?_⟩
  change ∑' t,f t≤_
  rw [Summable.tsum_sum hL hR]
  simp_rw [e,tsum_mul_left]
  change budget c w+2*|m| *budget g v≤_
  have hpos:0≤budget g v:=tsum_nonneg (fun k=>mul_nonneg (abs_nonneg _) (hv k))
  gcongr

end XuGap.ActualStationaryScalarProjection948
end
#print axioms XuGap.ActualStationaryScalarProjection948.moment_abs_le
#print axioms XuGap.ActualStationaryScalarProjection948.projection_exact
#print axioms XuGap.ActualStationaryScalarProjection948.projection_budget
