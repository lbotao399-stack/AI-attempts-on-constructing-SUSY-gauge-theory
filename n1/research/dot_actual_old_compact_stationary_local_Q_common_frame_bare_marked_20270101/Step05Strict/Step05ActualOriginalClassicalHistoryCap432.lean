import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
namespace Step17Source.Occupied.Marked

/-- Primary §9.5.3 exact index-local caps. The input
inequalities are the actual physical coefficient estimates
(9.25), not an inferred nonlinear source. -/
theorem actualOriginalClassicalStepCaps432
    (Cin Cout Cstep μ R3 R4 R3out R4out:ℝ)
    (hCin:1≤Cin)(hCout:1≤Cout)
    (hCstep0:0≤Cstep)(hCstep:Cstep≤Cout)(hμ:0≤μ)
    (hR30:0≤R3)(hR40:0≤R4)
    (hR3:R3≤2*Cin)(hR4:R4≤5*Cin)
    (hChoose3:μ^2*(2*Cin)≤1/8)
    (hChoose33:μ^4*(2*Cin)^2≤1/8)
    (hChoose4:μ^4*(5*Cin)≤1/8)
    (hActual3:R3out≤Cstep*(1+μ^2*R3))
    (hActual4:R4out≤Cstep*(1+μ^2*R3+μ^4*R3^2+μ^4*R4)):
    R3out≤2*Cout ∧ R4out≤5*Cout:=by
  have h3:μ^2*R3≤1/8:=(mul_le_mul_of_nonneg_left hR3 (by positivity)).trans hChoose3
  have h33:μ^4*R3^2≤1/8:=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR30 hR3 2) (by positivity)).trans hChoose33
  have h4:μ^4*R4≤1/8:=(mul_le_mul_of_nonneg_left hR4 (by positivity)).trans hChoose4
  have hc:0≤Cout:=by linarith
  constructor
  · calc
      _≤Cstep*(1+(1/8:ℝ)):=hActual3.trans
        (mul_le_mul_of_nonneg_left (by linarith) hCstep0)
      _≤Cout*(1+(1/8:ℝ)):=mul_le_mul_of_nonneg_right hCstep (by norm_num)
      _≤2*Cout:=by linarith
  · calc
      _≤Cstep*(1+3*(1/8:ℝ)):=hActual4.trans
        (mul_le_mul_of_nonneg_left (by linarith) hCstep0)
      _≤Cout*(1+3*(1/8:ℝ)):=mul_le_mul_of_nonneg_right hCstep (by norm_num)
      _≤5*Cout:=by linarith

/-- An explicit odd integer scale can be chosen AFTER the
actual input index cap C, before the later coupling delay.
The caller includes both transitions' original phase/analytic
thresholds in Lmin. -/
theorem actualOriginalClassicalOddScaleExists432(C:ℝ)(hC:1≤C)(Lmin:ℕ):
    ∃L:ℕ,Odd L ∧ Lmin≤L ∧ 0<L ∧
      ((L:ℝ)⁻¹)^2*(2*C)≤1/8 ∧
      ((L:ℝ)⁻¹)^4*(2*C)^2≤1/8 ∧
      ((L:ℝ)⁻¹)^4*(5*C)≤1/8:=by
  obtain ⟨k,hk⟩:=exists_nat_gt (max (Lmin:ℝ) (40*C+1))
  let L:=2*k+1
  have hL:0<L:=by dsimp [L];omega
  have hLr:0<(L:ℝ):=by exact_mod_cast hL
  have hkmin:(Lmin:ℝ)<k:=(le_max_left _ _).trans_lt hk
  have hkC:40*C+1<k:=(le_max_right _ _).trans_lt hk
  have hLarge:40*C≤(L:ℝ):=by dsimp [L];push_cast;linarith
  have hOne:1≤(L:ℝ):=by exact_mod_cast hL
  have hμ0:0≤(L:ℝ)⁻¹:=inv_nonneg.mpr hLr.le
  have hμ1:(L:ℝ)⁻¹≤1:=inv_le_one_of_one_le₀ hOne
  have h5:(L:ℝ)⁻¹*(5*C)≤1/8:=by
    rw [inv_mul_eq_div,div_le_iff₀ hLr]
    linarith
  have h2:(L:ℝ)⁻¹*(2*C)≤1/8:=by
    exact (mul_le_mul_of_nonneg_left (by linarith : 2*C≤5*C) hμ0).trans h5
  have hPow2:((L:ℝ)⁻¹)^2≤(L:ℝ)⁻¹:=by
    rw [pow_two]
    exact mul_le_of_le_one_right hμ0 hμ1
  have hPow4:((L:ℝ)⁻¹)^4≤(L:ℝ)⁻¹:=by
    have h:((L:ℝ)⁻¹)^2≤1:=hPow2.trans hμ1
    rw [show (4:ℕ)=2+2 by decide,pow_add]
    exact (mul_le_of_le_one_right (by positivity) h).trans hPow2
  have h3:((L:ℝ)⁻¹)^2*(2*C)≤1/8:=
    (mul_le_mul_of_nonneg_right hPow2 (by linarith)).trans h2
  have h33:((L:ℝ)⁻¹)^4*(2*C)^2≤1/8:=by
    have hs:(((L:ℝ)⁻¹)^2*(2*C))^2≤(1/8:ℝ)^2:=
      pow_le_pow_left₀ (by positivity) h3 2
    calc
      _=(((L:ℝ)⁻¹)^2*(2*C))^2:=by ring
      _≤(1/8:ℝ)^2:=hs
      _≤1/8:=by norm_num
  refine ⟨L,⟨k,by rfl⟩,?_,hL,h3,h33,
    (mul_le_mul_of_nonneg_right hPow4 (by linarith)).trans h5⟩
  have hkm:Lmin<k:=by exact_mod_cast hkmin
  dsimp [L]
  omega

/-- Exact history arithmetic at the actual varying admitted
index j(s), not a uniform fixed C over all j. The actual
physical recurrence must be produced at each step. -/
theorem actualOriginalClassicalHistoryCaps432
    (j:ℕ→ℕ)(Crec:ℕ→ℝ)(Cstep μ R3 R4:ℕ→ℝ)
    (hC:∀i,1≤Crec i)
    (hTrans:∀s,j (s+1)=j s∨j (s+1)+1=j s)
    (hStep:∀s,0≤Cstep s∧Cstep s≤Crec (j (s+1)))
    (hμ:∀s,0≤μ s)
    (hR0:∀s,0≤R3 s∧0≤R4 s)
    (hInit3:R3 0≤2*Crec (j 0))
    (hInit4:R4 0≤5*Crec (j 0))
    (hChoose3:∀s,(μ s)^2*(2*Crec (j s))≤1/8)
    (hChoose33:∀s,(μ s)^4*(2*Crec (j s))^2≤1/8)
    (hChoose4:∀s,(μ s)^4*(5*Crec (j s))≤1/8)
    (hActual3:∀s,R3 (s+1)≤Cstep s*(1+(μ s)^2*R3 s))
    (hActual4:∀s,R4 (s+1)≤Cstep s*(1+(μ s)^2*R3 s+
       (μ s)^4*(R3 s)^2+(μ s)^4*R4 s)):
    ∀s,R3 s≤2*Crec (j s)∧R4 s≤5*Crec (j s):=by
  intro s
  induction s with
  | zero=>exact ⟨hInit3,hInit4⟩
  | succ s ih=>
    exact actualOriginalClassicalStepCaps432 _ _ _ _ _ _ _ _
      (hC (j s)) (hC (j (s+1))) (hStep s).1 (hStep s).2 (hμ s)
      (hR0 s).1 (hR0 s).2 ih.1 ih.2 (hChoose3 s) (hChoose33 s) (hChoose4 s)
      (hActual3 s) (hActual4 s)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOriginalClassicalStepCaps432
#print axioms Step17Source.Occupied.Marked.actualOriginalClassicalOddScaleExists432
#print axioms Step17Source.Occupied.Marked.actualOriginalClassicalHistoryCaps432
