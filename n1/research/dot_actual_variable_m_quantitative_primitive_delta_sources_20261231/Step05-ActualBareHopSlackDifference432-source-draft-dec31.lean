import ActualBareWilsonGroupedSignRowTail432

/-! Actual first MID Wilson H/T difference on ALL raw unitary gauge
fields at SAME antiperiodic cut. No regular spectral gap or changing
physical field. Literal finite spin/colour row Schur, no volume. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Matrix YM.CF
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder BigOperators
attribute [local instance] YM.CF.opCStarAlgebra
variable {N:ℕ+}

def actualBareAdjointDelta432(V W:Paper.GaugeField N)(ε:ℝ):Prop:=
  ∀l a b,‖Paper.adjoint (V l) a b-Paper.adjoint (W l) a b‖≤ε

/-- Both actual spin monomial matrices are row/column norm 1,
certified by explicit finite gamma matrices, not a spectral input. -/
theorem actualGammaRowNorm432(i s:Fin 4):∑t,‖Paper.gamma i s t‖=1:=by
  fin_cases i <;> fin_cases s <;> simp [Paper.gamma,Fin.sum_univ_four]
theorem actualGammaColNorm432(i t:Fin 4):∑s,‖Paper.gamma i s t‖=1:=by
  fin_cases i <;> fin_cases t <;> simp [Paper.gamma,Fin.sum_univ_four]
theorem actualGammaFiveRowNorm432(s:Fin 4):∑t,‖Paper.gammaFive s t‖=1:=by
  fin_cases s <;> simp [Paper.gammaFive,Fin.sum_univ_four]
theorem actualGammaFiveColNorm432(t:Fin 4):∑s,‖Paper.gammaFive s t‖=1:=by
  fin_cases t <;> simp [Paper.gammaFive,Fin.sum_univ_four]

theorem actualOnSpinNorm432(S:Matrix (Fin 4) (Fin 4) ℂ)
    (hr:∀s:Fin 4,∑t:Fin 4,‖S s t‖≤1)(hc:∀t:Fin 4,∑s:Fin 4,‖S s t‖≤1):
    ‖(Paper.onSpin (N:=N) S:Paper.FieldOp N)‖≤1:=by
  classical
  exact YM.CF.Branch.schur (fun p q:Paper.Component N=>‖Paper.onSpin S p q‖) _
    1 (by norm_num) (fun _ _=>le_rfl)
    (by
      intro p
      rcases p with ⟨x,s,a⟩
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type,Paper.onSpin,Matrix.one_apply]
      simp [norm_mul,hr s])
    (by
      intro q
      rcases q with ⟨y,t,b⟩
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type,Paper.onSpin,Matrix.one_apply]
      simp [norm_mul,hc t])

theorem actualBareHopDeltaEntry432(V W:Paper.GaugeField N)(cut:Paper.Lattice N)
    (i:Fin 4)(ε:ℝ)(hε:0≤ε)(h:actualBareAdjointDelta432 V W ε)
    (p q:Paper.Component N):
    ‖(Paper.hopping cut V i-Paper.hopping cut W i) p q‖≤
      if p.1+Paper.unitStep i=q.1 ∧ p.2.1=q.2.1 then ε else 0:=by
  unfold Paper.hopping
  rw [Matrix.sub_apply]
  by_cases hy:p.1+Paper.unitStep i=q.1 <;>
    by_cases hs:p.2.1=q.2.1
  · simp only [hy,hs,if_true,true_and,Matrix.of_apply,Matrix.one_apply,one_mul]
    rw [←mul_sub,norm_mul]
    split <;> simp [h]
  · simp [hy,hs]
  · simp [hy,hs]
  · simp [hy,hs]

/-- One actual shift, not a volume estimate: one site, one spin,
three color entries. Reverse is its unchanged adjoint. -/
theorem actualBareHopDeltaNorm432(V W:Paper.GaugeField N)(cut:Paper.Lattice N)
    (i:Fin 4)(ε:ℝ)(hε:0≤ε)(h:actualBareAdjointDelta432 V W ε):
    ‖Paper.hopping cut V i-Paper.hopping cut W i‖≤3*ε:=by
  classical
  let E:Paper.FieldOp N:=Paper.hopping cut V i-Paper.hopping cut W i
  let b(p q:Paper.Component N):ℝ:=if p.1+Paper.unitStep i=q.1 ∧ p.2.1=q.2.1 then ε else 0
  refine YM.CF.Branch.schur b E (3*ε) (by positivity) (actualBareHopDeltaEntry432 V W cut i ε hε h) ?_ ?_
  · intro p
    rcases p with ⟨x,s,a⟩
    unfold b
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    simp [Finset.sum_ite_eq,Finset.sum_ite_irrel]
  · intro q
    rcases q with ⟨y,t,a⟩
    unfold b
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type,eq_sub_iff_add_eq,eq_comm]
    simp [Finset.sum_ite_eq,Finset.sum_ite_irrel]

theorem actualBareMIDHDelta432(V W:Paper.GaugeField N)(ε:ℝ)(hε:0≤ε)
    (h:actualBareAdjointDelta432 V W ε):
    ‖actualBareMIDH V-actualBareMIDH W‖≤24*ε:=by
  let D(i:Fin 4):Paper.FieldOp N:=Paper.hopping (actualBareMIDCut N) V i-
    Paper.hopping (actualBareMIDCut N) W i
  have hD:∀i,‖D i‖≤3*ε:=fun i=>actualBareHopDeltaNorm432 V W _ i ε hε h
  have hg:∀i:Fin 4,‖(Paper.onSpin (N:=N) (Paper.gamma i):Paper.FieldOp N)‖≤1:=
    fun i=>actualOnSpinNorm432 _ (fun s=>(actualGammaRowNorm432 i s).le)
      (fun t=>(actualGammaColNorm432 i t).le)
  have hg5:‖(Paper.onSpin (N:=N) Paper.gammaFive:Paper.FieldOp N)‖≤1:=
    actualOnSpinNorm432 _ (fun s=>(actualGammaFiveRowNorm432 s).le)
      (fun t=>(actualGammaFiveColNorm432 t).le)
  have he:actualBareMIDH V-actualBareMIDH W=
      Paper.onSpin Paper.gammaFive *
      (∑i:Fin 4,(-(1/2:ℝ) • (D i+star (D i)))+
        Paper.onSpin (Paper.gamma i)*((1/2:ℝ) • (D i-star (D i)))):=by
    unfold actualBareMIDH Paper.hermitianWilson Paper.wilson
    rw [←mul_sub,←Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    unfold D
    simp only [star_sub,smul_add,smul_sub,mul_add,mul_sub]
    abel
  rw [he]
  apply (norm_mul_le _ _).trans
  have hsum:‖(∑i:Fin 4,(-(1/2:ℝ) • (D i+star (D i)))+
      Paper.onSpin (Paper.gamma i)*((1/2:ℝ) • (D i-star (D i))):Paper.FieldOp N)‖≤24*ε:=by
    apply (norm_sum_le _ _).trans
    calc
      _≤∑i:Fin 4,6*ε:=by
        apply Finset.sum_le_sum
        intro i _
        have h1:‖(-(1/2:ℝ)) • (D i+star (D i))‖≤3*ε:=by
          rw [norm_smul,Real.norm_eq_abs,abs_of_nonpos (by norm_num)]
          apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)).trans
          rw [norm_star]
          linarith [hD i]
        have h2:‖(1/2:ℝ) • (D i-star (D i))‖≤3*ε:=by
          rw [norm_smul,Real.norm_of_nonneg (by norm_num)]
          apply (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num)).trans
          rw [norm_star]
          linarith [hD i]
        exact (norm_add_le _ _).trans (by
          have hh:‖Paper.onSpin (N:=N) (Paper.gamma i)*((1/2:ℝ) • (D i-star (D i)))‖≤3*ε:=
            (norm_mul_le _ _).trans (by
              exact (mul_le_mul (hg i) h2 (norm_nonneg _) (by norm_num)).trans_eq (one_mul _))
          linarith)
      _=_:=by simp;ring
  exact (mul_le_mul hg5 hsum (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)

theorem actualBareMIDSlackDelta432(V W:Paper.GaugeField N)(ε:ℝ)(hε:0≤ε)
    (h:actualBareAdjointDelta432 V W ε):
    ‖actualBareMIDSlack V-actualBareMIDSlack W‖≤(26*24/256:ℝ)*ε:=by
  let A:=actualBareMIDH V
  let B:=actualBareMIDH W
  have he:actualBareMIDSlack V-actualBareMIDSlack W=
      (-(1/256:ℝ)) • ((A-B)*A+B*(A-B)):=by
    unfold actualBareMIDSlack A B
    rw [pow_two,pow_two]
    simp only [smul_add,smul_sub,neg_smul,mul_sub,sub_mul]
    abel
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonpos (by norm_num)]
  have hD:=actualBareMIDHDelta432 V W ε hε h
  have ha:=actualBareMIDHNorm V
  have hb:=actualBareMIDHNorm W
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)).trans
  have h0:‖(A-B)*A‖≤(24*ε)*13:=(norm_mul_le _ _).trans
    (mul_le_mul hD ha (norm_nonneg _) (by positivity))
  have h1:‖B*(A-B)‖≤13*(24*ε):=(norm_mul_le _ _).trans
    (mul_le_mul hb hD (norm_nonneg _) (by norm_num))
  linarith only [h0,h1]

/-- Fixed finite physical power, no extra spectral regularity. -/
theorem actualBareMIDSlackPowerDelta432(V W:Paper.GaugeField N)(ε:ℝ)
    (hε:0≤ε)(h:actualBareAdjointDelta432 V W ε)(k:ℕ):
    ‖(actualBareMIDSlack V)^k-(actualBareMIDSlack W)^k‖≤
      (k:ℝ)*2^k*((26*24/256:ℝ)*ε):=by
  let A:=actualBareMIDSlack V
  let B:=actualBareMIDSlack W
  let δ:ℝ:=(26*24/256:ℝ)*ε
  have hδ:‖A-B‖≤δ:=actualBareMIDSlackDelta432 V W ε hε h
  have hA:‖A‖≤2:=actualBareMIDSlackNormAll V
  have hB:‖B‖≤2:=actualBareMIDSlackNormAll W
  change ‖A^k-B^k‖≤(k:ℝ)*2^k*δ
  induction k with
  | zero=>simp
  | succ k ih=>
    have he:A^(k+1)-B^(k+1)=(A-B)*A^k+B*(A^k-B^k):=by
      rw [pow_succ',pow_succ']
      noncomm_ring
    rw [he]
    have hpow:‖A^k‖≤2^k:=(norm_pow_le ..).trans (pow_le_pow_left₀ (norm_nonneg _) hA _)
    have h0:‖(A-B)*A^k‖≤δ*2^k:=(norm_mul_le _ _).trans
      (mul_le_mul hδ hpow (norm_nonneg _) (by positivity))
    have h1:‖B*(A^k-B^k)‖≤2*((k:ℝ)*2^k*δ):=(norm_mul_le _ _).trans
      (mul_le_mul hB ih (norm_nonneg _) (by positivity))
    exact (norm_add_le _ _).trans (by rw [pow_succ,Nat.cast_succ];nlinarith only [h0,h1,show 0≤δ*2^k by positivity])

end Step17Source.Occupied.HardTwo
