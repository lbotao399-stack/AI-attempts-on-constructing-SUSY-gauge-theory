import ActualLinkedQuaternionic

/-! Literal occupied-Ward matrix identities, replacing the historical
coarse Wilson analytic prerequisites with the exact already-linked owner
D, J and projection. -/
namespace Step17Source.Occupied.Native
noncomputable section
open Matrix Complex
open scoped Matrix.Norms.L2Operator
open Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 (Op Slot chir charge overlap majoranaMatrix masslessTuning)
open XuGap.ActualU2QuaternionicBasis
variable (N : ℕ+)

def chirPlus : Op N.val := (1/2:ℂ) • (1+chir)
def chirMinus : Op N.val := (1/2:ℂ) • (1-chir)

theorem chir_reindex :
    reindexOp N (targetCut N) (chir (n:=N.val)) = Paper.onSpin Paper.gammaFive := by
  rw [XuGap.ActualFiniteSU2OverlapU01.chir,spin_equal]
  rfl

theorem plus_reindex :
    reindexOp N (targetCut N) (chirPlus N) = (1/2:ℝ) • (1+Paper.onSpin Paper.gammaFive) := by
  unfold chirPlus
  rw [show (1/2:ℂ)=((1/2:ℝ):ℂ) by norm_num,reindex_real_smul,map_add,map_one,chir_reindex]

theorem minus_reindex :
    reindexOp N (targetCut N) (chirMinus N) = (1/2:ℝ) • (1-Paper.onSpin Paper.gammaFive) := by
  unfold chirMinus
  rw [show (1/2:ℂ)=((1/2:ℝ):ℂ) by norm_num,reindex_real_smul,map_sub,map_one,chir_reindex]

theorem chirMinus_eq_compl : chirMinus N=1-chirPlus N := by
  unfold chirPlus chirMinus
  module

theorem charge_eq : (charge : Op N.val)= -(J N * chir) := by
  apply (reindexOp N (targetCut N)).injective
  rw [map_neg,map_mul,charge_equal,reindex_J,chir_reindex,Paper.spin_mul,←Paper.spin_neg]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Step17Source.Bilinear.originalCharge,Paper.realForm,Paper.gammaFive,Matrix.mul_apply,Fin.sum_univ_succ]

theorem occupation_chir_complement (U : Paper.GaugeField (N*2))
    (h : Paper.Regular (Paper.fermionLinks U)) :
    chir * overlap (linkedConfig N U) =
      occupiedLinked N U * chirPlus N - (1-occupiedLinked N U)*chirMinus N := by
  apply (reindexOp N (targetCut N)).injective
  rw [map_mul,map_sub,map_mul,map_mul,map_sub,map_one,occupied_reindex,plus_reindex,minus_reindex,chir_reindex]
  have ho : reindexOp N (targetCut N) (overlap (linkedConfig N U)) =
      Paper.overlap (targetCut N) (Paper.fermionLinks U) := overlap_equal N _ _ h
  rw [ho]
  let P := ownerPi N U
  let Qm : Paper.FieldOp N := (1/2:ℝ) • (1-Paper.onSpin Paper.gammaFive)
  let Qp : Paper.FieldOp N := (1/2:ℝ) • (1+Paper.onSpin Paper.gammaFive)
  have e : Qp+Qm=1 := by dsimp [Qp,Qm]; module
  have he := ownerPi_split N U h
  change P = Qm + Paper.onSpin Paper.gammaFive * Paper.overlap (targetCut N) (Paper.fermionLinks U) at he
  change _ = P*Qp - (1-P)*Qm
  rw [sub_mul,one_mul]
  rw [show P*Qp - (Qm - P*Qm) = P*(Qp+Qm)-Qm by rw [mul_add]; abel,e,mul_one,he]
  abel

theorem occupied_bar_intertwine (β : ℝ) {c : Paper.SU2 → ℝ} (hc : Paper.IsCutoff c)
    (U : Paper.GaugeField (N*2)) (hw : Paper.wilsonWeight β c U ≠ 0) :
    (occupiedLinked N U).map star * J N=J N*occupiedLinked N U := by
  have hh := actual_occupied_quaternionic N β hc U hw
  have h2 := congrArg (fun A:Op N.val=>A.map (starRingEnd ℂ)) hh
  simp only [Matrix.map_mul] at h2
  change (occupiedLinked N U).map star * ((J N).map star)=
    ((J N).map star)*(((occupiedLinked N U).map star).map star) at h2
  have he:((occupiedLinked N U).map star).map star=occupiedLinked N U := by ext i j; exact star_star _
  rw [J_real,he] at h2
  exact h2

/-- Exact historical occupied-Ward A-projection identities for actual
linked A=C_o D. Their proof is undivided at singular D. -/
theorem actual_A_projection_identities (β : ℝ) {c : Paper.SU2 → ℝ} (hc : Paper.IsCutoff c)
    (U : Paper.GaugeField (N*2)) (hw : Paper.wilsonWeight β c U ≠ 0) :
    ((occupiedLinked N U).map star)*(charge*overlap (linkedConfig N U))=
      -J N*occupiedLinked N U*chirPlus N ∧
      (-(1-occupiedLinked N U))*J N*(charge*overlap (linkedConfig N U))=
        (1-occupiedLinked N U)*chirMinus N := by
  let P:=occupiedLinked N U
  let Q:Op N.val:=1-P
  let A:Op N.val:=charge*overlap (linkedConfig N U)
  have reg := (Paper.wilsonFamily N β hc).regular U hw
  have hP:P*P=P:=(occupied_projection N U reg).1
  have hPQ:P*Q=0 := by dsimp [Q]; rw [mul_sub,mul_one,hP,sub_self]
  have hQP:Q*P=0 := by dsimp [Q]; rw [sub_mul,one_mul,hP,sub_self]
  have hQ:Q*Q=Q := by change (1-P)*(1-P)=1-P; rw [mul_sub,sub_mul,mul_one,mul_one,hQP,sub_zero]
  have hA : A= -J N*(P*chirPlus N-Q*chirMinus N) := by
    unfold A
    rw [charge_eq N,neg_mul,neg_mul, mul_assoc,occupation_chir_complement N U reg]
  have hPJ : P.map star*J N=J N*P:=occupied_bar_intertwine N β hc U hw
  have hPX : P*(P*chirPlus N-Q*chirMinus N)=P*chirPlus N := by
    rw [mul_sub,←mul_assoc P P,hP,←mul_assoc P Q,hPQ,zero_mul,sub_zero]
  have hQX : Q*(P*chirPlus N-Q*chirMinus N)= -(Q*chirMinus N) := by
    rw [mul_sub,←mul_assoc Q P,hQP,zero_mul,←mul_assoc Q Q,hQ,zero_sub]
  constructor
  · change P.map star*A= -J N*P*chirPlus N
    rw [hA]
    calc
      _ = -(P.map star*J N)*(P*chirPlus N-Q*chirMinus N) := by simp [mul_assoc]
      _ = -(J N*P)*(P*chirPlus N-Q*chirMinus N) := by rw [hPJ]
      _ = -J N*(P*(P*chirPlus N-Q*chirMinus N)) := by simp [mul_assoc]
      _ = _ := by rw [hPX,mul_assoc]
  · change (-Q)*J N*A=Q*chirMinus N
    rw [hA]
    calc
      _ = Q*(J N*J N)*(P*chirPlus N-Q*chirMinus N) := by simp [mul_assoc]
      _ = -(Q*(P*chirPlus N-Q*chirMinus N)) := by rw [J_square,mul_neg,mul_one,neg_mul]
      _ = _ := by rw [hQX,neg_neg]

/-- Chirality reference is the actual fixed plus occupied subspace.
Its paired basis uses the same physical J, not a new phase convention. -/
theorem chirPlus_quaternionic :
    chirPlus N*J N = J N*(chirPlus N).map star := by
  apply (reindexOp N (targetCut N)).injective
  rw [map_mul,map_mul,reindex_conj,plus_reindex,reindex_J,Paper.conj_half,Paper.spin_conj,Paper.five_conj]
  rw [smul_mul_assoc,mul_smul_comm,add_mul,mul_add,one_mul,mul_one,Paper.spin_mul,Paper.spin_mul,Paper.five_real]

def plusRange : Submodule ℂ (Euc N) := LinearMap.range (Matrix.toEuclideanLin (chirPlus N))

theorem plusRange_invariant (x : Euc N) (hx:x∈plusRange N) :
    antiunitary N x ∈ plusRange N := by
  obtain ⟨v,rfl⟩:=hx
  refine ⟨antiunitary N v,?_⟩
  unfold antiunitary
  rw [conjugate_matrix_vector]
  ext i
  simp only [Matrix.toLpLin_apply]
  change (chirPlus N *ᵥ (J N *ᵥ fun j=>cvec N v j)) i =
    (J N *ᵥ ((chirPlus N).map star *ᵥ fun j=>cvec N v j)) i
  rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,chirPlus_quaternionic]

theorem actual_reference_paired_basis :
    ∃ L : List (Euc N × Euc N), GoodPairs (antiunitary N) (plusRange N) L :=
  quaternionic_basis_exists (antiunitary N) (antiunitary_square N) (antiunitary_neg N) (antiunitary_inner N)
    (plusRange N) (plusRange_invariant N)

end
end Step17Source.Occupied.Native
#print axioms Step17Source.Occupied.Native.chir_reindex
#print axioms Step17Source.Occupied.Native.plus_reindex
#print axioms Step17Source.Occupied.Native.minus_reindex
#print axioms Step17Source.Occupied.Native.charge_eq
#print axioms Step17Source.Occupied.Native.occupation_chir_complement
#print axioms Step17Source.Occupied.Native.occupied_bar_intertwine
#print axioms Step17Source.Occupied.Native.actual_A_projection_identities
#print axioms Step17Source.Occupied.Native.chirPlus_quaternionic
#print axioms Step17Source.Occupied.Native.actual_reference_paired_basis
