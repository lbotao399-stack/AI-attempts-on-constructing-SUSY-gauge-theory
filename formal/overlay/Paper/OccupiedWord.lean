import Paper.RawField
import Paper.OccupiedVacuum

/-! # Ordered adjoint gluinos in both color bases

The field insertion uses the inverse of the unitary color change.
At the reference projection the same substitution gives the charge
form, fixing the orientation for every background. -/

namespace Paper.Occupied
open Matrix YM.CF YM.CF.Lat YM.CF.SU YM.CF.Fock YM.CF.Index.Section
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
attribute [local instance] opCStarAlgebra
noncomputable section
variable {N : ℕ+}

theorem pair_real (N : ℕ+) (i j : Model N) :
    star (Cfield (uniqueR N) i j) = Cfield (uniqueR N) i j := by
  have a (i j : SpinIdx) : star (spinJ i j) = spinJ i j := by
    fin_cases i <;> fin_cases j <;> simp [spinJ]
  have b (i j : Sheet) : star (Pair.pairing i j) = Pair.pairing i j := by
    fin_cases i <;> fin_cases j <;> simp [Pair.pairing]
  obtain ⟨x,i,r,u⟩ := i
  obtain ⟨y,j,s,v⟩ := j
  simp [Cfield,jump_apply,localPair,Pair.fullM,Pair.pairM,Matrix.one_apply]
  split_ifs <;> simp only [starRingEnd_apply,star_mul,star_zero,a,b,mul_comm]

theorem pair_square (N : ℕ+) : Cfield (uniqueR N) * Cfield (uniqueR N) = -1 := by
  have h : star (Cfield (uniqueR N)) = -Cfield (uniqueR N) := by
    rw [← C_skew _ (unique_r N)]
    ext i j
    rw [Matrix.star_apply,transpose_apply,pair_real]
  have e := (C_unit _ (unique_r N)).2
  rw [h,mul_neg,neg_eq_iff_eq_neg] at e
  exact e

theorem inverse_pair (N : ℕ+) :
    let W := spread N (Complex.I • basis')
    Wᵀ * Cfield (uniqueR N) = onSpin realForm * Wᴴ := by
  intro W
  have h : Wᴴ * Cfield (uniqueR N) = onSpin realForm * Wᵀ := by
    rw [← spin_pair,← Matrix.mul_assoc,← Matrix.mul_assoc,
      show Wᴴ * W = 1 from (coordinates N).1,Matrix.one_mul]
    rfl
  have c : (onSpin (N:=N) realForm).map star = onSpin realForm := by
    rw [spin_conj]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [realForm]
  have j : (Cfield (uniqueR N)).map star = Cfield (uniqueR N) := by
    ext i l
    exact pair_real N i l
  have a := congrArg (fun X => X.map star) h
  have t {l m n : Type} [Fintype m] (A : Matrix l m ℂ) (B : Matrix m n ℂ) :
      (A*B).map star = A.map star * B.map star :=
    Matrix.map_mul (f:=starRingEnd ℂ)
  have u := (t Wᴴ (Cfield (uniqueR N))).symm.trans
    (a.trans (t (onSpin (N:=N) realForm) Wᵀ))
  rw [j,c,← conjTranspose_transpose,conjTranspose_conjTranspose,
    ← transpose_conjTranspose,transpose_transpose] at u
  exact u

section
variable {k n : Type} [Fintype k] [Fintype n] [DecidableEq k] [DecidableEq n]

theorem source_matrix (W : Matrix n k ℂ) (R S J : Op n) (P Q K : Op k)
    (p : Wᴴ * W = 1) (q : W * Wᴴ = 1) (h : Wᵀ * J = K * Wᴴ)
    (r : R * W = W * P) (s : S * W = W * Q) :
    Wᵀ * (J * (R+S-1)) = K * (P+Q-1) * Wᴴ := by
  have a (X : Op n) (Y : Op k) (e : X * W = W * Y) :
      Wᴴ * X = Y * Wᴴ := by
    calc
      Wᴴ * X = Wᴴ * (X * W) * Wᴴ := by
        rw [Matrix.mul_assoc,Matrix.mul_assoc,q,Matrix.mul_one]
      _ = Y * Wᴴ := by rw [e,← Matrix.mul_assoc,p,Matrix.one_mul]
  rw [← Matrix.mul_assoc,h,Matrix.mul_assoc,Matrix.mul_sub,Matrix.mul_add,
    a R P r,a S Q s,Matrix.mul_one,Matrix.mul_assoc,Matrix.sub_mul,Matrix.add_mul,
    Matrix.one_mul]
end

theorem spin_source (N : ℕ+) :
    onSpin (N:=N) realForm = onSpin chargeConj * onSpin gammaFive := by
  rw [spin_mul]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [chargeConj,gammaFive,realForm,Matrix.mul_apply,Fin.sum_univ_four]

theorem reference_source (N : ℕ+) :
    onSpin realForm * (plus N + plus N - 1) = onSpin chargeConj := by
  have h : plus N + plus N - 1 = onSpin gammaFive := by
    rw [plus]
    module
  rw [h,spin_source,mul_assoc,spin_mul,five_sq,spin_one,mul_one]

theorem overlap_source (cut : Lattice N) (U : GaugeField N) (h : Regular U) :
    onSpin realForm * (positivePart cut U + plus N - 1) = onSpin chargeConj * overlap cut U := by
  rw [spin_source,mul_assoc,← overlap_is cut U h,overlap_split]
  have e : onSpin (N:=N) gammaFive * onSpin gammaFive = 1 := by
    rw [spin_mul,five_sq,spin_one]
  congr 1
  unfold plus positivePart
  rw [mul_sub,mul_add,mul_smul_comm,mul_add,mul_one,e]
  module

/-- Pull an ordered target insertion to the symmetric square basis. -/
def gluinoOperator (A : Grassmann N) : FC (Model N) :=
  rawField _ (C_skew _ (unique_r N)) (subst (spread N (Complex.I • basis'))ᴴ A)

/-- The filled reference has exactly the phase specified by the target bra. -/
theorem reference_filled (N : ℕ+) :
    filled (cutM (upperP N)) (Cfield (uniqueR N)) = linearB N := by
  rw [filled,cutLine,cut_oneAct]
  rfl

theorem occupied_word (cut : Lattice N) (V : Bkg N)
    (h : PlaqBound matter V (1/60)) (A : Grassmann N) :
    inner ℂ (linearB N) (acts (gluinoOperator A) (filled (occP cut V) (Cfield (uniqueR N)))) *
      massIntegral N =
      berezin (gaussian (onSpin chargeConj * overlap cut (fun e => ofE (V e))) * A) := by
  let U : GaugeField N := fun e => ofE (V e)
  let W := spread N (Complex.I • basis')
  let Q := cutM (upperP N)
  let J := Cfield (uniqueR N)
  have r : Regular U := (same_band V).mp h
  have t : PlaqBound adE V (1/60) := by
    intro x i j hij
    rw [← same_distance]
    exact h x i j hij
  obtain ⟨p,q⟩ := coordinates N
  have f : occP cut V = W * positivePart cut U * Wᴴ := occupied cut V h t
  have e : occP cut V * J = J * (occP cut V)ᵀ := by
    unfold J
    rw [f,← spin_pair]
    exact transport_pair _ _ _ p (positive_pair cut U r)
  have b : Q * J = J * Qᵀ := by
    unfold Q
    rw [self_t]
    exact onsite_ref _
  have l : occP cut V * W = W * positivePart cut U := by
    rw [f,Matrix.mul_assoc,p,Matrix.mul_one]
  have u := source_matrix W (occP cut V) Q J _ _ _ p q (inverse_pair N) l (upper_color N)
  have v := source_matrix W Q Q J _ _ _ p q (inverse_pair N) (upper_color N) (upper_color N)
  rw [overlap_source _ _ r] at u
  rw [reference_source] at v
  have c : (onSpin (N:=N) chargeConj)ᵀ = -onSpin chargeConj := by
    rw [spin_transpose,charge_skew,spin_neg]
  have m : (onSpin chargeConj * overlap cut U)ᵀ = -(onSpin chargeConj * overlap cut U) := by
    rw [transpose_mul,c,mul_neg,overlap_transpose cut U r]
  rw [← reference_filled]
  exact ordered_pair J (occP cut V) Q (C_skew _ (unique_r N)) (pair_square N)
    (pair_real N) (occProj _ _ h) (cutM_idp _) e b Wᴴ W p q _ _ m c u v A

end
end Paper.Occupied
