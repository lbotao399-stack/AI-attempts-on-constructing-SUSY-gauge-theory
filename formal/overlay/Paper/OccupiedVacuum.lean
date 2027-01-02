import Paper.ColorBasis
import Paper.PfSign
import Paper.GramOverlap
import YM.CF.Lattice.Reference

/-! # The signed matrix element in the two color bases

The constant in the reference bra is its own Pfaffian. It cancels
the phase in the occupied component. No division by the massless
Pfaffian occurs. -/

namespace Paper.Occupied
open Matrix YM.CF YM.CF.Lat YM.CF.SU YM.CF.Fock YM.CF.Index.Section
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
attribute [local instance] opCStarAlgebra
noncomputable section
variable {N : ℕ+}

theorem positive_pair (cut : Lattice N) (U : GaugeField N) (h : Regular U) :
    positivePart cut U * onSpin realForm = onSpin realForm * (positivePart cut U)ᵀ := by
  have m : ∀ A B : FieldOp N, (A*B).map star = A.map star * B.map star :=
    fun A B => (starRingEnd ℂ).mapMatrix.map_mul A B
  have a : hermitianWilson cut U * onSpin realForm =
      onSpin realForm * (hermitianWilson cut U).map star := by
    unfold hermitianWilson
    rw [m,spin_conj,five_conj,mul_assoc,← wilson_conj,← mul_assoc,← mul_assoc,spin_mul,
      spin_mul,five_real]
  have s := band adjointHom U cut (plaq_regular U h)
  have l : IsSelfAdjoint (hermitianWilson cut U) :=
    Matrix.isHermitian_iff_isSelfAdjoint.mp (step02 cut U h).1
  have c : (hermitianWilson cut U).map star = (hermitianWilson cut U)ᵀ := by
    nth_rw 1 [← l.star_eq]
    ext i j
    simp
  rw [c] at a
  obtain ⟨q,e⟩ := cfc_is_polynomial _ l Real.sign
  rw [positivePart,projector,polarity_is s,hermitian_is,e,transpose_smul,transpose_add,
    transpose_one,transpose_aeval,smul_mul_assoc,mul_smul_comm,add_mul,mul_add,
    one_mul,mul_one,intertwine_aeval a q]

theorem upper_color (N : ℕ+) :
    let W := spread N (Complex.I • basis')
    cutM (upperP N) * W = W * plus N := by
  intro W
  have k : plus N = spin N (Fin 3) (cutM plusHalf) := by
    rw [spin_is,raising,plus]
    ext ⟨x,i,a⟩ ⟨y,j,b⟩
    by_cases t : x = y
    · subst t
      by_cases r : a = b
      · subst r
        simp [onSpin,Complex.real_smul,show grading = gammaFive from rfl,
          Matrix.one_apply,mul_add]
      simp [onSpin,r,Matrix.one_apply]
    simp [onSpin,t]
  rw [k,plane_diag]
  exact carry_spin _ _

section
variable {n k : Type} [Fintype n] [Fintype k] [DecidableEq k]

/-- Invariant pairing transported by congruence, projection by similarity. -/
theorem transport_pair (W : Matrix n k ℂ) (P J : Op k) (p : Wᴴ * W = 1)
    (a : P * J = J * Pᵀ) :
    W * P * Wᴴ * (W * J * Wᵀ) = W * J * Wᵀ * (W * P * Wᴴ)ᵀ := by
  have t : Wᵀ * Wᴴᵀ = 1 := by rw [← transpose_mul,p,transpose_one]
  rw [transpose_mul,transpose_mul,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc (W * P),
    p,Matrix.mul_one,Matrix.mul_assoc W P,a,← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,
    Matrix.mul_assoc (W * J) Wᵀ,t,Matrix.mul_one]

variable [DecidableEq n]

/-- No choice of an ordering of the two color bases enters the determinant. -/
theorem transport_det (W : Matrix n k ℂ) (D : Op k) (p : Wᴴ * W = 1) (q : W * Wᴴ = 1) :
    (W * D * Wᴴ).det = D.det := by
  have h := det_one_add_mul_comm (W * (D-1)) Wᴴ
  rwa [Matrix.mul_sub W D,Matrix.mul_one,Matrix.sub_mul,q,Matrix.mul_sub,← Matrix.mul_assoc,p,Matrix.one_mul,add_sub_cancel,
    add_sub_cancel] at h

theorem transport_split (W : Matrix n k ℂ) (P L D : Op k) (R S : Op n)
    (p : Wᴴ * W = 1) (q : W * Wᴴ = 1)
    (r : R = W * P * Wᴴ) (s : S * W = W * L) (d : D = L * P + (1-L) * (1-P)) :
    W * D * Wᴴ = S * R + (1-S) * (1-R) := by
  have h : R * W = W * P := by rw [r,Matrix.mul_assoc,p,Matrix.mul_one]
  have a : (1-S) * W = W * (1-L) := by
    rw [Matrix.sub_mul,Matrix.one_mul,s,Matrix.mul_sub,Matrix.mul_one]
  have b : (1-R) * W = W * (1-P) := by
    rw [Matrix.sub_mul,Matrix.one_mul,h,Matrix.mul_sub,Matrix.mul_one]
  rw [d,Matrix.mul_add,← Matrix.mul_assoc,← s,Matrix.mul_assoc S,← h,
      ← Matrix.mul_assoc W (1-L),← a,Matrix.mul_assoc (1-S),← b,Matrix.add_mul]
  simp only [Matrix.mul_assoc,q,Matrix.mul_one]
end

/-- The sign, norm, and phase of the fixed-field occupied line in the
symmetric square basis. This includes singular massless overlap operators. -/
theorem occupied_vacuum (cut : Lattice N) (V : Bkg N)
    (h : PlaqBound matter V (1/60)) (v : Lattice N → Lat.Vect) :
    ‖filled (occP cut V) (Cfield v)‖ = 1 ∧
    inner ℂ (linearB N) (filled (occP cut V) (Cfield v)) =
      gluinoIntegral cut (fun e => ofE (V e)) 0 0 := by
  let U : GaugeField N := fun e => ofE (V e)
  let W := spread N (Complex.I • basis')
  have r : Regular U := (same_band V).mp h
  have g : PlaqBound adE V (1/60) := by
    intro x i j hij
    rw [← same_distance]
    exact h x i j hij
  obtain ⟨p,q⟩ := coordinates N
  have f : occP cut V = W * positivePart cut U * Wᴴ := occupied cut V h g
  have e : occP cut V * Cfield v = Cfield v * (occP cut V)ᵀ := by
    rw [f,← spin_pair]
    exact transport_pair _ _ _ p (positive_pair cut U r)
  have o := occProj cut V h
  have c : Cfield v = Cfield (uniqueR N) := rfl
  have k : Cfield v * star (Cfield v) = 1 := by rw [c]; exact (C_unit _ (unique_r N)).2
  have j : (Cfield v)ᵀ = -Cfield v := by rw [c]; exact C_skew _ (unique_r N)
  refine ⟨pair_norm _ _ o e k j,?_⟩
  have d := transport_split W _ _ _ _ _ p q f (upper_color N) (split cut U r)
  exact signed_vacuum (upperP N) (occP cut V) (Cfield v) _ o e (onsite_ref v)
    (unit_phase N) d _ (gluino_nonneg cut U r) (by
      rw [transport_det _ _ p q,gluino_sq cut U r,massless])

theorem fine_vacuum (cut : Lattice N) (U : GaugeField (N*2))
    (h : Regular (fermionLinks U)) (v : Lattice N → Lat.Vect) :
    let V := Cube.links (fun e => toE (U e))
    inner ℂ (linearB N) (sectionJ cut V v) = gluinoIntegral cut (fermionLinks U) 0 0 := by
  intro V
  have e : (fun z => ofE (V z)) = fermionLinks U := links_is U
  have g := (same_band V).mpr (e.symm ▸ h)
  obtain ⟨p,q⟩ := occupied_vacuum cut V g v
  rw [sectionJ,anchored,p,Complex.ofReal_one,inv_one,one_smul,q,e]
end
end Paper.Occupied
