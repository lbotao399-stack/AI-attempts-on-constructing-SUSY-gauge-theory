import Paper.Majorana
import Paper.Berezin
import Paper.Partition
import Paper.GluinoGap

/-! # Integrating the quadratic gluino of Step 7

The averaging paths use the antiperiodic signs. Their real transports
act trivially on spin. Evaluate the top coefficient in the orientation
of the target and obtain a real local sum for the logarithm. -/

namespace Paper.Majorana
open Matrix Complex
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section
variable {N : ℕ+} (b : ℕ) (cut : Lattice N) (U : GaugeField N)

private lemma product (g h : unitaryGroup (Fin 3) ℂ) (hg : g.val.map star=g.val)
    (hh : h.val.map star=h.val) : (g*h).val.map star=(g*h).val := by
  have e : (g.val*h.val).map star = g.val.map star*h.val.map star :=
    (starRingEnd ℂ).mapMatrix.map_mul _ _
  rw [hg,hh] at e
  exact e

private lemma edge (e : Lattice N × Fin 4) :
    (gluinoLink cut U e).val.map star=(gluinoLink cut U e).val := by
  apply product
  · split_ifs
    · change (-1 : Matrix (Fin 3) (Fin 3) ℂ).map star = -1
      ext i j
      simp [Matrix.one_apply]
    · exact (starRingEnd ℂ).mapMatrix.map_one
  · ext i j
    exact adjoint_real (U e) i j

private lemma transport (x : Lattice N) :
    (frame b (gluinoLink cut U) x).val.map star=(frame b (gluinoLink cut U) x).val := by
  have r (y : Lattice N) (i : Fin 4) (k : ℕ) :
      (line (gluinoLink cut U) y i k).val.map star=(line (gluinoLink cut U) y i k).val := by
    induction k with
    | zero => exact (starRingEnd ℂ).mapMatrix.map_one
    | succ k ih => exact product _ _ ih (edge cut U _)
  exact product _ _ (product _ _ (product _ _ (r _ _ _) (r _ _ _)) (r _ _ _)) (r _ _ _)

/-- A boundary sign is real even for a path meeting the seam. -/
lemma transpose : star (gluinoAverage b cut U)=(gluinoAverage b cut U)ᵀ := by
  ext p q
  change star (gluinoAverage b cut U q p) = gluinoAverage b cut U q p
  simp only [gluinoAverage,of_apply]
  split_ifs
  · rw [star_mul',star_sum]
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun d _ => ?_
      split_ifs
      · exact congrArg (fun A : Matrix (Fin 3) (Fin 3) ℂ => A q.2.2 p.2.2) (transport b cut U p.1)
      · exact star_zero _
  · exact star_zero _

lemma spin (S : Matrix (Fin 4) (Fin 4) ℂ) :
    onSpin S*gluinoAverage b cut U=gluinoAverage b cut U*onSpin S := by
  ext ⟨x,s,i⟩ ⟨y,t,j⟩
  rw [spin_left,spin_right]
  by_cases h : ∀ l, offset b x l=0 <;> simp [gluinoAverage,h,mul_ite,mul_comm]

lemma transpose_spin (S : Matrix (Fin 4) (Fin 4) ℂ) :
    onSpin S*(gluinoAverage b cut U)ᵀ=(gluinoAverage b cut U)ᵀ*onSpin S := by
  have h := congrArg Matrix.transpose (spin b cut U Sᵀ).symm
  simpa only [transpose_mul,spin_transpose,transpose_transpose] using h

/-- The sign and square of the normalized Majorana integral of precisely
the matrix that occurs in the fluctuation bound. -/
theorem fluctuation {c : ℝ} (hc : 0<c) (h : Regular U) (gap : HasGap c (gluinoForm b cut U)) :
    let K := gluinoForm b cut U
    (onSpin chargeConj*K)ᵀ=-(onSpin chargeConj*K) ∧
    0 < pfaffian (pairs N) (onSpin chargeConj*K)/pfaffian (pairs N) (onSpin chargeConj) ∧
    (pfaffian (pairs N) (onSpin chargeConj*K)/pfaffian (pairs N) (onSpin chargeConj))^2=det K := by
  refine penalty cut U h (star (gluinoAverage b cut U)*gluinoAverage b cut U) ?_ ?_ ?_ ?_
  · rw [transpose,transpose_mul,transpose_transpose]
  · rw [star_mul,star_star]
  · intro S
    rw [transpose,← mul_assoc,transpose_spin,mul_assoc,spin,mul_assoc]
  · intro v hv
    refine lt_of_lt_of_le (mul_pos hc ?_) (gap v)
    rw [← sq, sq_eq]
    exact (Complex.lt_def.mp (Matrix.dotProduct_star_self_pos_iff.mpr hv)).1


/-- The target's top coefficient uses a fixed ordering, with a volume-dependent
orientation. Dividing by the value at unit mass removes precisely this factor. -/
theorem normalize (K : FieldOp N) :
    berezin (gaussian (onSpin chargeConj*K)) / massIntegral N =
    pfaffian (pairs N) (onSpin chargeConj*K)/pfaffian (pairs N) (onSpin chargeConj) := by
  obtain ⟨d,hd,f⟩ := Berezin.gaussian_pfaffian (pairs N)
  change berezinOn (gaussianOn (onSpin chargeConj*K)) /
    berezinOn (gaussianOn (onSpin (N:=N) chargeConj)) = _
  rw [f,f,mul_div_mul_left _ _ hd]

/-- The Gaussian integral divided by its reference value is an exponential
of a real local sum. The bounds are per site, without a volume factor. -/
theorem local_log {S : Set (GaugeField N)} {c C r : ℝ}
    (hc : 0<c) (reg : ∀ U ∈ S, Regular U) (a : Controlled S (gluinoForm b cut) c C r) :
    ∃ w : GaugeField N → Lattice N → ℝ,
    (∀ U ∈ S, berezin (gaussian (onSpin chargeConj*gluinoForm b cut U))/massIntegral N =
      (Real.exp (∑ x, w U x) : ℂ)) ∧
    (∀ U ∈ S, ∀ x, ‖w U x‖ ≤ C/2) ∧
    ∀ U ∈ S, ∀ V ∈ S, ∀ x R, AgreeNear x R U V → ‖w U x-w V x‖ ≤ C/2*r^R := by
  obtain ⟨z,detz,bound,locality⟩ := a.determinant
  refine ⟨fun U x => (z U x).re/2,fun U hU => ?_,fun U hU x => ?_,fun U hU V hV x R h => ?_⟩
  · obtain ⟨_,p,sq⟩ := fluctuation b cut U hc (reg U hU) (a.gap U hU)
    rw [normalize,← Finset.sum_div,← Complex.re_sum]
    exact half p (sq.trans (detz U hU))
  · rw [Real.norm_eq_abs,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact div_le_div_of_nonneg_right ((abs_re_le_norm _).trans (bound U hU x)) (by norm_num)
  · rw [← sub_div,← Complex.sub_re,Real.norm_eq_abs,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),
      div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right ((abs_re_le_norm _).trans (locality U hU V hV x R h)) (by norm_num)
end
end Paper.Majorana
