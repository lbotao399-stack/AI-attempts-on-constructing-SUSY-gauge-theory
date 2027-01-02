import ThermalSpectrum
import ThermalGaussian
import MirrorGauge
import YM.CF.Fock.Reap
import YM.CF.Fock.PfMinor
import YM.CF.Fock.Switchboard

/-! # The physical, oriented finite-time matrix element -/
namespace Paper.Occupied
open Matrix YM.CF YM.CF.Fock Paper.Reflection
open scoped Matrix.Norms.L2Operator InnerProductSpace ComplexOrder
attribute [local instance] opCStarAlgebra componentOrder
noncomputable section

private theorem thermal_norm {n : Type*} [LinearOrder n] [Fintype n]
    {J A P : Op n} (hs : Jᵀ = -J) (ho : Jᵀ * J = 1) (hu : J ∈ unitary (Op n))
    (hp : Pᵀ * J = J * P) (ha : A * J = J * Aᵀ) (h : A * A * (1-P) = P) :
    ‖inner ℂ (pairWave J) (acts (quant A) (pairWave J))‖ ^ 2 * ‖(1-P).det‖ = 1 := by
  have he := congrArg (fun z : ℂ => ‖z‖^2) (thermal_normalization hs ho hu hp ha h)
  have hk : (J*(P-1))ᵀ = -(J*(P-1)) := by
    rw [transpose_mul,hs,mul_neg,transpose_sub,transpose_one,sub_mul,one_mul,hp,mul_sub,mul_one]
  have hj : (-J)ᵀ = -(-J) := by rw [transpose_neg,hs]
  have hd : ‖(-J).det‖ ≠ 0 := by
    have t : (-J)ᵀ * (-J) = 1 := by rw [transpose_neg,neg_mul_neg,ho]
    have e := congrArg Matrix.det t
    rw [Matrix.det_mul,Matrix.det_one] at e
    exact norm_ne_zero_iff.mpr (right_ne_zero_of_mul_eq_one e)
  rw [norm_mul,mul_pow,berezin_det_norm hk,berezin_det_norm hj,
    show J*(P-1) = -J*(1-P) by rw [neg_mul,← mul_neg,neg_sub],
    det_mul,norm_mul,mul_left_comm] at he
  exact mul_left_cancel₀ hd (he.trans (mul_one _).symm)

private theorem grow_quarter {n : Type*} [Fintype n] [DecidableEq n] {H : Op n}
    (hH : H.IsHermitian) (u : ℝ) :
    star (grow H (u/4)) * grow H (u/4) = grow H (u/2) := by
  obtain ⟨V,d,rfl⟩ := spectral_exists H (Matrix.isHermitian_iff_isSelfAdjoint.mp hH)
  rw [glacial,glacial,(spectral_adjoint ..).star_eq,spectral_mul]
  apply congrArg
  funext i
  rw [Pi.mul_apply,← Real.exp_add,show u/4*d i+u/4*d i = u/2*d i by ring]

variable {N : ℕ+} (cut : Lattice N) (U : GaugeField (N*2))
variable (h : Regular (fermionLinks U)) (u : ℝ)

private theorem charge_spin : onSpin (N:=N) gammaFive * onSpin chargeConj = physicalJ N := by
  rw [physicalJ,spin_mul,five_charge]
  have h : chargeConj * gammaFive = realForm := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [chargeConj,gammaFive,realForm,Matrix.mul_apply,Fin.sum_univ_four]
  rw [h]

include h in
theorem thermal_intertwining (f : ℝ → ℝ) :
    (cfc f (hermitianWilson cut (fermionLinks U)))ᵀ * physicalJ N =
      physicalJ N * cfc f (hermitianWilson cut (fermionLinks U)) := by
  obtain ⟨p,hp⟩ := cfc_is_polynomial (hermitianWilson cut (fermionLinks U))
    (Matrix.isHermitian_iff_isSelfAdjoint.mp (step02 cut _ h).1) f
  have a : (hermitianWilson cut (fermionLinks U))ᵀ*(onSpin gammaFive*onSpin chargeConj)=
      (onSpin gammaFive*onSpin chargeConj)*hermitianWilson cut (fermionLinks U) := by
    unfold hermitianWilson
    rw [transpose_mul,spin_transpose,five_transpose,mul_assoc,← mul_assoc (onSpin gammaFive) (onSpin gammaFive),
      spin_mul,five_sq,spin_one,one_mul,wilson_transpose,spin_mul,five_charge,← mul_assoc,spin_mul,mul_assoc chargeConj,
      five_sq,mul_one]
  rw [charge_spin] at a
  rw [hp,transpose_aeval,intertwine_aeval a]

include h in
theorem thermal_fock_data :
    let H := hermitianWilson cut (fermionLinks U)
    (thermalP H u)ᵀ * physicalJ N = physicalJ N * thermalP H u ∧
    grow H (u/2) * physicalJ N = physicalJ N * (grow H (u/2))ᵀ ∧
    grow H (u/2) * grow H (u/2) * (1-thermalP H u) = thermalP H u := by
  intro H
  have hh : H.IsHermitian := (step02 cut _ h).1
  refine ⟨?_,?_,grow_thermal hh u⟩
  · unfold H
    rw [thermalP,transpose_smul,transpose_add,transpose_one,smul_mul_assoc,
      mul_smul_comm,add_mul,mul_add,one_mul,mul_one,thermal_intertwining cut U h]
  · rw [grow_cfc hh]
    exact reverse_pairing (physicalJ_skew N) (physicalJ_orthogonal N)
      (thermal_intertwining cut U h _)

include h in
theorem thermal_amplitude :
    inner ℂ (pairWave (physicalJ N))
      (acts (quant (grow (hermitianWilson cut (fermionLinks U)) (u/2))) (pairWave (physicalJ N))) =
      ((2^(6*N.val^4) * fullWeight cut u U : ℝ) : ℂ) := by
  let H := hermitianWilson cut (fermionLinks U)
  let A := grow H (u/2)
  let z := inner ℂ (pairWave (physicalJ N)) (acts (quant A) (pairWave (physicalJ N)))
  have hh : H.IsHermitian := (step02 cut _ h).1
  have hp : 0 ≤ z := by
    unfold z A
    rw [← grow_quarter hh u,thermal_scalar_square]
    exact pow_nonneg (Complex.zero_le_real.mpr (norm_nonneg _)) _
  obtain ⟨ht,ha,he⟩ := thermal_fock_data cut U h u
  have h1 : ‖z‖^2 * ‖(1-thermalP H u).det‖ = 1 :=
    thermal_norm (physicalJ_skew N) (physicalJ_orthogonal N) (physicalJ_unitary N) ht ha he
  have h2 := thermal_det hh (wilson_trace_zero cut _) u
  have hn : Fintype.card (Component N) = 6*N.val^4*2 := by
    simp only [Component,Lattice,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,ZMod.card]
    ring
  have h3 : (2^(6*N.val^4) * fullWeight cut u U)^2 = ‖z‖^2 := by
    apply mul_right_cancel₀ (right_ne_zero_of_mul_eq_one h1)
    rw [h1,mul_pow,← pow_mul,fullWeight,sq (Real.exp _),← Real.exp_add,add_halves,
      mul_comm _ ‖(1-thermalP H u).det‖,← mul_assoc,← hn]
    exact h2
  have h4 : ‖z‖ = 2^(6*N.val^4) * fullWeight cut u U := by
    have h5 : 0 ≤ 2^(6*N.val^4) * fullWeight cut u U :=
      mul_nonneg (by positivity) (Real.exp_pos _).le
    exact (sq_eq_sq₀ (norm_nonneg _) h5).mp h3.symm
  exact (Complex.eq_coe_norm_of_nonneg hp).trans (congrArg Complex.ofReal h4)

theorem thermal_kernel :
    physicalJ N * (thermalP (hermitianWilson cut (fermionLinks U)) u - (1-physicalQ N)) =
      pairForm cut U + minorHeatError cut U u := by
  rw [pairForm,minorHeatError,← mul_add,add_sub_cancel,← charge_spin,thermalP,physicalQ]
  rw [spin_mul,five_charge,← spin_mul,mul_assoc]
  apply congrArg (fun X : FieldOp N => onSpin chargeConj * X)
  simp only [mul_sub,mul_one,mul_smul_comm,mul_add,spin_mul,five_sq,spin_one]
  module

def thermalReading (x : Grassmann N) : ℂ :=
  inner ℂ (filled (physicalQ N) (physicalJ N))
    (acts (rawSource (physicalJ N) (physicalJ_skew N) x)
      (acts (quant (grow (hermitianWilson cut (fermionLinks U)) (u/2))) (pairWave (physicalJ N))))

include h in
theorem thermal_reading_eq (x : Grassmann N) :
    thermalReading cut U u x =
      ((2^(6*N.val^4) * fullWeight cut u U : ℝ) : ℂ) *
        perturbed cut U (minorHeatError cut U u) x := by
  obtain ⟨ht,ha,he⟩ := thermal_fock_data cut U h u
  have a := thermal_gaussian (physicalJ_skew N) (physicalJ_orthogonal N)
    (physicalJ_unitary N) ht ha he (physicalQ_projection N) (physicalQ_intertwines N) x
  rw [physical_reference,thermal_amplitude cut U h u,thermal_kernel] at a
  rw [perturbed,← mul_div_assoc,eq_div_iff mass_ne]
  exact a

end
end Paper.Occupied

/-! # Compression of the propagated pair wave to the occupied reference

The line sees the two-particle form compressed to the range of Q.
Taking its positive one-particle square root gives a norm square in
the original Fock orientation. No regularity of the Wilson spectrum
or choice of its eigenvectors is needed.
-/
namespace Paper.Occupied
open YM.CF YM.CF.Fock Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator InnerProductSpace ComplexOrder
noncomputable section
attribute [local instance] opCStarAlgebra
set_option synthInstance.maxSize 8000
variable {n : Type*} [LinearOrder n] [Fintype n] {J Q A B : Op n}

theorem thermal_plane_restrict (hQ : IsStarProjection Q) (A J : Op n) :
    inner ℂ (filled Q J) (acts (quant A) (pairWave J)) =
      inner ℂ (filled Q J) (pairWave (Q * (A * J * Aᵀ) * Qᵀ)) := by
  rw [pair_cov,← pair_cov Q,← act_inner (quant Q),← quant_star,hQ.isSelfAdjoint,
    filled,← act_mul,line_quant hQ]

theorem thermal_plane_compression (hQ : IsStarProjection Q)
    (hq : Q * J = J * Qᵀ) (ha : A * J = J * Aᵀ) (hb : B * J = J * Bᵀ)
    (h : B * B = Q * (A * A) * Q) :
    inner ℂ (filled Q J) (acts (quant A) (pairWave J)) =
      inner ℂ (filled Q J) (acts (quant B) (pairWave J)) := by
  rw [thermal_plane_restrict hQ A,pair_cov B,mul_assoc A J,← ha,
    ← mul_assoc A A J,mul_assoc B J,← hb,← mul_assoc B B J,h,
    ← mul_assoc Q (A * A) J,mul_assoc _ J Qᵀ,← hq,← mul_assoc _ Q J]

/-- Commutation with the reference suffices here, even for a noninvertible B. -/
theorem thermal_plane_line (hQ : IsStarProjection Q) (hc : B * Q = Q * B) (J : Op n) :
    inner ℂ (filled Q J) (acts (quant B) (pairWave J)) =
      inner ℂ (filled Q J) (acts (quant B) (filled Q J)) := by
  have hf : acts (lineOp Q) (filled Q J) = filled Q J := by
    rw [filled,← act_mul,(line_proj hQ).isIdempotentElem.eq]
  have e : acts (quant B) (filled Q J) = acts (lineOp Q) (acts (quant B) (pairWave J)) := by
    rw [filled,← act_mul,line_quant_comm hc,act_mul]
  rw [e,← act_inner (lineOp Q),(line_proj hQ).isSelfAdjoint,hf]

theorem thermal_plane_supported (hQ : IsStarProjection Q)
    (hb : B = Q * B * Q) (J : Op n) :
    inner ℂ (filled Q J) (acts (quant B) (pairWave J)) =
      inner ℂ (filled Q J) (acts (quant B) (filled Q J)) := by
  apply thermal_plane_line hQ
  calc
    B * Q = Q * B * Q * Q := congrArg (fun X => X * Q) hb
    _ = Q * B * Q := by rw [mul_assoc _ Q Q,hQ.isIdempotentElem.eq]
    _ = Q * (Q * B * Q) := by rw [← mul_assoc Q (Q * B),← mul_assoc Q Q,hQ.isIdempotentElem.eq]
    _ = Q * B := congrArg (fun X => Q * X) hb.symm

theorem thermal_plane_square (hQ : IsStarProjection Q) (hc : B * Q = Q * B)
    (hp : 0 ≤ B) (J : Op n) :
    inner ℂ (filled Q J) (acts (quant B) (pairWave J)) =
      (‖acts (quant (CFC.sqrt B)) (filled Q J)‖ : ℂ)^2 := by
  have e : B = star (CFC.sqrt B) * CFC.sqrt B := by
    rw [(CFC.sqrt_nonneg B).star_eq,CFC.sqrt_mul_sqrt_self B hp]
  rw [thermal_plane_line hQ hc]
  conv_lhs => rw [e]
  rw [quant_mul,quant_star,act_mul,← act_inner,star_star]
  exact inner_self_eq_norm_sq_to_K (𝕜:=ℂ) (acts (quant (CFC.sqrt B)) (filled Q J))

omit [LinearOrder n] in
private theorem plane_gram (hQ : IsStarProjection Q) (hA : IsSelfAdjoint A) :
    Q * (A * A) * Q = star (A * Q) * (A * Q) := by
  rw [star_mul,hQ.isSelfAdjoint,hA.star_eq]
  simp only [mul_assoc]

/-- The positive square root preserves both intertwinings by real
polynomial interpolation on the finite spectrum. -/
theorem thermal_plane_root (hQ : IsStarProjection Q) (hA : IsSelfAdjoint A)
    (hq : Q * J = J * Qᵀ) (ha : A * J = J * Aᵀ) :
    let B := CFC.sqrt (Q * (A * A) * Q)
    B * B = Q * (A * A) * Q ∧ B * J = J * Bᵀ ∧ B * Q = Q * B ∧ 0 ≤ B := by
  let X := Q * (A * A) * Q
  have hp : 0 ≤ X := by
    unfold X
    rw [plane_gram hQ hA]
    exact star_mul_self_nonneg _
  have hs : A * A * J = J * (A * A)ᵀ := by
    rw [transpose_mul,mul_assoc A A J,ha,← mul_assoc A J,ha,mul_assoc]
  have hj : X * J = J * Xᵀ := by
    unfold X
    rw [transpose_mul,transpose_mul,mul_assoc _ Q J,hq,← mul_assoc _ J Qᵀ,
      mul_assoc Q (A * A) J,hs,← mul_assoc Q J,hq]
    simp only [mul_assoc]
  have hc : X * Q = Q * X := by
    unfold X
    rw [mul_assoc _ Q Q,hQ.isIdempotentElem.eq,← mul_assoc Q (Q * (A * A)),
      ← mul_assoc Q Q,hQ.isIdempotentElem.eq]
  obtain ⟨p,hp'⟩ := Paper.cfc_is_polynomial X (IsSelfAdjoint.of_nonneg hp) Real.sqrt
  have e : CFC.sqrt X = Polynomial.aeval X p := by
    rw [CFC.sqrt_eq_real_sqrt X hp,cfcₙ_eq_cfc (f := Real.sqrt)
      Real.continuous_sqrt.continuousOn Real.sqrt_zero,hp']
  refine ⟨CFC.sqrt_mul_sqrt_self X hp,?_,?_,CFC.sqrt_nonneg X⟩
  · change CFC.sqrt X * J = J * (CFC.sqrt X)ᵀ
    rw [e,Paper.transpose_aeval]
    exact Paper.intertwine_aeval hj p
  · change CFC.sqrt X * Q = Q * CFC.sqrt X
    rw [e]
    exact Paper.intertwine_aeval hc p

theorem thermal_plane_norm (hQ : IsStarProjection Q) (hA : IsSelfAdjoint A)
    (hq : Q * J = J * Qᵀ) (ha : A * J = J * Aᵀ) :
    inner ℂ (filled Q J) (acts (quant A) (pairWave J)) =
      (‖acts (quant (CFC.sqrt (CFC.sqrt (Q * (A * A) * Q)))) (filled Q J)‖ : ℂ)^2 := by
  obtain ⟨h,hb,hc,hp⟩ := thermal_plane_root hQ hA hq ha
  exact (thermal_plane_compression hQ hq ha hb h).trans (thermal_plane_square hQ hc hp J)

theorem thermal_plane_nonneg (hQ : IsStarProjection Q) (hA : IsSelfAdjoint A)
    (hq : Q * J = J * Qᵀ) (ha : A * J = J * Aᵀ) :
    0 ≤ inner ℂ (filled Q J) (acts (quant A) (pairWave J)) := by
  rw [thermal_plane_norm hQ hA hq ha,← Complex.ofReal_pow]
  exact Complex.zero_le_real.mpr (sq_nonneg _)

/-- Invertibility of A gives strict positivity on every nonzero reference. -/
theorem thermal_plane_pos (hQ : IsStarProjection Q) (hA : IsSelfAdjoint A)
    (hq : Q * J = J * Qᵀ) (ha : A * J = J * Aᵀ)
    (hu : IsUnit A) (hf : filled Q J ≠ 0) :
    0 < inner ℂ (filled Q J) (acts (quant A) (pairWave J)) := by
  let B := CFC.sqrt (Q * (A * A) * Q)
  obtain ⟨h,_,_,hp⟩ := thermal_plane_root hQ hA hq ha
  have hn : acts (quant (CFC.sqrt B)) (filled Q J) ≠ 0 := by
    intro hz
    have hb : acts (quant B) (filled Q J) = 0 := by
      rw [← CFC.sqrt_mul_sqrt_self B hp,quant_mul,act_mul,hz,map_zero]
    have hx : acts (quant (Q * (A * A) * Q)) (filled Q J) = 0 := by
      rw [← h,quant_mul,act_mul,hb,map_zero]
    have hs : acts (quant Q) (filled Q J) = filled Q J := by
      rw [filled,← act_mul,line_quant hQ]
    have he : inner ℂ (filled Q J) (acts (quant (Q * (A * A) * Q)) (filled Q J)) = 0 := by
      rw [hx,inner_zero_right]
    rw [plane_gram hQ hA,quant_mul,quant_star,act_mul,← act_inner,star_star,
      quant_mul,act_mul,hs] at he
    have hz' := inner_self_eq_zero.mp he
    have hz'' := congrArg (acts (quant (A⁻¹))) hz'
    rw [← act_mul,← quant_mul,(Fock.live hu).2,quant_one,act_one,map_zero] at hz''
    exact hf hz''
  rw [thermal_plane_norm hQ hA hq ha,← Complex.ofReal_pow]
  exact Complex.zero_lt_real.mpr (pow_pos (norm_pos_iff.mpr hn) _)

end
end Paper.Occupied

/-! # Exact diagonal entry seen by the reflection functional

The Pfaffian phases of the bra and ket cancel before integration.
The insertion is kept as a single operator in its original order.
-/
namespace Paper.Occupied
open YM.CF YM.CF.Fock Matrix NormedSpace
open scoped Matrix.Norms.L2Operator InnerProductSpace
attribute [local instance] opCStarAlgebra componentOrder
noncomputable section

private theorem seat_entry {n : Type*} [LinearOrder n] [Fintype n]
    (s : Finset n) (V : UNI n) (hs : V.valᵀ = -V.val)
    (hc : Commute (cutM s) V.val) (A : FC n) :
    inner ℂ (filled (cutM s) V.val) (acts A (pairWave V.val)) =
      (A * exp (seedR s V.val)) s s := by
  have hu : ‖pf V.val s‖ = 1 := pf_unit s V hs hc
  have hw : filled (cutM s) V.val = pf V.val s • basisKet s := by
    rw [filled,cutLine,cut_oneAct]
    rfl
  rw [hw,ripe s V hs hc,← act_mul,map_smul,inner_smul_left,inner_smul_right,
    basis_inner,basis_act,← mul_assoc,mul_comm _ (pf V.val s)]
  have hh : pf V.val s * (starRingEnd ℂ) (pf V.val s) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hu]
    norm_num
  rw [hh,one_mul]

def referenceSet (N : ℕ+) : Finset (Component N) :=
  Finset.univ.filter fun p => p.2.1 < 2

theorem physicalQ_diagonal (N : ℕ+) : physicalQ N = cutM (referenceSet N) := by
  ext ⟨x,s,a⟩ ⟨y,t,b⟩
  by_cases h : x=y
  · subst y
    by_cases hab : a=b
    · subst b
      fin_cases s <;> fin_cases t <;>
        norm_num [physicalQ,cutM,referenceSet,Matrix.diagonal_apply,Matrix.one_apply,
          onSpin,gammaFive,Complex.real_smul] <;> decide
    · simp [physicalQ,cutM,Matrix.one_apply,onSpin,hab]
  · simp [physicalQ,cutM,Matrix.one_apply,onSpin,h]

theorem physicalJ_commutes (N : ℕ+) : Commute (cutM (referenceSet N)) (physicalJ N) := by
  rw [← physicalQ_diagonal]
  have ht : (physicalQ N)ᵀ = physicalQ N := by
    rw [physicalQ,transpose_smul,transpose_add,transpose_one,spin_transpose,five_transpose]
  have hp := physicalQ_intertwines N
  rw [ht] at hp
  exact hp

variable {N : ℕ+}
theorem thermal_seat (cut : Lattice N) (U : GaugeField (N*2))
    (u : ℝ) (x : Grassmann N) :
    thermalReading cut U u x =
      (rawSource (physicalJ N) (physicalJ_skew N) x *
        exp ((u/2) • dg (hermitianWilson cut (fermionLinks U))) *
        exp (seedR (referenceSet N) (physicalJ N))) (referenceSet N) (referenceSet N) := by
  have h : IsSelfAdjoint (hermitianWilson cut (fermionLinks U)) := by
    rw [← hermitian_is]
    exact WilsonFrame.selfadjoint _
  rw [thermalReading,← act_mul,physicalQ_diagonal,ferment h]
  exact seat_entry _ ⟨physicalJ N,physicalJ_unitary N⟩ (physicalJ_skew N) (physicalJ_commutes N) _

end
end Paper.Occupied

/-! # Target law and the unnormalized transfer integral

The same Haar law and Wilson cutoff enter the physical reading,
its positive finite-volume denominator and the tilted heat comparison.
-/
namespace Paper.Reflection
open Occupied MeasureTheory
open scoped ComplexOrder
noncomputable section
variable {N : ℕ+} (w : Weight N) (cut : Lattice N)

def weightLaw := (gaugeMeasure (N*2)).withDensity (fun U => ENNReal.ofReal (w.density U))

instance weightLaw_finite : IsFiniteMeasure (weightLaw w) :=
  isFiniteMeasure_withDensity_ofReal
    (w.continuous.integrable_of_hasCompactSupport (μ:=gaugeMeasure (N*2))
      (HasCompactSupport.of_compactSpace _)).hasFiniteIntegral

theorem weightLaw_regular : ∀ᵐ U ∂weightLaw w, Regular (fermionLinks U) := by
  rw [weightLaw,ae_withDensity_iff w.continuous.measurable.ennreal_ofReal]
  exact ae_of_all _ fun U hu => w.regular U (fun h => hu (by simp [h]))

theorem weightLaw_integral (f : GaugeField (N*2) → ℂ) :
    (∫ U, f U ∂weightLaw w) =
      ∫ U, (w.density U : ℂ) * f U ∂gaugeMeasure (N*2) := by
  rw [weightLaw,integral_withDensity_eq_integral_toReal_smul
    w.continuous.measurable.ennreal_ofReal (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)) f]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (w.nonneg U),Complex.real_smul]

theorem weightLaw_vacuum : 0 < massPartition cut (weightLaw w) 0 := by
  have hp := (finite_functional cut w).2.2.2.1
  rw [← Complex.zero_lt_real,mass_partition_value cut (weightLaw_regular w) le_rfl zero_le_one,
    weightLaw_integral]
  simpa only [functional,mul_one] using hp

theorem strip_weightLaw_vacuum (u : ℝ) (k : ℕ) :
    0 < massPartition cut (stripLaw cut u k (weightLaw w)) 0 :=
  stripLaw_vacuum_pos cut u k _ (weightLaw_regular w) (weightLaw_vacuum w cut)

variable (β : ℝ) {c : SU2 → ℝ} (hc : IsCutoff c)
variable (O : GaugeField (N*2) → Grassmann N)
include hc

theorem weightLaw_lattice :
    baseMoment (opposite N) (weightLaw (wilsonFamily N β hc)) O * massIntegral N =
      latticeIntegral β c O := by
  rw [baseMoment,weightLaw_integral,← integral_mul_const,latticeIntegral]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  dsimp only
  rw [mul_assoc]
  let z := wilsonFamily N β hc
  by_cases h : z.density U = 0
  · change wilsonWeight β c U = 0 at h
    change (wilsonWeight β c U : ℂ) * _ = _
    rw [h,Complex.ofReal_zero,zero_mul,zero_mul]
  rw [physical_reading _ _ (z.regular U h)]
  rfl

theorem weightLaw_expectation :
    let μ := weightLaw (wilsonFamily N β hc)
    expectation β c O =
      baseMoment (opposite N) μ O / (massPartition (opposite N) μ 0 : ℂ) := by
  intro μ
  rw [expectation,← weightLaw_lattice β hc O,← weightLaw_lattice β hc (fun _ => 1),
    base_vacuum _ (weightLaw_regular _),mul_div_mul_right _ _ mass_ne]

theorem thermal_integral (hN : Even N.val) :
    let t := 8 * Real.log (N.val:ℝ)^2
    let j := ⌈3072 * Real.log (N.val:ℝ)^2⌉₊
    ((2:ℂ)^(6*N.val^4)) *
      heatMoment cut (stripLaw cut t j (weightLaw (wilsonFamily N β hc))) O =
      ∫ U, (reflectedWeight β c cut t j U : ℂ) * thermalReading cut U t (O U)
        ∂gaugeMeasure (N*2) := by
  intro t j
  rw [heat_strip_formula cut _ hN,weightLaw_integral,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  dsimp only
  rw [reflectedWeight]
  have he : (wilsonFamily N β hc).density U = wilsonWeight β c U := rfl
  rw [he]
  by_cases h : wilsonWeight β c U = 0
  · simp only [h,Complex.ofReal_zero,zero_mul,mul_zero]
  rw [thermal_reading_eq cut U ((wilsonFamily N β hc).regular U h)]
  push_cast
  ring

end
end Paper.Reflection

namespace Paper.Occupied
open YM.CF YM.CF.Fock Matrix NormedSpace
open scoped Matrix.Norms.L2Operator InnerProductSpace ComplexOrder
attribute [local instance] opCStarAlgebra componentOrder
noncomputable section
variable {N : ℕ+}

theorem thermal_vacuum_pos (cut : Lattice N) (U : GaugeField (N*2))
    (h : Regular (fermionLinks U)) (u : ℝ) : 0 < thermalReading cut U u 1 := by
  have hh := (step02 cut _ h).1
  have ha : IsSelfAdjoint (grow (hermitianWilson cut (fermionLinks U)) (u/2)) := by
    rw [← grow_quarter hh u]
    exact IsSelfAdjoint.star_mul_self _
  have hq := reverse_pairing (physicalJ_skew N) (physicalJ_orthogonal N)
    (physicalQ_intertwines N)
  rw [thermalReading,map_one,act_one]
  refine thermal_plane_pos (physicalQ_projection N) ha hq
    (thermal_fock_data cut U h u).2.1 ?_ ?_
  · letI : NormedAlgebra ℚ (FieldOp N) := NormedAlgebra.restrictScalars ℚ ℂ _
    exact NormedSpace.isUnit_exp _
  · exact norm_pos_iff.mp (by
      rw [filled_norm (physicalQ_projection N) hq (physicalJ_unitary N) (physicalJ_skew N)]
      exact zero_lt_one)

end
end Paper.Occupied

namespace Paper.Occupied
open Reflection MeasureTheory
open scoped ComplexOrder
noncomputable section
variable {N : ℕ+} (cut : Lattice N)

theorem heatReading_vacuum_pos (U : GaugeField (N*2))
    (h : Regular (fermionLinks U)) : 0 < heatReading cut U 1 := by
  let u := 8 * Real.log (N.val:ℝ)^2
  let a := 2^(6*N.val^4) * fullWeight cut u U
  have ha : 0 < a := mul_pos (by positivity) (Real.exp_pos _)
  have hr : 0 < allOrdersRatio cut U := Real.exp_pos _
  have hp := thermal_vacuum_pos cut U h u
  have he : (a:ℂ) * perturbed cut U (minorHeatError cut U u) 1 = thermalReading cut U u 1 :=
    (thermal_reading_eq cut U h u 1).symm
  have hx : perturbed cut U (minorHeatError cut U u) 1 = thermalReading cut U u 1 / a :=
    (eq_div_iff (Complex.zero_lt_real.mpr ha).ne').mpr ((mul_comm _ _).trans he)
  change 0 < (allOrdersRatio cut U:ℂ) * perturbed cut U (minorHeatError cut U u) 1
  rw [hx,Complex.eq_coe_norm_of_nonneg hp.le,← Complex.ofReal_div,← Complex.ofReal_mul]
  exact Complex.zero_lt_real.mpr (mul_pos hr (div_pos (norm_pos_iff.mpr hp.ne') ha))

theorem heatMoment_vacuum_pos {μ : Measure (GaugeField (N*2))} [IsFiniteMeasure μ]
    (h : ∀ᵐ U ∂μ, Regular (fermionLinks U)) (hp : 0 < massPartition cut μ 0) :
    0 < heatMoment cut μ (fun _ => 1) := by
  have hi : Integrable (fun U => heatReading cut U 1) μ :=
    heat_integrable cut h (tame_const 1)
  have he : heatMoment cut μ (fun _ => 1) = ((∫ U, ‖heatReading cut U 1‖ ∂μ : ℝ) : ℂ) := by
    rw [heatMoment,← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [h] with U hu
    exact Complex.eq_coe_norm_of_nonneg (heatReading_vacuum_pos cut U hu).le
  rw [he,Complex.zero_lt_real]
  refine lt_of_le_of_ne (integral_nonneg fun _ => norm_nonneg _) (Ne.symm ?_)
  intro hz
  have ht := (integral_eq_zero_iff_of_nonneg (fun _ => norm_nonneg _) hi.norm).mp hz
  apply hp.ne'
  unfold massPartition
  refine (integral_eq_zero_iff_of_nonneg (fun _ => norm_nonneg _)
    (gluino_mass_integrable cut h 0).norm).mpr ?_
  filter_upwards [h,ht] with U hu he'
  exact ((heatReading_vacuum_pos cut U hu).ne' (norm_eq_zero.mp he')).elim

end
end Paper.Occupied

namespace Paper.Reflection
open Occupied MeasureTheory
open scoped ComplexOrder
noncomputable section
variable {N : ℕ+} (cut : Lattice N) (β : ℝ) {c : SU2 → ℝ} (hc : IsCutoff c)
variable (hN : Even N.val)

def transferMoment (c : SU2 → ℝ) (O : GaugeField (N*2) → Grassmann N) : ℂ :=
  let t := 8 * Real.log (N.val:ℝ)^2
  let j := ⌈3072 * Real.log (N.val:ℝ)^2⌉₊
  ∫ U, (reflectedWeight β c cut t j U : ℂ) * thermalReading cut U t (O U)
    ∂gaugeMeasure (N*2)

include hc hN in
theorem transferMoment_vacuum : 0 < transferMoment cut β c (fun _ => 1) := by
  let t := 8 * Real.log (N.val:ℝ)^2
  let j := ⌈3072 * Real.log (N.val:ℝ)^2⌉₊
  let w := wilsonFamily N β hc
  have hp := heatMoment_vacuum_pos cut
    (stripLaw_regular cut t j (weightLaw w) (weightLaw_regular w))
    (strip_weightLaw_vacuum w cut t j)
  have ha : 0 < (2:ℂ)^(6*N.val^4) := by
    exact pow_pos (by norm_num) _
  exact lt_of_lt_of_eq (mul_pos ha hp) (thermal_integral cut β hc (fun _ => 1) hN)

include hc hN in
theorem transferMoment_quotient (O : GaugeField (N*2) → Grassmann N) :
    let t := 8 * Real.log (N.val:ℝ)^2
    let j := ⌈3072 * Real.log (N.val:ℝ)^2⌉₊
    let μ := stripLaw cut t j (weightLaw (wilsonFamily N β hc))
    transferMoment cut β c O / transferMoment cut β c (fun _ => 1) =
      heatMoment cut μ O / heatMoment cut μ (fun _ => 1) := by
  intro t j μ
  have e (x : GaugeField (N*2) → Grassmann N) :
      (2:ℂ)^(6*N.val^4) * heatMoment cut μ x = transferMoment cut β c x :=
    thermal_integral cut β hc x hN
  rw [← e,← e,mul_div_mul_left _ _ (pow_ne_zero _ (by norm_num : (2:ℂ) ≠ 0))]

end
end Paper.Reflection
