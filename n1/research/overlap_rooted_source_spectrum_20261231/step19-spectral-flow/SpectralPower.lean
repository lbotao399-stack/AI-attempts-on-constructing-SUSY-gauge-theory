import GeneratorDomain
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric

/-! Fractional powers of the actual OS Euclidean semigroup. No bounded inverse
of E(1) and no spectral gap are assumed. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open scoped Topology NNReal InnerProductSpace CStarAlgebra ComplexOrder
open Filter Set Paper.CanonicalOS
namespace Step19Prep.Spectral
variable {W V : Type} [AddCommGroup V] [TopologicalSpace V]
variable {K : W→W→ℂ} {S : YM.Kernel.Gram K} {P : TranslationInput W V K}
variable (F : TranslationFlow S P)

theorem time_mul (s t : ℝ≥0) : F.E s * F.E t=F.E (s+t) := by
  exact (F.time_add s t).symm

theorem time_nonneg (t : ℝ≥0) : 0≤F.E t := by
  have ht : t/2+t/2=t := by ring
  rw [←ht,←time_mul]
  have hstar : star (F.E (t/2))=F.E (t/2) := F.time_adjoint _
  simpa only [hstar] using star_mul_self_nonneg (F.E (t/2))

theorem time_nat_mul (t : ℝ≥0) (n : ℕ) : F.E (n • t)=F.E t ^ n := by
  induction n with
  | zero => rw [zero_nsmul,pow_zero]; exact F.time_zero
  | succ n ih => rw [succ_nsmul,←time_mul,ih,pow_succ]

theorem time_fraction (m n : ℕ) (hn : n≠0) :
    F.E ((m:ℝ≥0)/(n:ℝ≥0))=(F.E 1)^((m:ℝ)/(n:ℝ)) := by
  let A := F.E ((m:ℝ≥0)/(n:ℝ≥0))
  have hn' : (n:ℝ≥0)≠0 := by exact_mod_cast hn
  have hnr : (n:ℝ)>0 := by exact_mod_cast Nat.pos_of_ne_zero hn
  have he : n • ((m:ℝ≥0)/(n:ℝ≥0))=m • (1:ℝ≥0) := by
    rw [nsmul_eq_mul,nsmul_eq_mul,mul_one]
    field_simp
  have hp : A^n=(F.E 1)^m := by
    rw [←time_nat_mul F,he,time_nat_mul]
  have h := congrArg (fun B : S.H→L[ℂ] S.H=>B^((n:ℝ)⁻¹)) hp
  rw [←CFC.rpow_natCast A n (time_nonneg F _),
    ←CFC.rpow_natCast (F.E 1) m (time_nonneg F 1)] at h
  rw [CFC.rpow_rpow_of_exponent_nonneg A _ _ hnr.le (inv_nonneg.mpr hnr.le)
    (time_nonneg F _),
    CFC.rpow_rpow_of_exponent_nonneg (F.E 1) _ _ (Nat.cast_nonneg _)
      (inv_nonneg.mpr hnr.le) (time_nonneg F 1),
    mul_inv_cancel₀ hnr.ne',CFC.rpow_one A (time_nonneg F _),←div_eq_mul_inv] at h
  exact h

theorem time_spectrum (t : ℝ≥0) : spectrum ℝ (F.E t) ⊆ Icc 0 1 := by
  intro r hr
  have hn := spectrum_nonneg_of_nonneg (time_nonneg F t) hr
  exact ⟨hn,by simpa [Real.norm_of_nonneg hn] using
    (IsometricContinuousFunctionalCalculus.norm_spectrum_le (F.E t) hr (time_nonneg F t).isSelfAdjoint).trans (F.time_norm t)⟩

/-- Positive powers as continuous functions on the compact *real* spectrum. -/
def powProfile (t : Ioi (0:ℝ)) : C(spectrum ℝ (F.E 1),ℝ) :=
  ⟨fun r=> (r:ℝ)^(t:ℝ), (Real.continuous_rpow_const t.property.le).comp continuous_subtype_val⟩

theorem powProfile_continuous : Continuous (powProfile F) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  apply continuous_iff_continuousAt.mpr
  intro p
  change ContinuousAt (fun z : Ioi (0:ℝ) × spectrum ℝ (F.E 1) =>
    (z.2:ℝ)^(z.1:ℝ)) p
  have hc : Continuous (fun z : Ioi (0:ℝ) × spectrum ℝ (F.E 1) =>
    ((z.2:ℝ),(z.1:ℝ))) :=
    (continuous_subtype_val.comp continuous_snd).prodMk
      (continuous_subtype_val.comp continuous_fst)
  simpa only [Function.comp_def] using
    (Real.continuousAt_rpow_of_pos ((p.2:ℝ),(p.1:ℝ)) p.1.property).comp_of_eq (hc.continuousAt (x:=p)) rfl

theorem power_continuous_pos (x : S.H) :
    Continuous (fun t : Ioi (0:ℝ)=> ((F.E 1)^((t:ℝ))) x) := by
  have h : Continuous (fun t : Ioi (0:ℝ)=> cfcL (R:=ℝ) (time_nonneg F 1).isSelfAdjoint
      (powProfile F t)) := (cfcL _).continuous.comp (powProfile_continuous F)
  have he : (fun t : Ioi (0:ℝ)=> (F.E 1)^((t:ℝ))) =
      (fun t : Ioi (0:ℝ)=> cfcL (R:=ℝ) (time_nonneg F 1).isSelfAdjoint (powProfile F t)) := by
    funext t
    rw [CFC.rpow_eq_cfc_real (time_nonneg F 1)]
    exact cfc_apply _ _ (time_nonneg F 1).isSelfAdjoint
      (Real.continuous_rpow_const t.property.le).continuousOn
  rw [←he] at h
  exact (ContinuousLinearMap.apply ℂ S.H x).continuous.comp h


theorem time_rat (q : ℚ) (hq : 0≤q) :
    F.E ((q:ℝ).toNNReal)=(F.E 1)^((q:ℝ)) := by
  have hn : (0:ℤ)≤q.num := Rat.num_nonneg.mpr hq
  have hqg : (q:ℝ)=((q.num.natAbs:ℕ):ℝ)/(q.den:ℝ) := by
    have hncast : (q.num:ℝ)=(q.num.natAbs:ℝ) := by
      calc
        _ = ((q.num.natAbs:ℤ):ℝ) := congrArg (fun n:ℤ=> (n:ℝ)) (Int.natAbs_of_nonneg hn).symm
        _ = _ := Int.cast_natCast _
    rw [Rat.cast_def,hncast]
  have hqnn : (q:ℝ).toNNReal=(q.num.natAbs:ℝ≥0)/(q.den:ℝ≥0) := by
    apply NNReal.eq
    rw [Real.coe_toNNReal _ (by exact_mod_cast hq),hqg]
    rfl
  rw [hqnn,hqg]
  exact time_fraction F _ _ (Nat.ne_of_gt q.pos)

/-- The actual Euclidean flow is the genuine CFC power of its own E(1).
Positive time is proved by rational density and ordinary CFC norm continuity
on compact spectrum; zero uses the semigroup identity, not uniform convergence
of scalar powers at the possibly spectral endpoint zero. -/
theorem time_power (t : ℝ≥0) : F.E t=(F.E 1)^((t:ℝ)) := by
  by_cases ht : t=0
  · subst t
    rw [NNReal.coe_zero,CFC.rpow_zero _ (time_nonneg F 1)]
    exact F.time_zero
  have ht' : (0:ℝ)<(t:ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr ht)
  obtain ⟨q,_,hqt,hq⟩ := Real.exists_seq_rat_strictAnti_tendsto (t:ℝ)
  let p : ℕ→Ioi (0:ℝ) := fun n=>⟨(q n:ℝ), ht'.trans (hqt n)⟩
  let pt : Ioi (0:ℝ) := ⟨(t:ℝ),ht'⟩
  have hp : Tendsto p atTop (𝓝 pt) := tendsto_subtype_rng.mpr hq
  ext x
  have h1 : Tendsto (fun n=>F.E ((q n:ℝ).toNNReal) x) atTop (𝓝 (F.E t x)) := by
    have h := ((F.time_strong x).comp continuous_real_toNNReal).continuousAt.tendsto.comp hq
    simpa [Function.comp_def] using h
  have h2 := (power_continuous_pos F x).continuousAt.tendsto.comp hp
  have he : (fun n=>F.E ((q n:ℝ).toNNReal) x) =
      (fun n=> ((F.E 1)^((p n:ℝ))) x) := by
    funext n
    rw [time_rat F (q n) (by exact_mod_cast (ht'.trans (hqt n)).le)]
  rw [he] at h1
  exact tendsto_nhds_unique h1 h2

theorem time_cfc (t : ℝ≥0) :
    F.E t = cfc (fun r : ℝ => r^(t:ℝ)) (F.E 1) := by
  rw [time_power F t,CFC.rpow_eq_cfc_real (time_nonneg F 1)]

end Step19Prep.Spectral
