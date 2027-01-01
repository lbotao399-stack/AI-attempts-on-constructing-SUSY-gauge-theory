import TargetFreeFlux.ActualFreeTRegistration432
import TargetFreeFlux.ActualFreeCliffordRows432

/-! Actual S divergence on the same minimal separated Gaussian
pair. It is coefficientwise Maxwell+Bianchi plus Dirac, not
a numerical cancellation over the two smear shapes. -/
namespace ChargeCalibration
open LatticeGap LinearJets.RadialGaussian
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1WilsonFrameU01
open scoped BigOperators Matrix
noncomputable section

theorem spinor_Dirac_row (x : R4) (hx : x≠0) :
    (∑ μ, gammaSpin μ * Matrix.of (fun a b=>spinorFirst x μ a b))=0 := by
  have hp : (∑ μ, gammaSpin μ * gradient (oldNormal x) μ)=0 := by
    unfold gradient
    simp only [Matrix.mul_sub,Matrix.mul_smul,Finset.sum_sub_distrib]
    have h1 : (∑ μ:Fin 4, gammaSpin μ*gammaSpin μ)=(4:ℕ) • (1:Dirac) := by
      simp [gamma_sq,Finset.sum_const]
    rw [h1]
    have h2 : (∑ μ:Fin 4, (4*oldNormal x μ) •
      (gammaSpin μ*slash (oldNormal x))) =
      (4:ℂ) • (slash (oldNormal x)*slash (oldNormal x)) := by
      simp [slash,Finset.sum_mul,Finset.smul_sum,smul_smul]
    rw [h2,slash_sq (oldNormal_unit x hx)]
    rw [show (4:ℕ) • (1:Dirac) = (4:ℂ) • (1:Dirac) from by
      simpa using (Nat.cast_smul_eq_nsmul ℂ 4 (1:Dirac)).symm, sub_self]
  have hμ (μ : Fin 4) :
      Matrix.of (fun a b=>spinorFirst x μ a b)=
        (κ/(oldRadius x:ℂ)^4) • (gradient (oldNormal x) μ*chargeSpin) := by
    ext a b
    exact spinor_gradient x hx μ a b
  simp_rw [hμ,Matrix.mul_smul,←mul_assoc,←Finset.smul_sum,←Finset.sum_mul,hp,zero_mul,smul_zero]

def lowPlaneAt (p : Fin 6) : LowPlane :=
  ⟨(planeFirst p,planeSecond p),by fin_cases p <;> decide⟩

theorem lowPlaneAt_injective : Function.Injective lowPlaneAt := by
  intro i j e
  fin_cases i <;> fin_cases j <;> simp [lowPlaneAt,planeFirst,planeSecond] at e ⊢

theorem lowPlaneAt_surjective : Function.Surjective lowPlaneAt := by
  intro p
  obtain ⟨⟨i,j⟩,h⟩ := p
  fin_cases i <;> fin_cases j <;> simp at h <;>
    first | omega | exact ⟨0,rfl⟩ | exact ⟨1,rfl⟩ | exact ⟨2,rfl⟩ |
      exact ⟨3,rfl⟩ | exact ⟨4,rfl⟩ | exact ⟨5,rfl⟩

def lowPlaneEquiv : Fin 6 ≃ LowPlane :=
  Equiv.ofBijective lowPlaneAt ⟨lowPlaneAt_injective,lowPlaneAt_surjective⟩

def curvColumn (x : R4) (q : LowPlane) : Fin 6→ℂ :=
  fun p=>curvatureKernel (planeFirst p) (planeSecond p) q.1.1 q.1.2 x

def curvDerivativeColumn (x : R4) (q : LowPlane) : CurvDerivative :=
  fun μ p=>curvatureFirst x μ (planeFirst p) (planeSecond p) q.1.1 q.1.2

theorem curvDerivative_maxwell (x : R4) (hx : x≠0) (q : LowPlane) :
    ∀ ν,maxwellRows (curvDerivativeColumn x q) ν=0 := by
  intro ν
  have hm := curvature_maxwell_row x (normSq_pos x hx).ne' ν q.1.1 q.1.2
  fin_cases ν <;>
    simp [maxwellRows,curvDerivativeColumn,planeFirst,planeSecond,Fin.sum_univ_four,
      curvatureFirst,greenThird,δ] at hm ⊢ <;> linear_combination hm

theorem curvDerivative_bianchi (x : R4) (hx : x≠0) (q : LowPlane) :
    ∀ t,bianchiRows (curvDerivativeColumn x q) t=0 := by
  intro t
  have hb := curvature_bianchi_row x (normSq_pos x hx).ne'
    (tripleFirst t) (tripleSecond t) (tripleThird t) q.1.1 q.1.2
  fin_cases t <;>
    simp [bianchiRows,curvDerivativeColumn,tripleFirst,tripleSecond,tripleThird,
      planeFirst,planeSecond,curvatureFirst,greenThird,δ] at hb ⊢ <;>
    linear_combination hb

/-- Actual first S derivative evaluated against any fixed second
curvature plane. The spinor column can be an arbitrary spectator
column. Both independent physical differential identities enter
the exact finite Sfirst/Ssecond factorization. -/
theorem S_pair_column_zero (x : R4) (hx : x≠0) (q : LowPlane) :
    Sfirst (curvDerivativeColumn x q) * Matrix.of (fun a b=>spinorKernel a b x) +
      Ssecond (curvColumn x q) (fun μ => Matrix.of (fun a b=>spinorFirst x μ a b))=0 := by
  apply literal_S_divergence
  · exact curvDerivative_maxwell x hx q
  · exact curvDerivative_bianchi x hx q
  · exact spinor_Dirac_row x hx

end
end ChargeCalibration


namespace ChargeCalibration
open LatticeGap GoT MeasureTheory Set LinearJets.RadialGaussian
open XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators ContDiff Matrix
noncomputable section

def SPairLetter (μ α : Fin 4) (t : TPairIndex) : Raw :=
  currentSCoeff μ α t.1 t.2.1 •
    LinearJets.RadialGaussian.basisRaw (currentPairMonoid t.1 t.2.1 t.2.2)

theorem rawS_finite_basis (μ α : Fin 4) : rawS μ α=∑ t:TPairIndex,SPairLetter μ α t := by
  unfold rawS colorDotRaw
  simp only [SPairLetter,Finset.smul_sum,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro c _
  unfold LinearJets.RadialGaussian.basisRaw currentPairMonoid
  simp [word,FreeMonoid.ofList_cons,map_mul,
    FreeAlgebra.equivMonoidAlgebraFreeMonoid]

theorem radial_expand_rawS (μ α : Fin 4) :
    LinearJets.RadialRaw.expand (rawS μ α)=rawS μ α := by
  simp [rawS,colorDotRaw,word,map_sum,map_mul,map_smul,
    radial_expand_curv_zero,radial_expand_gluino_zero]

def oldSTkernel (x : R4) (μ l α β : Fin 4) : ℂ :=
  3*∑ p : LowPlane,∑ q : LowPlane,∑ a : Fin 4,∑ b : Fin 4,
    currentSCoeff μ α p a*currentTCoeff l β q b*
      curvatureKernel p.1.1 p.1.2 q.1.1 q.1.2 x*spinorKernel a b x

theorem actual_free_ST_point (x y : E4) (μ l α β : Fin 4) :
    pointRaw (![x,y]) (![rawS μ α,rawT l β]) =
      oldSTkernel (oldCoords (x-y)) μ l α β := by
  unfold pointRaw
  have h (i : Fin 2) : LinearJets.RadialRaw.expand (![rawS μ α,rawT l β] i)=
      ![rawS μ α,rawT l β] i := by
    fin_cases i
    · exact radial_expand_rawS _ _
    · exact radial_expand_rawT _ _
  have hx : (fun i : Fin 2 => oldCoords (![x, y] i)) = ![oldCoords x, oldCoords y] := by
    funext i; fin_cases i <;> rfl
  simp_rw [h]
  rw [hx, rawMoment_eq_universal, rawS_finite_basis, rawT_finite_basis, bilinear_raw_sum]
  have hterm (s t : TPairIndex) :
      rawMomentML ![oldCoords x, oldCoords y] ![SPairLetter μ α s, TPairLetter l β t] =
        currentSCoeff μ α s.1 s.2.1 * currentTCoeff l β t.1 t.2.1 *
          if s.2.2 = t.2.2 then
            curvatureKernel s.1.1.1 s.1.1.2 t.1.1.1 t.1.1.2 (oldCoords (x - y)) *
              spinorKernel s.2.1 t.2.1 (oldCoords (x - y))
          else 0 := by
    unfold SPairLetter TPairLetter
    rw [bilinear_raw_smul]
    have hvec :
        (![LinearJets.RadialGaussian.basisRaw (currentPairMonoid s.1 s.2.1 s.2.2),
           LinearJets.RadialGaussian.basisRaw (currentPairMonoid t.1 t.2.1 t.2.2)] : Fin 2 → Raw) =
        fun i => LinearJets.RadialGaussian.basisRaw
          (![currentPairMonoid s.1 s.2.1 s.2.2, currentPairMonoid t.1 t.2.1 t.2.2] i) := by
      funext i; fin_cases i <;> rfl
    rw [hvec, rawMoment_basis, Tpair_monoid_read]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← oldCoords_sub]
  simp_rw [hterm]
  unfold oldSTkernel
  simp only [Fintype.sum_prod_type]
  simp_rw [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => by ring

theorem oldSTkernel_smooth (μ l α β : Fin 4) :
    ContDiffOn ℝ ∞ (fun x=>oldSTkernel x μ l α β) nz := by
  unfold oldSTkernel
  refine contDiffOn_const.mul (ContDiffOn.sum fun p _ => ContDiffOn.sum fun q _ =>
    ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ => ?_)
  exact (contDiffOn_const.mul (curvature_smooth _ _ _ _)).mul (spinor_smooth a b)

def oldSTdiv (x : R4) (l α β : Fin 4) : ℂ :=
  3*∑ μ : Fin 4,∑ p : LowPlane,∑ q : LowPlane,∑ a : Fin 4,∑ b : Fin 4,
    currentSCoeff μ α p a*currentTCoeff l β q b*
    (curvatureFirst x μ p.1.1 p.1.2 q.1.1 q.1.2*spinorKernel a b x+
      curvatureKernel p.1.1 p.1.2 q.1.1 q.1.2 x*spinorFirst x μ a b)

theorem oldSTdiv_derivative (x : R4) (hx : x≠0) (l α β : Fin 4) :
    (∑ μ : Fin 4,partialDeriv μ (fun y=>oldSTkernel y μ l α β) x)=oldSTdiv x l α β := by
  have hnx : normSq x ≠ 0 := (normSq_pos x hx).ne'
  have hterm (μ : Fin 4) :
      partialDeriv μ (fun y => oldSTkernel y μ l α β) x =
        3 * ∑ p : LowPlane, ∑ q : LowPlane, ∑ a : Fin 4, ∑ b : Fin 4,
          currentSCoeff μ α p a * currentTCoeff l β q b *
          (curvatureFirst x μ p.1.1 p.1.2 q.1.1 q.1.2 * spinorKernel a b x +
            curvatureKernel p.1.1 p.1.2 q.1.1 q.1.2 x * spinorFirst x μ a b) := by
    have hsm : DifferentiableAt ℝ (fun y => oldSTkernel y μ l α β) x :=
      ((oldSTkernel_smooth μ l α β).contDiffAt (nz_open.mem_nhds hx)).differentiableAt (by simp)
    rw [partial_eq_oldLine x μ hsm]
    have hdc (p q : LowPlane) :
        HasDerivAt (fun t => curvatureKernel p.1.1 p.1.2 q.1.1 q.1.2 (oldLine x μ t))
          (curvatureFirst x μ p.1.1 p.1.2 q.1.1 q.1.2) 0 := by
      have hd : DifferentiableAt ℝ (curvatureKernel p.1.1 p.1.2 q.1.1 q.1.2) x :=
        ((curvature_smooth _ _ _ _).contDiffAt (nz_open.mem_nhds hx)).differentiableAt (by simp)
      have hx0 : oldLine x μ 0 = x := by simp [oldLine]
      have hf' : HasFDerivAt (curvatureKernel p.1.1 p.1.2 q.1.1 q.1.2)
          (fderiv ℝ (curvatureKernel p.1.1 p.1.2 q.1.1 q.1.2) x) (oldLine x μ 0) := by
        rw [hx0]; exact hd.hasFDerivAt
      rw [← curvature_first x hnx μ p.1.1 p.1.2 q.1.1 q.1.2]
      exact hf'.comp_hasDerivAt 0 (oldLine_deriv x μ)
    have hds (a b : Fin 4) :
        HasDerivAt (fun t => spinorKernel a b (oldLine x μ t))
          (spinorFirst x μ a b) 0 := by
      have hs : DifferentiableAt ℝ (spinorKernel a b) x :=
        ((spinor_smooth a b).contDiffAt (nz_open.mem_nhds hx)).differentiableAt (by simp)
      have hx0 : oldLine x μ 0 = x := by simp [oldLine]
      have hf' : HasFDerivAt (spinorKernel a b)
          (fderiv ℝ (spinorKernel a b) x) (oldLine x μ 0) := by
        rw [hx0]; exact hs.hasFDerivAt
      rw [← spinor_first x hnx μ a b]
      exact hf'.comp_hasDerivAt 0 (oldLine_deriv x μ)
    have hsum : HasDerivAt (fun t => oldSTkernel (oldLine x μ t) μ l α β)
        (3 * ∑ p : LowPlane, ∑ q : LowPlane, ∑ a : Fin 4, ∑ b : Fin 4,
          (((currentSCoeff μ α p a * currentTCoeff l β q b) *
            curvatureFirst x μ p.1.1 p.1.2 q.1.1 q.1.2) * spinorKernel a b (oldLine x μ 0) +
          ((currentSCoeff μ α p a * currentTCoeff l β q b) *
            curvatureKernel p.1.1 p.1.2 q.1.1 q.1.2 (oldLine x μ 0)) * spinorFirst x μ a b)) 0 := by
      unfold oldSTkernel
      refine HasDerivAt.const_mul 3 (HasDerivAt.fun_sum fun p _ => HasDerivAt.fun_sum fun q _ =>
        HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ => ?_)
      exact ((hdc p q).const_mul (currentSCoeff μ α p a * currentTCoeff l β q b)).fun_mul (hds a b)
    rw [hsum.deriv]
    simp only [oldLine, zero_smul, add_zero]
    congr 1
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  simp_rw [hterm]
  unfold oldSTdiv
  rw [Finset.mul_sum]

theorem oldSTdiv_factor (x : R4) (l α β : Fin 4) :
    oldSTdiv x l α β =
      3*∑ q : LowPlane,∑ b : Fin 4,currentTCoeff l β q b*
      (Sfirst (curvDerivativeColumn x q)*Matrix.of (fun a b=>spinorKernel a b x)+
       Ssecond (curvColumn x q) (fun μ => Matrix.of (fun a b=>spinorFirst x μ a b))) α b := by
  unfold oldSTdiv
  congr 1
  have hinner (q : LowPlane) (b : Fin 4) :
      (Sfirst (curvDerivativeColumn x q) * Matrix.of (fun a b => spinorKernel a b x) +
        Ssecond (curvColumn x q) (fun μ => Matrix.of (fun a b => spinorFirst x μ a b))) α b =
      ∑ μ : Fin 4, ∑ p : LowPlane, ∑ a : Fin 4,
        currentSCoeff μ α p a *
          (curvatureFirst x μ p.1.1 p.1.2 q.1.1 q.1.2 * spinorKernel a b x +
            curvatureKernel p.1.1 p.1.2 q.1.1 q.1.2 x * spinorFirst x μ a b) := by
    have h1 :
        (Sfirst (curvDerivativeColumn x q) * Matrix.of (fun a b => spinorKernel a b x)) α b =
        ∑ μ : Fin 4, ∑ p : LowPlane, ∑ a : Fin 4,
          currentSCoeff μ α p a * (curvatureFirst x μ p.1.1 p.1.2 q.1.1 q.1.2 * spinorKernel a b x) := by
      rw [Matrix.mul_apply]
      simp only [Sfirst, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        curvDerivativeColumn, Matrix.of_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Finset.sum_comm]
      rw [← Equiv.sum_comp lowPlaneEquiv]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun a _ => ?_
      simp only [lowPlaneEquiv, Equiv.ofBijective_apply, lowPlaneAt, currentSCoeff]
      ring
    have h2 :
        (Ssecond (curvColumn x q) (fun μ => Matrix.of (fun a b => spinorFirst x μ a b))) α b =
        ∑ μ : Fin 4, ∑ p : LowPlane, ∑ a : Fin 4,
          currentSCoeff μ α p a * (curvatureKernel p.1.1 p.1.2 q.1.1 q.1.2 x * spinorFirst x μ a b) := by
      simp only [Ssecond, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Matrix.mul_apply]
      simp only [gammaF, Finset.sum_mul, smul_mul_assoc, Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul, curvColumn, Matrix.of_apply]
      rw [Finset.sum_comm]
      rw [← Equiv.sum_comp lowPlaneEquiv]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun a _ => ?_
      simp only [lowPlaneEquiv, Equiv.ofBijective_apply, lowPlaneAt, currentSCoeff]
      ring
    rw [Matrix.add_apply, h1, h2]
    simp only [← Finset.sum_add_distrib, ← mul_add]
  simp_rw [hinner, Finset.mul_sum]
  -- Reorder (μ, p, q, a, b) on LHS to (q, b, μ, p, a) on RHS
  have hlhs :
      (∑ μ : Fin 4, ∑ p : LowPlane, ∑ q : LowPlane, ∑ a : Fin 4, ∑ b : Fin 4,
        currentSCoeff μ α p a * currentTCoeff l β q b *
          (curvatureFirst x μ p.1.1 p.1.2 q.1.1 q.1.2 * spinorKernel a b x +
            curvatureKernel p.1.1 p.1.2 q.1.1 q.1.2 x * spinorFirst x μ a b)) =
      ∑ q : LowPlane, ∑ b : Fin 4, ∑ μ : Fin 4, ∑ p : LowPlane, ∑ a : Fin 4,
        currentTCoeff l β q b * (currentSCoeff μ α p a *
          (curvatureFirst x μ p.1.1 p.1.2 q.1.1 q.1.2 * spinorKernel a b x +
            curvatureKernel p.1.1 p.1.2 q.1.1 q.1.2 x * spinorFirst x μ a b)) := by
    conv_lhs => arg 2; ext μ; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    conv_lhs => arg 2; ext μ; arg 2; ext p; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext μ; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun μ _ =>
      Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun a _ => by ring
  exact hlhs

theorem oldSTdiv_zero (x : R4) (hx : x≠0) (l α β : Fin 4) : oldSTdiv x l α β=0 := by
  rw [oldSTdiv_factor]
  simp_rw [S_pair_column_zero x hx,Matrix.zero_apply,mul_zero,Finset.sum_const_zero,mul_zero]

def physicalSKernel (μ : Fin 4) (z : E4) : ℂ :=
  oldSTkernel (oldCoords z) μ 3 0 3

theorem physicalS_smooth (μ : Fin 4) :
    ContDiffOn ℝ ∞ (physicalSKernel μ) {z:E4|z≠0} := by
  unfold physicalSKernel
  exact (oldSTkernel_smooth μ 3 0 3).comp oldCoords_smooth.contDiffOn
    (fun x hx=>fun e=>hx (oldCoords_injective (e.trans (by funext i; simp [oldCoords]))))

theorem physicalS_derivative (μ : Fin 4) (x : E4) (hx : x≠0) :
    fderiv ℝ (physicalSKernel μ) x (EuclideanSpace.single (μ+1) 1)=
      partialDeriv μ (fun z=>oldSTkernel z μ 3 0 3) (oldCoords x) := by
  have hxn : oldCoords x≠0 := fun e=>hx (oldCoords_injective (e.trans (by funext i; simp [oldCoords])))
  have hf := ((physicalS_smooth μ).contDiffAt
    (isClosed_singleton.isOpen_compl.mem_nhds hx)).differentiableAt (by simp)
  have hx0 : x + (0:ℝ) • EuclideanSpace.single (μ+1) (1:ℝ) = x := by simp
  have hline := ((hasDerivAt_id' (0:ℝ)).smul_const (EuclideanSpace.single (μ+1) (1:ℝ))).const_add x
  have hf' : HasFDerivAt (physicalSKernel μ) (fderiv ℝ (physicalSKernel μ) x)
      (x + (0:ℝ) • EuclideanSpace.single (μ+1) (1:ℝ)) := by
    rw [hx0]; exact hf.hasFDerivAt
  have h := hf'.comp_hasDerivAt 0 hline
  have hder : fderiv ℝ (physicalSKernel μ) x (EuclideanSpace.single (μ+1) 1) =
      deriv (fun t => physicalSKernel μ (line x (μ+1) t)) 0 := by
    simpa only [Function.comp_def, line, one_smul] using h.deriv.symm
  have he := partial_eq_oldLine (oldCoords x) μ
    (((oldSTkernel_smooth μ 3 0 3).contDiffAt (nz_open.mem_nhds hxn)).differentiableAt (by simp))
  rw [hder, he]
  simp [physicalSKernel, oldCoords_line]

theorem physicalS_divergence (x : E4) (hx : x≠0) :
    (∑ μ : Fin 4,fderiv ℝ (physicalSKernel μ) x (EuclideanSpace.single (μ+1) 1))=0 := by
  have ho : oldCoords x≠0 := fun e=>hx (oldCoords_injective (e.trans (by funext i; simp [oldCoords])))
  simp_rw [physicalS_derivative _ _ hx]
  rw [oldSTdiv_derivative _ ho,oldSTdiv_zero _ ho]

end
end ChargeCalibration


namespace ChargeCalibration
open GoT LatticeGap MeasureTheory Set LinearJets.RadialGaussian
open scoped BigOperators ContDiff Matrix
noncomputable section

theorem freeS_word_product (F : ActualFreeCalibration) (μ : Fin 4) :
    freeWordRead (F.base.read 1) (divergenceWord .S μ) =
      ∫ xy : E4×E4, profile [μ] F.pair.g xy.1*F.pair.gp xy.2*
        physicalSKernel μ (xy.1-xy.2) := by
  have h := (volume_preserving_finTwoArrow E4).integral_comp'
    (fun xy : E4×E4=>profile [μ] F.pair.g xy.1*F.pair.gp xy.2*
      physicalSKernel μ (xy.1-xy.2))
  rw [←h]
  unfold freeWordRead
  change (∫ X : Fin 2 → E4, freeWordIntegrand (F.base.read 1) (divergenceWord .S μ) X) = _
  apply integral_congr_ae
  filter_upwards [] with X
  have hX : (![X 0,X 1]:Fin 2→E4)=X := by
    funext i; fin_cases i <;> rfl
  simp only [MeasurableEquiv.finTwoArrow_apply]
  unfold freeWordIntegrand freeWordPoint
  change (∏ i : Fin 2, F.base.read 1 ((divergenceWord .S μ).get i).profile (X i)) *
      pointRaw X (fun i : Fin 2 => ((divergenceWord .S μ).get i).label) = _
  have hlab : (fun i : Fin 2 => ((divergenceWord .S μ).get i).label) = ![rawS μ 0, rawT 3 3] := by
    funext i; fin_cases i <;> rfl
  rw [hlab, ←hX, actual_free_ST_point]
  simp only [Fin.prod_univ_two, divergenceWord, ActualCalibrationProfiles.read,
    Complex.ofReal_one, one_smul, F.pair_g, F.pair_gp]
  rfl

theorem freeS_word_derivative (F : ActualFreeCalibration) (μ : Fin 4) :
    freeWordRead (F.base.read 1) (divergenceWord .S μ) =
      -(∫ x, fderiv ℝ (physicalSKernel μ) x (EuclideanSpace.single (μ+1) 1)
          ∂F.pair.separation.law) := by
  let D : E4→ℂ := fun x=>fderiv ℝ (physicalSKernel μ) x (EuclideanSpace.single (μ+1) 1)
  have hDc : ContinuousOn D {z:E4|z≠0} :=
    ((physicalS_smooth μ).continuousOn_fderiv_of_isOpen isClosed_singleton.isOpen_compl
      (by simp)).clm_apply continuousOn_const
  have hD : Integrable D F.pair.separation.law := off_origin F.pair.separation hDc
  have hmeas : Measurable D := measurable_fderiv_apply_const ℝ _ _
  have hs := actual_free_pair_sep F
  have h1 : HasCompactSupport (profile [μ] F.pair.g) :=
    F.pair.compact.1.of_isClosed_subset (isClosed_tsupport _) (ordinary_profile_support μ _)
  have hsep' := hs.mono_left (ordinary_profile_support μ _)
  have hi1 := separated_difference_integrable _ _ h1 F.pair.compact.2 hsep'
    (physicalSKernel μ) (physicalS_smooth μ).continuousOn
  have hi2 := separated_difference_integrable _ _ F.pair.compact.1 F.pair.compact.2 hs D hDc
  rw [freeS_word_product]
  exact derivative_difference_smear F.pair (physicalSKernel μ) hs (physicalS_smooth μ) μ D
    (fun _=>rfl) hmeas hD hi1 hi2

theorem actual_free_S (F : ActualFreeCalibration) : F.readings.S=0 := by
  change yDivergence (freeWordRead (F.base.read 1)) .S=0
  unfold yDivergence
  simp_rw [freeS_word_derivative]
  rw [Finset.sum_neg_distrib,←integral_finsetSum]
  · rw [show (∫ x, ∑ μ : Fin 4, fderiv ℝ (physicalSKernel μ) x
          (EuclideanSpace.single (μ+1) 1) ∂F.pair.separation.law)=0 from by
      calc
        _ = ∫ x, (0:ℂ) ∂F.pair.separation.law := by
          apply integral_congr_ae
          filter_upwards [F.pair.separation.bounds] with x hx
          exact physicalS_divergence x (point_ne F.pair.separation.hg hx.1)
        _ = 0 := integral_zero _ _]
    simp
  · intro μ _
    apply off_origin F.pair.separation
    exact ((physicalS_smooth μ).continuousOn_fderiv_of_isOpen
      isClosed_singleton.isOpen_compl (by simp)).clm_apply continuousOn_const

end
end ChargeCalibration

