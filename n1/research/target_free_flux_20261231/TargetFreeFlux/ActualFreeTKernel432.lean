import TargetFreeFlux.ActualFreeCovarianceDerivatives432

/-! Full-index T current covariance and its exact divergence in
the original old spin/color frame. Actual increasing-plane raw
rows are matched to this full-index sum by antisymmetry. -/
namespace ChargeCalibration
open LatticeGap LinearJets.RadialGaussian
open XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators ContDiff Matrix
noncomputable section

def oldTkernel (x : R4) (μ l α β : Fin 4) : ℂ :=
  3*∑ j : Fin 4,∑ k : Fin 4,∑ a : Fin 4,∑ b : Fin 4,
    curvatureKernel μ j l k x * gammaSpin j α a *
      spinorKernel a b x * gammaSpin k β b

def oldTdiv (x : R4) (l α β : Fin 4) : ℂ :=
  3*∑ μ : Fin 4,∑ j : Fin 4,∑ k : Fin 4,∑ a : Fin 4,∑ b : Fin 4,
    (curvatureFirst x μ μ j l k * gammaSpin j α a *
       spinorKernel a b x * gammaSpin k β b+
     curvatureKernel μ j l k x * gammaSpin j α a *
       spinorFirst x μ a b * gammaSpin k β b)

theorem oldTkernel_smooth (μ l α β : Fin 4) :
    ContDiffOn ℝ ∞ (fun x=>oldTkernel x μ l α β) nz := by
  unfold oldTkernel
  refine contDiffOn_const.mul (ContDiffOn.sum fun j _ => ContDiffOn.sum fun k _ =>
    ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ => ?_)
  exact (((curvature_smooth μ j l k).mul contDiffOn_const).mul
    (spinor_smooth a b)).mul contDiffOn_const

theorem oldTdiv_derivative (x : R4) (hx : x≠0) (l α β : Fin 4) :
    (∑ μ : Fin 4, partialDeriv μ (fun y=>oldTkernel y μ l α β) x) = oldTdiv x l α β := by
  have hnx : normSq x ≠ 0 := (normSq_pos x hx).ne'
  have hterm (μ : Fin 4) :
      partialDeriv μ (fun y => oldTkernel y μ l α β) x =
        3 * ∑ j : Fin 4, ∑ k : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
          (curvatureFirst x μ μ j l k * gammaSpin j α a *
             spinorKernel a b x * gammaSpin k β b +
           curvatureKernel μ j l k x * gammaSpin j α a *
             spinorFirst x μ a b * gammaSpin k β b) := by
    have hsm : DifferentiableAt ℝ (fun y => oldTkernel y μ l α β) x :=
      ((oldTkernel_smooth μ l α β).contDiffAt (nz_open.mem_nhds hx)).differentiableAt (by simp)
    rw [partial_eq_oldLine x μ hsm]
    have hdc (j k : Fin 4) :
        HasDerivAt (fun t => curvatureKernel μ j l k (oldLine x μ t))
          (curvatureFirst x μ μ j l k) 0 := by
      have hd : DifferentiableAt ℝ (curvatureKernel μ j l k) x :=
        ((curvature_smooth μ j l k).contDiffAt (nz_open.mem_nhds hx)).differentiableAt (by simp)
      have hx0 : oldLine x μ 0 = x := by simp [oldLine]
      have hf' : HasFDerivAt (curvatureKernel μ j l k)
          (fderiv ℝ (curvatureKernel μ j l k) x) (oldLine x μ 0) := by
        rw [hx0]; exact hd.hasFDerivAt
      rw [← curvature_first x hnx μ μ j l k]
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
    have hsum : HasDerivAt (fun t => oldTkernel (oldLine x μ t) μ l α β)
        (3 * ∑ j : Fin 4, ∑ k : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
          ((curvatureFirst x μ μ j l k * gammaSpin j α a) * spinorKernel a b (oldLine x μ 0) +
           (curvatureKernel μ j l k (oldLine x μ 0) * gammaSpin j α a) * spinorFirst x μ a b) *
           gammaSpin k β b) 0 := by
      unfold oldTkernel
      refine HasDerivAt.const_mul 3 (HasDerivAt.fun_sum fun j _ => HasDerivAt.fun_sum fun k _ =>
        HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ => ?_)
      exact (((hdc j k).mul_const (gammaSpin j α a)).fun_mul (hds a b)).mul_const (gammaSpin k β b)
    rw [hsum.deriv]
    simp only [oldLine, zero_smul, add_zero, add_mul]
  simp_rw [hterm]
  unfold oldTdiv
  rw [Finset.mul_sum]

/-- Maxwell kills the entire curvature-derivative contribution,
coefficient by coefficient. No cancellation with the spinor
gradient is required. -/
theorem oldTdiv_spinor_only (x : R4) (hx : x≠0) (l α β : Fin 4) :
    oldTdiv x l α β =
      3*∑ μ : Fin 4,∑ j : Fin 4,∑ k : Fin 4,∑ a : Fin 4,∑ b : Fin 4,
        curvatureKernel μ j l k x * gammaSpin j α a *
          spinorFirst x μ a b * gammaSpin k β b := by
  unfold oldTdiv
  simp_rw [Finset.sum_add_distrib]
  have hz : (∑ μ : Fin 4,∑ j : Fin 4,∑ k : Fin 4,∑ a : Fin 4,∑ b : Fin 4,
    curvatureFirst x μ μ j l k*gammaSpin j α a*spinorKernel a b x*gammaSpin k β b)=0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j _
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro k _
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro a _
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro b _
    rw [←Finset.sum_mul,←Finset.sum_mul,←Finset.sum_mul,
       curvature_maxwell_row x (normSq_pos x hx).ne',zero_mul,zero_mul,zero_mul]
  rw [hz,zero_add]

/-- Exact original T-divergence equals the collaborator WickCurrent
when both are evaluated on the same physical free covariance. -/
theorem oldTdiv_wick (x : R4) (hx : x≠0) (l α β : Fin 4) :
    oldTdiv x l α β =
      ((12*κ^2/(oldRadius x:ℂ)^8) • wickCurrent (oldNormal x) l) α β := by
  rw [oldTdiv_spinor_only x hx]
  simp_rw [curvature_mirror x hx, spinor_gradient x hx]
  rw [← angularT_eq_wick]
  unfold angularTPhysical
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hmat :
      (gammaSpin j * gradient (oldNormal x) μ * chargeSpin * (gammaSpin k)ᵀ) α β =
        ∑ a : Fin 4, ∑ b : Fin 4,
          gammaSpin j α a * (gradient (oldNormal x) μ * chargeSpin) a b * gammaSpin k β b := by
    rw [mul_assoc (gammaSpin j) (gradient (oldNormal x) μ) chargeSpin]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [hmat]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have hr : (oldRadius x : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (normSq_pos x hx)).ne'
  field_simp [hr]
  ring

end
end ChargeCalibration


namespace ChargeCalibration
open LatticeGap LinearJets.RadialGaussian
open XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators Matrix
noncomputable section

theorem curvature_antisym_left (x : R4) (a b c d : Fin 4) :
    curvatureKernel a b c d x = -curvatureKernel b a c d x := by
  unfold curvatureKernel
  ring

theorem curvature_antisym_right (x : R4) (a b c d : Fin 4) :
    curvatureKernel a b c d x = -curvatureKernel a b d c x := by
  unfold curvatureKernel
  ring

/-- Increasing-plane sum gives the full antisymmetric index
contraction. This is an identity only after evaluation on an
antisymmetric covariance A, never an equality of free Raw letters. -/
theorem T_increasing_contract (A : Fin 4→Fin 4→ℂ)
    (hA : ∀ i j,A i j= -A j i) (μ α β : Fin 4) :
    (∑ p : LowPlane,currentTCoeff μ α p β*A p.1.1 p.1.2) =
      ∑ j : Fin 4,gammaSpin j α β*A μ j := by
  classical
  have hz : ∀ i, A i i = 0 := by
    intro i
    have h := hA i i
    linear_combination h / 2
  have hsub :
      (∑ p : LowPlane, currentTCoeff μ α p β * A p.1.1 p.1.2) =
        ∑ q ∈ Finset.univ.filter (fun q : Fin 4 × Fin 4 => q.1 < q.2),
          ((if μ = q.1 then gammaSpin q.2 α β else 0) -
            (if μ = q.2 then gammaSpin q.1 α β else 0)) * A q.1 q.2 := by
    refine Finset.sum_bij (fun p _ => p.1) (fun p _ => by simp [p.2])
      (fun _ _ _ _ h => Subtype.ext h) (fun q hq => ⟨⟨q, (Finset.mem_filter.mp hq).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  rw [hsub]
  simp only [Finset.sum_filter, Fintype.sum_prod_type, Fin.sum_univ_four]
  have h10 := hA 1 0; have h20 := hA 2 0; have h21 := hA 2 1
  have h30 := hA 3 0; have h31 := hA 3 1; have h32 := hA 3 2
  fin_cases μ <;> simp [hz, h10, h20, h21, h30, h31, h32]
  ring

def currentPairMonoid (p : LowPlane) (β : Fin 4) (c : Fin 3) : FreeMonoid Factor :=
  FreeMonoid.ofList [(.curv [] p.1.1 p.1.2,c),(.gluino [] β,c)]

theorem rawT_basis_sum (μ α : Fin 4) :
    rawT μ α= ∑ p : LowPlane,∑ β : Fin 4,∑ c : Fin 3,
      currentTCoeff μ α p β • LinearJets.RadialGaussian.basisRaw (currentPairMonoid p β c) := by
  unfold rawT colorDotRaw
  simp only [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro β _
  apply Finset.sum_congr rfl
  intro c _
  unfold LinearJets.RadialGaussian.basisRaw currentPairMonoid
  simp [word, FreeMonoid.ofList_cons, map_mul, FreeAlgebra.equivMonoidAlgebraFreeMonoid]

theorem radial_expand_rawT (μ α : Fin 4) :
    LinearJets.RadialRaw.expand (rawT μ α)=rawT μ α := by
  simp [rawT,colorDotRaw,word,map_sum,map_mul,map_smul,
    radial_expand_curv_zero,radial_expand_gluino_zero]

/-- Exact two current Wick read after four finite color/plane/spin
sums, before full-index contraction. -/
def planeTkernel (x : R4) (μ l α β : Fin 4) : ℂ :=
  3*∑ p : LowPlane,∑ q : LowPlane,∑ a : Fin 4,∑ b : Fin 4,
    currentTCoeff μ α p a*currentTCoeff l β q b*
      curvatureKernel p.1.1 p.1.2 q.1.1 q.1.2 x*spinorKernel a b x

theorem planeT_eq_full (x : R4) (μ l α β : Fin 4) :
    planeTkernel x μ l α β=oldTkernel x μ l α β := by
  unfold planeTkernel oldTkernel
  congr 1
  -- Swap p inside (q, a, b) to apply T_increasing_contract on p, then on q.
  have h1 :
      (∑ p : LowPlane, ∑ q : LowPlane, ∑ a : Fin 4, ∑ b : Fin 4,
        currentTCoeff μ α p a * currentTCoeff l β q b *
          curvatureKernel p.1.1 p.1.2 q.1.1 q.1.2 x * spinorKernel a b x) =
      ∑ q : LowPlane, ∑ a : Fin 4, ∑ b : Fin 4,
        (∑ p : LowPlane, currentTCoeff μ α p a * curvatureKernel p.1.1 p.1.2 q.1.1 q.1.2 x) *
          (currentTCoeff l β q b * spinorKernel a b x) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => by ring
  rw [h1]
  simp_rw [T_increasing_contract (fun i j => curvatureKernel i j _ _ x)
    (fun i j => curvature_antisym_left x i j _ _) μ α _]
  have h2 :
      (∑ q : LowPlane, ∑ a : Fin 4, ∑ b : Fin 4,
        (∑ j : Fin 4, gammaSpin j α a * curvatureKernel μ j q.1.1 q.1.2 x) *
          (currentTCoeff l β q b * spinorKernel a b x)) =
      ∑ j : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
        (∑ q : LowPlane, currentTCoeff l β q b * curvatureKernel μ j q.1.1 q.1.2 x) *
          (gammaSpin j α a * spinorKernel a b x) := by
    have hstep1 :
        (∑ q : LowPlane, ∑ a : Fin 4, ∑ b : Fin 4,
          (∑ j : Fin 4, gammaSpin j α a * curvatureKernel μ j q.1.1 q.1.2 x) *
            (currentTCoeff l β q b * spinorKernel a b x)) =
        ∑ q : LowPlane, ∑ j : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
          currentTCoeff l β q b * curvatureKernel μ j q.1.1 q.1.2 x *
            (gammaSpin j α a * spinorKernel a b x) := by
      refine Finset.sum_congr rfl fun q _ => ?_
      simp_rw [Finset.sum_mul]
      conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ =>
        Finset.sum_congr rfl fun b _ => by ring
    rw [hstep1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_mul]
  rw [h2]
  simp_rw [T_increasing_contract (fun i j => curvatureKernel μ _ i j x)
    (fun i j => curvature_antisym_right x μ _ i j) l β _]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp_rw [Finset.sum_mul]
  conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => by ring

end
end ChargeCalibration


namespace ChargeCalibration
open LatticeGap GoT LinearJets.RadialGaussian
open scoped BigOperators Matrix
noncomputable section

theorem bilinear_raw_sum {I J : Type*} [Fintype I] [Fintype J]
    (M : MultilinearMap ℂ (fun _ : Fin 2=>Raw) ℂ) (P : I→Raw) (Q : J→Raw) :
    M ![∑ i,P i,∑ j,Q j]=∑ i,∑ j,M ![P i,Q j] := by
  classical
  have e (a b : Raw) : (![a,b]:Fin 2→Raw)=Function.update (![0,b]:Fin 2→Raw) 0 a := by
    funext i
    fin_cases i <;> simp
  have f (a b : Raw) : (![a,b]:Fin 2→Raw)=Function.update (![a,0]:Fin 2→Raw) 1 b := by
    funext i
    fin_cases i <;> simp
  rw [e,M.map_update_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← e,f,M.map_update_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [←f]

theorem bilinear_raw_smul (M : MultilinearMap ℂ (fun _ : Fin 2=>Raw) ℂ)
    (c d : ℂ) (P Q : Raw) :
    M ![c•P,d•Q]=c*d*M ![P,Q] := by
  have e (a b : Raw) : (![a,b]:Fin 2→Raw)=Function.update (![0,b]:Fin 2→Raw) 0 a := by
    funext i; fin_cases i <;> simp
  have f (a b : Raw) : (![a,b]:Fin 2→Raw)=Function.update (![a,0]:Fin 2→Raw) 1 b := by
    funext i; fin_cases i <;> simp
  rw [e,M.map_update_smul,←e,f,M.map_update_smul,←f,smul_eq_mul,smul_eq_mul,mul_assoc]

abbrev TPairIndex := LowPlane × Fin 4 × Fin 3

def TPairLetter (μ α : Fin 4) (t : TPairIndex) : Raw :=
  currentTCoeff μ α t.1 t.2.1 •
    LinearJets.RadialGaussian.basisRaw (currentPairMonoid t.1 t.2.1 t.2.2)

theorem rawT_finite_basis (μ α : Fin 4) : rawT μ α=∑ t:TPairIndex,TPairLetter μ α t := by
  rw [rawT_basis_sum]
  simp [TPairLetter,Fintype.sum_prod_type]

theorem Tpair_monoid_read (x : Fin 2→R4) (p q : LowPlane) (a b : Fin 4) (c d : Fin 3) :
    wickWord x ![currentPairMonoid p a c,currentPairMonoid q b d] =
      if c=d then curvatureKernel p.1.1 p.1.2 q.1.1 q.1.2 (x 0-x 1)*
        spinorKernel a b (x 0-x 1) else 0 := by
  simp only [wickWord, currentPairMonoid, List.ofFn_succ, List.ofFn_zero,
    Matrix.cons_val_zero, Matrix.cons_val_succ, FreeMonoid.toList_ofList,
    List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
    List.cons_append, List.nil_append, List.length_cons, List.length_nil]
  exact old_current_pair_recurrence x _ _ _ _ _ _ c d

theorem actual_free_T_point (x y : E4) (μ l α β : Fin 4) :
    pointRaw (![x,y]) (![rawT μ α,rawT l β]) =
      oldTkernel (oldCoords (x-y)) μ l α β := by
  unfold pointRaw
  have h (i : Fin 2) : LinearJets.RadialRaw.expand (![rawT μ α,rawT l β] i)=
      ![rawT μ α,rawT l β] i := by
    fin_cases i <;> exact radial_expand_rawT _ _
  have hx : (fun i : Fin 2 => oldCoords (![x, y] i)) = ![oldCoords x, oldCoords y] := by
    funext i
    fin_cases i <;> rfl
  simp_rw [h]
  rw [hx, rawMoment_eq_universal, rawT_finite_basis, rawT_finite_basis, bilinear_raw_sum]
  have hterm (s t : TPairIndex) :
      rawMomentML ![oldCoords x, oldCoords y] ![TPairLetter μ α s, TPairLetter l β t] =
        currentTCoeff μ α s.1 s.2.1 * currentTCoeff l β t.1 t.2.1 *
          if s.2.2 = t.2.2 then
            curvatureKernel s.1.1.1 s.1.1.2 t.1.1.1 t.1.1.2 (oldCoords (x - y)) *
              spinorKernel s.2.1 t.2.1 (oldCoords (x - y))
          else 0 := by
    unfold TPairLetter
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
  rw [← planeT_eq_full]
  unfold planeTkernel
  simp only [Fintype.sum_prod_type]
  simp_rw [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  -- Pull color sum out (factor 3) and align (p, q, a, b) sums
  have hcol :
      (∑ p : LowPlane, ∑ a : Fin 4, ∑ _c : Fin 3, ∑ q : LowPlane, ∑ b : Fin 4,
        currentTCoeff μ α p a * currentTCoeff l β q b *
          (curvatureKernel p.1.1 p.1.2 q.1.1 q.1.2 (oldCoords (x - y)) *
            spinorKernel a b (oldCoords (x - y)))) =
      3 * ∑ p : LowPlane, ∑ q : LowPlane, ∑ a : Fin 4, ∑ b : Fin 4,
        currentTCoeff μ α p a * currentTCoeff l β q b *
          curvatureKernel p.1.1 p.1.2 q.1.1 q.1.2 (oldCoords (x - y)) *
            spinorKernel a b (oldCoords (x - y)) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ => by ring
  exact hcol

end
end ChargeCalibration

