import XuGap.ActualStationaryCompleteRawBoundedRead944
import XuGap.ActualStationaryCompleteRepairSigned944

/-! Actual local held-reference rough read. The original normalized
raw site/bond/tree law and original complete (118.4) repair law are
positive probability REFERENCES; the signed interacting factor is
inside F. Bound its actual coefficient difference, not a normalized
interacting expectation. No P short-zero condition or new law. -/
noncomputable section
namespace XuGap.ActualCompleteRepairHeldReadBound
open MeasureTheory
open scoped BigOperators
open XuGap
open XuGap.ActualFiniteSU2OverlapU01 (SU2 Site Link gaugeHaar)
open XuGap.ActualSU2HaarU01 (haar)
open XuGap.ActualStationaryCompleteRawRead944
open XuGap.ActualStationaryCompleteRawBoundedRead944
open XuGap.ActualRepairInstructionJoint948
open XuGap.ActualRepairInstructionCycleWeight948
open XuGap.ActualStationaryCompleteRepairRead944
open XuGap.ActualStationaryCompleteRepairSigned944

variable {K:Type*}[Fintype K]

theorem actual_raw_integral_bound (y:ℝ)(hy:0≤y)(Q:K→SU2)
    (F:(K→SU2)→ℂ)(M:ℝ)(hM:∀ V,‖F V‖≤M):
    ‖∫ V:K→SU2,F V*(originalRawRosterDensity944 y Q V:ℂ)
      ∂(Measure.pi fun _ : K=>gaugeHaar)‖≤M:=by
  have hi:Integrable (fun V:K→SU2=>originalRawRosterDensity944 y Q V)
      (Measure.pi fun _ :K=>gaugeHaar):=
    (raw_density_continuous y Q).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hb:=norm_integral_le_of_norm_le (hi.const_mul M)
    (f:=fun V:K→SU2=>F V*(originalRawRosterDensity944 y Q V:ℂ))
    (Filter.Eventually.of_forall (fun V=>by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (raw_density_nonnegative y hy Q V)]
      exact mul_le_mul_of_nonneg_right (hM V) (raw_density_nonnegative y hy Q V)))
  rw [integral_const_mul,originalRawRosterUnit944 y hy Q,mul_one] at hb
  exact hb

variable {n m:ℕ} {A B T:Type}[Fintype A][Fintype B][Fintype T]
variable {S O:Type*} {y:ℝ}

theorem actual_complete_raw_read_bound
    (D:CompleteRawStep (n:=n)(m:=m)(A:=A)(B:=B)(T:=T)(K:=K) S O y)
    (hy:0≤y)(x:S)
    (hs:∀ z a,0≤D.s x (D.U x) z a)
    (hb:∀ i e j,0≤D.b x (D.U x) i e j)
    (ht:∀ i j k,0≤D.t x (D.U x) i j k)
    (F:O→ℂ)(M:ℝ)(hM:∀ o,‖F o‖≤M):
    ‖D.read F x‖≤M:=by
  let W (R:OriginalWholeTag944 m A B T):ℝ:=
    originalWholeWeight944 (D.s x) (D.b x) (D.t x) (D.U x) R
  have hW:∀ R,0≤W R:=
    fun R=>mul_nonneg (mul_nonneg (Finset.prod_nonneg fun z _=>hs z _)
      (Finset.prod_nonneg fun e _=>hb R.1 e _)) (ht R.1 R.2.1 R.2.2)
  have hunit:(∑ R,W R)=1:=
    originalWholeWeightUnit944 (n:=n)(m:=m)
      (fun _=>D.s x (D.U x)) (fun _=>D.b x (D.U x)) (fun _=>D.t x (D.U x))
      (fun _ j=>D.hs x j) (fun _ i e=>D.hb x i e)
      (fun _ i j=>D.ht x i j) (D.U x)
  unfold CompleteRawStep.read
  calc
    _≤∑ R,‖(∫ V:K→SU2,F (D.out x R V)*
        (originalRawRosterDensity944 y (D.Q x R) V:ℂ)
        ∂(Measure.pi fun _ :K=>gaugeHaar))*(W R:ℂ)‖:=norm_sum_le _ _
    _≤∑ R,M*W R:=by
      apply Finset.sum_le_sum
      intro R _
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hW R)]
      exact mul_le_mul_of_nonneg_right
        (actual_raw_integral_bound y hy (D.Q x R) (F∘D.out x R) M
          (fun V=>hM (D.out x R V))) (hW R)
    _=M:=by rw [←Finset.mul_sum,hunit,mul_one]

variable {C Aux G X:Type*}[Fintype C][DecidableEq C]
  [Fintype Aux][DecidableEq Aux][Fintype G][Fintype X][Nonempty G]

/-- Independent probability only of the actual reference repair
draws (118.4), with the same colour cycles, mark weights,
site frames and priorities in both signed observers. -/
theorem actual_repair_aux_bound (len:C→ℕ)
    (hcycle:∀ c,cycleTotal (len c)≠0)
    (F:AuxObserver (Aux:=Aux)(G:=G)(X:=X) len)
    (M:ℝ)(hM:∀ q a g t,‖F q a g t‖≤M):
    ‖repairAuxRead len F‖≤M:=by
  have hc:∀ q:Colours len,0≤colourWeight len q:=
    fun q=>Finset.prod_nonneg fun c _=>cycle_probability_nonnegative (len c) (q c)
  have hm:∀ a:Aux→G,0≤markWeight a:=
    fun a=>Finset.prod_nonneg fun _ _=>by unfold markPointWeight; positivity
  have hc1:=colour_weight_unit len hcycle
  have hm1:=mark_weight_unit (Aux:=Aux)(G:=G)
  have hInner (q:Colours len)(a:Aux→G)(g:X→SU2):
      ‖∫ t:X→ℝ,F q a g t ∂(Measure.pi fun _ :X=>priorities)‖≤M:=by
    have hi:Integrable (fun _ : X→ℝ=>M) (Measure.pi fun _ :X=>priorities):=integrable_const M
    have h:=norm_integral_le_of_norm_le hi (f:=F q a g)
      (Filter.Eventually.of_forall (hM q a g))
    simpa using h
  have hFrame (q:Colours len)(a:Aux→G):
      ‖∫ g:X→SU2,∫ t:X→ℝ,F q a g t
        ∂(Measure.pi fun _ :X=>priorities)
        ∂(Measure.pi fun _ :X=>haar)‖≤M:=by
    have hi:Integrable (fun _ : X→SU2=>M) (Measure.pi fun _ :X=>haar):=integrable_const M
    have h:=norm_integral_le_of_norm_le hi
      (f:=fun g=>∫ t:X→ℝ,F q a g t ∂(Measure.pi fun _ :X=>priorities))
      (Filter.Eventually.of_forall (hInner q a))
    simpa using h
  unfold repairAuxRead
  have hEach (q:Colours len):
      ‖∑ a:Aux→G,(∫ g:X→SU2,∫ t:X→ℝ,F q a g t
          ∂(Measure.pi fun _ :X=>priorities)
          ∂(Measure.pi fun _ :X=>haar))*
        (colourWeight len q:ℂ)*(markWeight a:ℂ)‖
      ≤M*colourWeight len q:=by
    calc
      _≤∑ a,‖(∫ g:X→SU2,∫ t:X→ℝ,F q a g t
          ∂(Measure.pi fun _ :X=>priorities)
          ∂(Measure.pi fun _ :X=>haar))*
        (colourWeight len q:ℂ)*(markWeight a:ℂ)‖:=norm_sum_le _ _
      _≤∑ a,M*colourWeight len q*markWeight a:=by
        apply Finset.sum_le_sum
        intro a _
        simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hc q),abs_of_nonneg (hm a)]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hFrame q a) (hc q)) (hm a)
      _=M*colourWeight len q:=by rw [←Finset.mul_sum,hm1,mul_one]
  calc
    _≤∑ q,‖∑ a:Aux→G,(∫ g:X→SU2,∫ t:X→ℝ,F q a g t
          ∂(Measure.pi fun _ :X=>priorities)
          ∂(Measure.pi fun _ :X=>haar))*
        (colourWeight len q:ℂ)*(markWeight a:ℂ)‖:=norm_sum_le _ _
    _≤∑ q,M*colourWeight len q:=Finset.sum_le_sum (fun q _=>hEach q)
    _=M:=by rw [←Finset.mul_sum,hc1,mul_one]

theorem actual_complete_repair_read_bound
    (D:CompleteRawStep (n:=n)(m:=m)(A:=A)(B:=B)(T:=T)(K:=K) S O y)
    (hy:0≤y)(x:S)
    (hs:∀ z a,0≤D.s x (D.U x) z a)
    (hb:∀ i e j,0≤D.b x (D.U x) i e j)
    (ht:∀ i j k,0≤D.t x (D.U x) i j k)
    (len:C→ℕ)(hcycle:∀ c,cycleTotal (len c)≠0)
    (F:O→AuxObserver (Aux:=Aux)(G:=G)(X:=X) len)
    (M:ℝ)(hM:∀ o q a g t,‖F o q a g t‖≤M):
    ‖completeRepairRead D len F x‖≤M:=
  actual_complete_raw_read_bound D hy x hs hb ht
    (fun o=>repairAuxRead len (F o)) M
    (fun o=>actual_repair_aux_bound len hcycle (F o) M (hM o))

/-- Same held history, changed signed coefficient. The exact
linearity requires its actual prepared integrability, and the
pointwise bound is on the full signed coefficient difference.
This is a local rough step ingredient, not the complex all-
Components estimate or a fit. -/
theorem actual_complete_repair_same_read_difference
    (D:CompleteRawStep (n:=n)(m:=m)(A:=A)(B:=B)(T:=T)(K:=K) S O y)
    (hy:0≤y)(x:S)
    (hs:∀ z a,0≤D.s x (D.U x) z a)
    (hb:∀ i e j,0≤D.b x (D.U x) i e j)
    (ht:∀ i j k,0≤D.t x (D.U x) i j k)
    (len:C→ℕ)(hcycle:∀ c,cycleTotal (len c)≠0)
    (F G':O→AuxObserver (Aux:=Aux)(G:=G)(X:=X) len)
    (hF:∀ o,AuxIntegrable len (F o))
    (hGneg:∀ o,AuxIntegrable len (fun c a g t=>-(G' o c a g t)))
    (hFD:D.Adm (fun o=>repairAuxRead len (F o)))
    (hGDneg:D.Adm (fun o=>repairAuxRead len (fun c a g t=>-(G' o c a g t))))
    (M:ℝ)(hM:∀ o q a g t,‖F o q a g t-G' o q a g t‖≤M):
    ‖completeRepairRead D len F x-completeRepairRead D len G' x‖≤M:=by
  have hneg:=complete_repair_signed_const_mul D len G' (-1:ℂ) x
  simp only [neg_mul,one_mul,neg_one_mul] at hneg
  have hadd:=complete_repair_signed_add D len F
    (fun o c a g t=>-(G' o c a g t)) hF hGneg hFD hGDneg x
  rw [hneg] at hadd
  rw [sub_eq_add_neg,←hadd]
  exact actual_complete_repair_read_bound D hy x hs hb ht len hcycle
    (fun o q a g t=>F o q a g t+ -(G' o q a g t)) M
    (fun o q a g t=>by simpa only [←sub_eq_add_neg] using hM o q a g t)

end XuGap.ActualCompleteRepairHeldReadBound
end
#print axioms XuGap.ActualCompleteRepairHeldReadBound.actual_complete_repair_same_read_difference
