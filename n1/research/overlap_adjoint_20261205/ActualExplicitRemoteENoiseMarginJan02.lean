import ActualCProtectedOuterHeldJan02
import ActualExplicitRareRoleVariantsJan02
import ActualOldFrameExpGroupCore432

/-! Exact numerical part of the actual complete-remote E guard.
The stationary ideal is the actual relative linear response at
the original physical copied field. Its same-law deterministic
mean receipt is supplied by the previous actual scheduled row.
No independent ideal gauge field or Gaussian. The group Lipschitz
lemma is the explicit universal SU2 quaternion algebra below. Native coimport pending. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualU1AdjointAlgebraU01
open scoped BigOperators Matrix Matrix.Norms.L2Operator
noncomputable section
variable {N:ℕ+}{I RR:Type}[Fintype I][DecidableEq I][Fintype RR]
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable (A:ActualOrdinaryHeldPhysicalCoordinates N I RR)

/-- Exact universal exponential chord Lipschitz estimate on the
actual quaternion group. This proof is algebraic, with no
differentiable-chart assumption, and includes both zero radii. -/
theorem actualRemoteEExpChordLipschitzJan02(u v:Fin 3→ℝ):
    chord (actualFrameExpGroup u*(actualFrameExpGroup v)⁻¹)≤∑c,|u c-v c|:=by
  let r:=Real.sqrt (∑c,u c^2)
  let s:=Real.sqrt (∑c,v c^2)
  let d:=∑c,u c*v c
  have hr0:0≤r:=Real.sqrt_nonneg _
  have hs0:0≤s:=Real.sqrt_nonneg _
  have hr:r^2=∑c,u c^2:=Real.sq_sqrt (Finset.sum_nonneg (fun c _=>sq_nonneg (u c)))
  have hs:s^2=∑c,v c^2:=Real.sq_sqrt (Finset.sum_nonneg (fun c _=>sq_nonneg (v c)))
  have hread:(fundamental (actualFrameExpGroup u*(actualFrameExpGroup v)⁻¹) 0 0).re=
      actualFrameCosSeries (∑c,u c^2)*actualFrameCosSeries (∑c,v c^2)+
      actualFrameSincSeries (∑c,u c^2)*actualFrameSincSeries (∑c,v c^2)*d:=by
    rw [fund_mul,fund_inv,actualFrameExpGroupMatrix,actualFrameExpGroupMatrix,
      actualFrameExpQuat,actualFrameExpQuat]
    simp [d,quat,Matrix.mul_apply,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,
      Fin.sum_univ_two,Fin.sum_univ_three,Complex.add_re,Complex.mul_re,
      Complex.sub_re,Complex.conj_re,Complex.conj_im,Complex.neg_re,Complex.neg_im]
    ring
  rw [←hr,←hs,actualFrameCosSquareEval,actualFrameCosSquareEval] at hread
  have hc2:=chord_sq (actualFrameExpGroup u*(actualFrameExpGroup v)⁻¹)
  rw [hread] at hc2
  have hsum:chord (actualFrameExpGroup u*(actualFrameExpGroup v)⁻¹)^2≤
      ∑c,(u c-v c)^2:=by
    by_cases hz:r=0
    · have hu0:∀c,u c=0:=by
        intro c
        have h: u c^2≤∑a,u a^2 :=
          Finset.single_le_sum (fun a _=>sq_nonneg (u a)) (Finset.mem_univ c)
        rw [←hr,hz] at h
        nlinarith
      have hd:d=0:=by simp [d,hu0]
      rw [hz,hd] at hc2
      simp at hc2
      simp [hu0]
      rw [←hs]
      nlinarith [Real.one_sub_sq_div_two_le_cos (x:=s)]
    · by_cases hz':s=0
      · have hv0:∀c,v c=0:=by
          intro c
          have h:v c^2≤∑a,v a^2 :=
            Finset.single_le_sum (fun a _=>sq_nonneg (v a)) (Finset.mem_univ c)
          rw [←hs,hz'] at h
          nlinarith
        have hd:d=0:=by simp [d,hv0]
        rw [hz',hd] at hc2
        simp at hc2
        simp [hv0]
        rw [←hr]
        nlinarith [Real.one_sub_sq_div_two_le_cos (x:=r)]
      · have hrp:0<r:=lt_of_le_of_ne hr0 (Ne.symm hz)
        have hsp:0<s:=lt_of_le_of_ne hs0 (Ne.symm hz')
        have hrs:0<r*s:=mul_pos hrp hsp
        have hsq:0≤∑c,(s*u c-r*v c)^2:=Finset.sum_nonneg (fun c _=>sq_nonneg _)
        have heq:∑c,(s*u c-r*v c)^2=2*r*s*(r*s-d):=by
          calc
            _=s^2*(∑c,u c^2)+r^2*(∑c,v c^2)-2*r*s*d:=by
              simp [d,Fin.sum_univ_three];ring
            _=_:=by rw [←hr,←hs];ring
        rw [heq] at hsq
        have hd:d≤r*s:=by
          by_contra hn
          have hneg:2*r*s*(r*s-d)<0:=mul_neg_of_pos_of_neg (by positivity) (by linarith)
          linarith
        have hθ:0≤1-d/(r*s):=sub_nonneg.mpr ((div_le_iff₀ hrs).2 (by simpa using hd))
        have hsin:Real.sin r*Real.sin s≤r*s:=by
          calc
            _≤|Real.sin r*Real.sin s|:=le_abs_self _
            _=|Real.sin r|*|Real.sin s|:=abs_mul _ _
            _≤r*s:=mul_le_mul (by simpa [abs_of_nonneg hr0] using Real.abs_sin_le_abs r)
              (by simpa [abs_of_nonneg hs0] using Real.abs_sin_le_abs s) (abs_nonneg _) hr0
        rw [actualFrameSincSquareEval _ hz,actualFrameSincSquareEval _ hz'] at hc2
        have hh:chord (actualFrameExpGroup u*(actualFrameExpGroup v)⁻¹)^2=
            2*(1-Real.cos (r-s))+2*(Real.sin r*Real.sin s)*(1-d/(r*s)):=by
          rw [hc2,Real.cos_sub]
          field_simp [hz,hz']
          ring
        have hcos:2*(1-Real.cos (r-s))≤(r-s)^2:=by
          nlinarith [Real.one_sub_sq_div_two_le_cos (x:=r-s)]
        have hterm:2*(Real.sin r*Real.sin s)*(1-d/(r*s))≤
             2*(r*s)*(1-d/(r*s)):=
          mul_le_mul_of_nonneg_right (by linarith) hθ
        have hdiff:(r-s)^2+2*(r*s)*(1-d/(r*s))=∑c,(u c-v c)^2:=by
          calc
            _=r^2+s^2-2*d:=by field_simp [hz,hz'];ring
            _=_:=by rw [hr,hs];simp [d,Fin.sum_univ_three];ring
        rw [←hdiff]
        linarith
  have hnon:0≤∑c:Fin 3,|u c-v c|:=Finset.sum_nonneg (fun c _=>abs_nonneg _)
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) hnon).mp
  apply hsum.trans
  simp only [Fin.sum_univ_three]
  nlinarith [sq_abs (u 0-v 0),sq_abs (u 1-v 1),sq_abs (u 2-v 2),
    mul_nonneg (abs_nonneg (u 0-v 0)) (abs_nonneg (u 1-v 1)),
    mul_nonneg (abs_nonneg (u 0-v 0)) (abs_nonneg (u 2-v 2)),
    mul_nonneg (abs_nonneg (u 1-v 1)) (abs_nonneg (u 2-v 2))]

/-- The exact current complete-color noisy coordinate on this
one actual Used chart. Inactive coordinates are literally zero. -/
theorem actualRemoteENoiseShiftJan02 (z:A.used→ℝ)(e:Link N.val)(c:Fin 3)
    (hy:0≤A.y)(hUsed:∀i:I,(A.w.loc i).1=e→i∈A.used):
    |actualCOuterHeldA A z (e,c)-actualCOuterHeldA A 0 (e,c)|≤
      (Real.sqrt A.y)⁻¹*actualOldOccupiedUsedNoiseRadius432 A z e:=by
  classical
  have hg:0≤(Real.sqrt A.y)⁻¹:=inv_nonneg.mpr (Real.sqrt_nonneg _)
  by_cases hi:∃i:I,A.w.loc i=(e,c)
  · obtain ⟨i,hi⟩:=hi
    let j:A.used:=⟨i,hUsed i (congrArg Prod.fst hi)⟩
    have hl:(A.w.loc j.val).1=e:=congrArg Prod.fst hi
    have hn:∀k:A.used,0≤(if (A.w.loc k.val).1=e then (z k)^2 else 0):=by
      intro k;split <;> positivity
    have hsum:0≤∑k:A.used,if (A.w.loc k.val).1=e then (z k)^2 else 0:=
      Finset.sum_nonneg (fun k _=>hn k)
    have hsq:(z j)^2≤∑k:A.used,if (A.w.loc k.val).1=e then (z k)^2 else 0:=by
      simpa [hl] using
        (Finset.single_le_sum (fun k (_:k∈Finset.univ)=>hn k) (Finset.mem_univ j))
    have habs:|z j|≤actualOldOccupiedUsedNoiseRadius432 A z e:=by
      unfold actualOldOccupiedUsedNoiseRadius432
      have h0:=Real.sqrt_nonneg (∑k:A.used,if (A.w.loc k.val).1=e then (z k)^2 else 0)
      have h1:=Real.sq_sqrt hsum
      nlinarith [sq_abs (z j),abs_nonneg (z j)]
    have heq:actualCOuterHeldA A z (e,c)-actualCOuterHeldA A 0 (e,c)=
        (Real.sqrt A.y)⁻¹*z j:=by
      unfold actualCOuterHeldA
      rw [←hi,actualHeldCoordinate_at,actualHeldCoordinate_at]
      simp [actualHeldCompletion,j]
    rw [heq,abs_mul,abs_of_nonneg hg]
    exact mul_le_mul_of_nonneg_left habs hg
  · simp only [actualCOuterHeldA,actualHeldCoordinate,dif_neg hi,sub_self,abs_zero]
    exact mul_nonneg hg (Real.sqrt_nonneg _)

/-- The deterministic actual stationary ideal relative source
shares precisely the A copied link, not an independently supplied
fine field. The original local stationary response is in the
same physical frame (tree components are zero). -/
def actualRemoteEIdealFieldJan02 (a0:Link N.val→Fin 3→ℝ):Config N.val:=
  fun e=>actualFrameExpGroup (a0 e)*A.Ubar e

theorem actualRemoteEIdealComponentJan02 (z:A.used→ℝ)(e:Link N.val)(c:Fin 3)
    (a0:Link N.val→Fin 3→ℝ)(ε δ t:ℝ)(hy:0<A.y)
    (hUsed:∀i:I,(A.w.loc i).1=e→i∈A.used)
    (hMean:|actualCOuterHeldA A 0 (e,c)-a0 e c|≤ε)
    (hNoise:actualOldOccupiedUsedNoiseRadius432 A z e≤δ*t*Real.sqrt A.y/4):
    |actualCOuterHeldA A z (e,c)-a0 e c|≤ε+δ*t/4:=by
  have hg:0≤(Real.sqrt A.y)⁻¹:=inv_nonneg.mpr (Real.sqrt_nonneg _)
  have h1:=actualRemoteENoiseShiftJan02 A z e c hy.le hUsed
  have h2:=mul_le_mul_of_nonneg_left hNoise hg
  have h3:(Real.sqrt A.y)⁻¹*(δ*t*Real.sqrt A.y/4)=δ*t/4:=by
    field_simp [ne_of_gt (Real.sqrt_pos.2 hy)] <;> ring
  rw [h3] at h2
  calc
    _=|(actualCOuterHeldA A z (e,c)-actualCOuterHeldA A 0 (e,c))+
      (actualCOuterHeldA A 0 (e,c)-a0 e c)|:=by congr 1;ring
    _≤|actualCOuterHeldA A z (e,c)-actualCOuterHeldA A 0 (e,c)|+
      |actualCOuterHeldA A 0 (e,c)-a0 e c|:=abs_add_le _ _
    _≤ε+δ*t/4:=by linarith

theorem actualRemoteEIdealL1Jan02 (z:A.used→ℝ)(e:Link N.val)
    (a0:Link N.val→Fin 3→ℝ)(ε δ t:ℝ)(hy:0<A.y)
    (hUsed:∀i:I,(A.w.loc i).1=e→i∈A.used)
    (hMean:∀c,|actualCOuterHeldA A 0 (e,c)-a0 e c|≤ε)
    (hNoise:actualOldOccupiedUsedNoiseRadius432 A z e≤δ*t*Real.sqrt A.y/4):
    (∑c:Fin 3,|actualCOuterHeldA A z (e,c)-a0 e c|)≤3*(ε+δ*t/4):=by
  have hh:=Finset.sum_le_sum (fun c (_:c∈Finset.univ)=>
    actualRemoteEIdealComponentJan02 A z e c a0 ε δ t hy hUsed (hMean c) hNoise)
  simpa [Fin.sum_univ_three] using hh

/-- A frozen link cannot occur here. On complete remote all actual
non-tree argument links have genuine active coordinates. -/
theorem actualRemoteEIdealChordJan02 (z:A.used→ℝ)(e:Link N.val)
    (a0:Link N.val→Fin 3→ℝ)(ε δ t:ℝ)(hy:0<A.y)
    (hf:A.frozen e=false)
    (hUsed:∀i:I,(A.w.loc i).1=e→i∈A.used)
    (hMean:∀c,|actualCOuterHeldA A 0 (e,c)-a0 e c|≤ε)
    (hNoise:actualOldOccupiedUsedNoiseRadius432 A z e≤δ*t*Real.sqrt A.y/4):
    chord (A.rawNative z e*(actualRemoteEIdealFieldJan02 A a0 e)⁻¹)≤3*(ε+δ*t/4):=by
  have hraw:A.rawNative z e=actualFrameExpGroup (fun c=>actualCOuterHeldA A z (e,c))*A.Ubar e:=by
    simp [ActualOrdinaryHeldPhysicalCoordinates.rawNative,actualHeldNativeField,actualCOuterHeldA,hf]
  rw [hraw,actualRemoteEIdealFieldJan02]
  calc
    _=chord (actualFrameExpGroup (fun c=>actualCOuterHeldA A z (e,c))*
         (actualFrameExpGroup (a0 e))⁻¹):=by group
    _≤∑c,|actualCOuterHeldA A z (e,c)-a0 e c|:=actualRemoteEExpChordLipschitzJan02 _ _
    _≤3*(ε+δ*t/4):=actualRemoteEIdealL1Jan02 A z e a0 ε δ t hy hUsed hMean hNoise

/-- Whole held radius is at most the l1 norm of the true vector.
The original actual stationary ideal l2 bound cchart*t/2
implies its l1 bound cchart*t, using sqrt(3)<2. -/
theorem actualRemoteEHeldRadiusL1Jan02 (z:A.used→ℝ)(e:Link N.val):
    actualOldOccupiedHeldPhysicalRadius432 A z e≤
      ∑c:Fin 3,|actualCOuterHeldA A z (e,c)|:=by
  unfold actualOldOccupiedHeldPhysicalRadius432 actualCOuterHeldA
  let a:Fin 3→ℝ:=fun c=>actualHeldCoordinate A.w A.rows (Real.sqrt A.y)⁻¹
    (actualHeldCompletion A.used z A.unused) (e,c)
  change Real.sqrt (∑c,a c^2)≤∑c,|a c|
  have hr:=Real.sqrt_nonneg (∑c,a c^2)
  have hs:=Real.sq_sqrt (Finset.sum_nonneg (fun c _=>sq_nonneg (a c)))
  simp only [Fin.sum_univ_three] at *
  nlinarith [sq_abs (a 0),sq_abs (a 1),sq_abs (a 2),abs_nonneg (a 0),
    abs_nonneg (a 1),abs_nonneg (a 2),mul_nonneg (abs_nonneg (a 0)) (abs_nonneg (a 1)),
    mul_nonneg (abs_nonneg (a 0)) (abs_nonneg (a 2)),
    mul_nonneg (abs_nonneg (a 1)) (abs_nonneg (a 2))]

theorem actualRemoteEIdealBroadJan02 (z:A.used→ℝ)(e:Link N.val)
    (a0:Link N.val→Fin 3→ℝ)(ε δ t C:ℝ)(hy:0<A.y)
    (hUsed:∀i:I,(A.w.loc i).1=e→i∈A.used)
    (hMean:∀c,|actualCOuterHeldA A 0 (e,c)-a0 e c|≤ε)
    (hNoise:actualOldOccupiedUsedNoiseRadius432 A z e≤δ*t*Real.sqrt A.y/4)
    (hA0:∑c:Fin 3,|a0 e c|≤C*t):
    actualOldOccupiedHeldPhysicalRadius432 A z e≤C*t+3*(ε+δ*t/4):=by
  have hsum:∑c:Fin 3,|actualCOuterHeldA A z (e,c)|≤
      ∑c:Fin 3,(|actualCOuterHeldA A z (e,c)-a0 e c|+|a0 e c|):=by
    apply Finset.sum_le_sum
    intro c _
    calc
      _=|(actualCOuterHeldA A z (e,c)-a0 e c)+a0 e c|:=by congr 1;ring
      _≤_:=abs_add_le _ _
  rw [Finset.sum_add_distrib] at hsum
  have hL:=actualRemoteEIdealL1Jan02 A z e a0 ε δ t hy hUsed hMean hNoise
  have hR:=actualRemoteEHeldRadiusL1Jan02 A z e
  linarith
end
end Step17Source.Occupied.Marked
