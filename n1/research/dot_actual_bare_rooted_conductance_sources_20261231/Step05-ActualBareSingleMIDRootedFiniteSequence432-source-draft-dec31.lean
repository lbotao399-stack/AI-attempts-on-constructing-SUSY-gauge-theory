import Step05ActualBareStruckPrefixSuffixRoot432
import Mathlib.Tactic

/-! Full positive actual struck sequence sum is paid by its TRUE
source/target anchors. Prefix and suffix are finite weighted kernel
products on the real SpinSite roster; actual one-link strict support
forces zero unless one of the two anchors is in the real ball.
No use of final signed W or projection cancellation. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualNativeFaceSelectorBall851
open Matrix YM.CF
open scoped Matrix Matrix.Norms.L2Operator BigOperators
variable {N:ℕ+}

def actualBareStruckAllSequencePrice432 (P D Q:ActualBarePositiveKernel432 N):ℝ:=
  ∑x:SpinSite N,∑y:SpinSite N,(∑i:SpinSite N,P i x)*D x y*(∑j:SpinSite N,Q y j)

theorem actualBareStruckAllSequenceLeAnchor432
    (P D Q:ActualBarePositiveKernel432 N)(p d q:ℝ)
    (hP:actualBarePositiveKernelBound432 P p)
    (hD:actualBarePositiveKernelBound432 D d)
    (hQ:actualBarePositiveKernelBound432 Q q)
    (S:Finset (SpinSite N))
    (hSupport:∀x y,x∉S→y∉S→D x y=0):
    actualBareStruckAllSequencePrice432 P D Q≤actualBareStruckAnchorPrice432 P D Q S:=by
  classical
  let term:=fun x y:SpinSite N=>(∑i,P i x)*D x y*(∑j,Q y j)
  have h0:∀x y,0≤term x y:=by
    intro x y
    exact mul_nonneg (mul_nonneg (Finset.sum_nonneg (fun _ _=>hP.2.1 _ _)) (hD.2.1 x y))
      (Finset.sum_nonneg (fun _ _=>hQ.2.1 _ _))
  have hterm:∀x y,term x y≤(if x∈S then term x y else 0)+(if y∈S then term x y else 0):=by
    intro x y
    by_cases hx:x∈S <;> by_cases hy:y∈S <;> simp [hx,hy,term,hSupport,h0]
  unfold actualBareStruckAllSequencePrice432 actualBareStruckAnchorPrice432
  calc
    _≤∑x:SpinSite N,∑y:SpinSite N,
      (if x∈S then term x y else 0)+(if y∈S then term x y else 0):=
      Finset.sum_le_sum fun x _=>Finset.sum_le_sum fun y _=>hterm x y
    _=(∑x∈S,∑y:SpinSite N,term x y)+(∑y∈S,∑x:SpinSite N,term x y):=by
      simp_rw [Finset.sum_add_distrib]
      have hl:(∑x:SpinSite N,∑y:SpinSite N,if x∈S then term x y else 0)=
        ∑x∈S,∑y:SpinSite N,term x y:=by
        calc
          _=∑x:SpinSite N,if x∈S then (∑y:SpinSite N,term x y) else 0:=by
            apply Finset.sum_congr rfl;intro x _;split <;> simp_all
          _=_:=by rw [Finset.sum_ite_mem];simp
      have hr:(∑x:SpinSite N,∑y:SpinSite N,if y∈S then term x y else 0)=
        ∑y∈S,∑x:SpinSite N,term x y:=by
        rw [Finset.sum_comm]
        calc
          _=∑y:SpinSite N,if y∈S then (∑x:SpinSite N,term x y) else 0:=by
            apply Finset.sum_congr rfl;intro y _;split <;> simp_all
          _=_:=by rw [Finset.sum_ite_mem];simp
      rw [hl,hr]
    _=_:=by
      rw [←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      unfold term
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_mul]
      rw [mul_comm (∑j:SpinSite N,Q x j),Finset.sum_mul]

def actualBareSingleMIDStruckKernel432
    (A:Paper.GaugeField N→Paper.FieldOp N)(rad:ℕ)(V:Paper.GaugeField N)
    (e:ActualMidStoredLink432 N)(g:Paper.SU2)(stride:ℕ)(a:ℝ):ActualBarePositiveKernel432 N:=
  fun i j=>actualBareHullWeight432 rad stride a*
    ‖actualBareEncoderSpinBlock432 (A (actualNumericalSingleMIDReplace432 V e g)) i j-
      actualBareEncoderSpinBlock432 (A V) i j‖

theorem actualBareSingleMIDStruckKernelBound432
    (A:Paper.GaugeField N→Paper.FieldOp N)(rad:ℕ)(hStrict:YM.CF.Lat.Strict A rad)
    (V:Paper.GaugeField N)(e:ActualMidStoredLink432 N)(g:Paper.SU2)
    (C:ℝ)(hC:0≤C)
    (hentry:∀p q:Paper.Component N,
      ‖A (actualNumericalSingleMIDReplace432 V e g) p q-A V p q‖≤C*actualAdjointConductance432 g (V e))
    (stride:ℕ)(a:ℝ):
    actualBarePositiveKernelBound432 (actualBareSingleMIDStruckKernel432 A rad V e g stride a)
      (actualBareHullWeight432 rad stride a*(12*((2*rad+1:ℕ):ℝ)^4*C*actualAdjointConductance432 g (V e))) :=by
  obtain ⟨hr,hc⟩:=actualBareEncoderSingleMIDStrictDeltaRows432 A rad hStrict V e g C hC hentry stride a
  refine ⟨by unfold actualBareHullWeight432 actualAdjointConductance432;positivity,?_,hr,hc⟩
  intro i j
  unfold actualBareSingleMIDStruckKernel432 actualBareHullWeight432
  positivity

theorem actualBareSingleMIDStruckKernelSupport432
    (A:Paper.GaugeField N→Paper.FieldOp N)(rad:ℕ)(hStrict:YM.CF.Lat.Strict A rad)
    (V:Paper.GaugeField N)(e:ActualMidStoredLink432 N)(g:Paper.SU2)(stride:ℕ)(a:ℝ)
    (i j:SpinSite N)(hi:i∉actualBareMIDStruckAnchorSet432 e rad)
    (hj:j∉actualBareMIDStruckAnchorSet432 e rad):
    actualBareSingleMIDStruckKernel432 A rad V e g stride a i j=0:=by
  unfold actualBareSingleMIDStruckKernel432
  have he:actualBareEncoderSpinBlock432 (A (actualNumericalSingleMIDReplace432 V e g)) i j-
      actualBareEncoderSpinBlock432 (A V) i j=0:=by
    by_contra hn
    rcases actualBareEncoderSingleMIDStruckAnchor432 A rad hStrict V e g i j hn with h|h
    · apply hi
      unfold actualBareMIDStruckAnchorSet432
      exact Finset.mem_product.mpr ⟨h,Finset.mem_univ _⟩
    · apply hj
      unfold actualBareMIDStruckAnchorSet432
      exact Finset.mem_product.mpr ⟨h,Finset.mem_univ _⟩
  rw [he,norm_zero,mul_zero]

theorem actualBareSingleMIDRootedFiniteSequenceBound432
    (A:Paper.GaugeField N→Paper.FieldOp N)(rad:ℕ)(hStrict:YM.CF.Lat.Strict A rad)
    (V:Paper.GaugeField N)(e:ActualMidStoredLink432 N)(g:Paper.SU2)
    (C:ℝ)(hC:0≤C)
    (hentry:∀p q:Paper.Component N,
      ‖A (actualNumericalSingleMIDReplace432 V e g) p q-A V p q‖≤C*actualAdjointConductance432 g (V e))
    (stride:ℕ)(a:ℝ)(l r:List (ActualBarePositiveKernel432 N×ℝ))
    (hl:∀p∈l,actualBarePositiveKernelBound432 p.1 p.2)
    (hr:∀p∈r,actualBarePositiveKernelBound432 p.1 p.2):
    let d:=actualBareHullWeight432 rad stride a*(12*((2*rad+1:ℕ):ℝ)^4*C*actualAdjointConductance432 g (V e))
    actualBareStruckAllSequencePrice432 (actualBarePositiveRoute432 (l.map Prod.fst))
      (actualBareSingleMIDStruckKernel432 A rad V e g stride a)
      (actualBarePositiveRoute432 (r.map Prod.fst))≤
        8*((2*rad+5:ℕ):ℝ)^4*(l.map Prod.snd).prod*d*(r.map Prod.snd).prod:=by
  intro d
  have hP:=actualBarePositiveRouteBound432 l hl
  have hQ:=actualBarePositiveRouteBound432 r hr
  have hD:=actualBareSingleMIDStruckKernelBound432 A rad hStrict V e g C hC hentry stride a
  exact (actualBareStruckAllSequenceLeAnchor432 _ _ _ _ _ _
    hP hD hQ (actualBareMIDStruckAnchorSet432 e rad)
    (actualBareSingleMIDStruckKernelSupport432 A rad hStrict V e g stride a)).trans
    (actualBareStruckRootFiniteBound432 l r _ d hl hr hD e rad)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualBareSingleMIDRootedFiniteSequenceBound432
