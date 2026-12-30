import PaperStep13TraceCore
import PaperStep13ConjugateFit
import PaperStep13TopCauchy
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Abel

/-! Exact original finite simultaneous scalar fit (4)-(6), connected
to the deterministic actual prepared physical return and its true
tail correction, not an independently imposed recursion. -/
noncomputable section
namespace Paper.Step13ScalarAssembly
open Set Function Metric
open scoped BigOperators NNReal
open Paper.Step13TraceCore
abbrev box {k:ℕ} (c:Trial k) (r:Fin (k+1)→ℝ) : Set (Trial k) := Paper.Step13ConjugateFit.box c r

theorem box_closed {N:ℕ} (c:Trial N) (r:Fin (N+1)→ℝ):IsClosed (box c r) := by
  change IsClosed {b:Trial N|∀ s,‖b s-c s‖≤r s}
  have h : {b:Trial N|∀ s,‖b s-c s‖≤r s}=⋂ s:Fin (N+1),{b:Trial N|‖b s-c s‖≤r s} := by ext; simp
  rw [h]
  exact isClosed_iInter (fun s=>isClosed_le ((continuous_apply s).sub continuous_const |>.norm) continuous_const)

theorem phi_self {N:ℕ} (c:Trial N) (r:Fin (N+1)→ℝ) (δ:ℂ) (Δ:Trial N→ℕ→ℂ)
    (d:ℕ→ℝ) (hδ:‖δ‖≤r 0/8) (hr:∀ s,r 0≤r s)
    (hΔ:∀ b∈box c r,∀ j<N,‖Δ b j‖≤d j)
    (hd:∀ s:Fin (N+1),∑ j∈Finset.range s.val,d j≤(r s-r 0)/4) :
    MapsTo (phi c δ Δ) (box c r) (box c r) := by
  intro b hb s
  have hbound : ‖∑ j∈Finset.range s.val,Δ b j‖≤(r s-r 0)/4 :=
    (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun j hj=>hΔ b hb j (by
      have e:=Finset.mem_range.mp hj; omega))).trans (hd s))
  have he : phi c δ Δ b s-c s=δ+∑ j∈Finset.range s.val,Δ b j := by unfold phi; abel
  rw [he]
  exact (norm_add_le _ _).trans (by linarith [hr s,norm_nonneg δ])

theorem phi_lip {N:ℕ} (c:Trial N) (r:Fin (N+1)→ℝ) (δ:ℂ) (Δ:Trial N→ℕ→ℂ)
    (w:ℕ→ℝ) (hw:∀ s:Fin (N+1),∑ j∈Finset.range s.val,w j≤1/400)
    (hLip:∀ b∈box c r,∀ b'∈box c r,∀ j<N,‖Δ b j-Δ b' j‖≤w j*‖b-b'‖) :
    ∀ b∈box c r,∀ b'∈box c r,‖phi c δ Δ b-phi c δ Δ b'‖≤(1/400:ℝ)*‖b-b'‖ := by
  intro b hb b' hb'
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro s
  have he : (phi c δ Δ b-phi c δ Δ b') s=∑ j∈Finset.range s.val,(Δ b j-Δ b' j) := by
    simp [phi,Finset.sum_sub_distrib]
  rw [he]
  calc
    _≤∑ j∈Finset.range s.val,‖Δ b j-Δ b' j‖:=norm_sum_le _ _
    _≤∑ j∈Finset.range s.val,w j*‖b-b'‖:=Finset.sum_le_sum (fun j hj=>hLip b hb b' hb' j (by have e:=Finset.mem_range.mp hj; omega))
    _≤_:=(by rw [←Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (hw s) (norm_nonneg _))

theorem fixed_fit {N:ℕ} (c:Trial N) (r:Fin (N+1)→ℝ) (δ:ℂ) (Δ:Trial N→ℕ→ℂ)
    (hr:∀ s,0≤r s)
    (hself:MapsTo (phi c δ Δ) (box c r) (box c r))
    (hlip:∀ b∈box c r,∀ b'∈box c r,‖phi c δ Δ b-phi c δ Δ b'‖≤(1/400:ℝ)*‖b-b'‖) :
    ∃! b, b∈box c r ∧ phi c δ Δ b=b := by
  let S:=box c r
  have hcl:IsClosed S:=box_closed c r
  letI : CompleteSpace S:=hcl.completeSpace_coe
  have hc:c∈S:=by intro s; simpa using hr s
  letI : Nonempty S:=⟨⟨c,hc⟩⟩
  let f:S→S := fun b=>⟨phi c δ Δ b,hself b.property⟩
  have hcon:ContractingWith (1/400:ℝ≥0) f := by
    refine ⟨by exact_mod_cast (show (1/400:ℝ)<1 by norm_num),LipschitzWith.of_dist_le_mul ?_⟩
    intro b b'
    change dist (phi c δ Δ b.val) (phi c δ Δ b'.val)≤_ * dist b.val b'.val
    rw [dist_eq_norm,dist_eq_norm]
    norm_num
    exact hlip b.val b.property b'.val b'.property
  let p:=ContractingWith.fixedPoint f hcon
  have hf: f p=p := hcon.fixedPoint_isFixedPt.eq
  refine ⟨p.val,⟨p.property,congrArg Subtype.val hf⟩,?_⟩
  intro b hb
  have hb' : IsFixedPt f (⟨b,hb.1⟩:S):=Subtype.ext hb.2
  exact congrArg Subtype.val (hcon.fixedPoint_unique hb')

def ray {N:ℕ} (b b':Trial N) (z:ℂ):Trial N := b+z • (b'-b)

theorem segment_box {N:ℕ} (c:Trial N) (r:Fin (N+1)→ℝ)
    (b b':Trial N) (hb:b∈box c r) (hb':b'∈box c r)
    (t:ℝ) (ht:t∈Icc (0:ℝ) 1) :
    ray b b' (t:ℂ)∈box c r := by
  intro s
  have he:ray b b' (t:ℂ) s-c s=((1-t:ℝ):ℂ)*(b s-c s)+(t:ℂ)*(b' s-c s) := by
    simp [ray,Complex.ofReal_sub]; ring
  rw [he]
  have h0:0≤1-t:=sub_nonneg.mpr ht.2
  calc
    _≤‖((1-t:ℝ):ℂ)*(b s-c s)‖+‖(t:ℂ)*(b' s-c s)‖:=norm_add_le _ _
    _=(1-t)*‖b s-c s‖+t*‖b' s-c s‖:=by simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h0,abs_of_nonneg ht.1]
    _≤_:=by nlinarith [mul_le_mul_of_nonneg_left (hb s) h0,mul_le_mul_of_nonneg_left (hb' s) ht.1]

theorem ray_tail_inside {N:ℕ} (c:Trial N) (r:Fin (N+1)→ℝ)
    (b b':Trial N) (hb:b∈box c r) (hb':b'∈box c r)
    (t:ℝ) (ht:t∈Icc (0:ℝ) 1) (φ:ℂ) (R:ℝ) (s:Fin (N+1))
    (hφ:‖φ‖*‖b'-b‖≤R) (hR:R≤r s) (hr:0<r s) :
    ‖ray b b' ((t:ℂ)+φ) s-c s‖<3*r s := by
  have hseg:=segment_box c r b b' hb hb' t ht s
  have he : ray b b' ((t:ℂ)+φ) s-c s=ray b b' (t:ℂ) s-c s+φ*(b' s-b s) := by
    simp [ray]; ring
  rw [he]
  have hprod : ‖φ*(b' s-b s)‖≤R := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (norm_le_pi_norm (b'-b) s) (norm_nonneg _)).trans hφ
  exact (norm_add_le _ _).trans_lt (by linarith)

def tailBox {N:ℕ} (j:ℕ) (c:Trial N) (r:Fin (N+1)→ℝ):Set (Trial N):=
  {b|∀ s:Fin (N+1),j<s.val→‖b s-c s‖<3*r s}

theorem actual_cauchy_tail {N:ℕ} (j:ℕ) (c:Trial N) (r:Fin (N+1)→ℝ)
    (b b':Trial N) (hb:b∈box c r) (hb':b'∈box c r)
    (Δ:Trial N→ℂ) (d R:ℝ) (_hd:0≤d) (hR:0<R)
    (hr:∀ s:Fin (N+1),j<s.val→R≤r s)
    (hΔ:∀ v∈tailBox j c r,‖Δ v‖≤d)
    (hDiff:∀ t:ℝ,t∈Icc (0:ℝ) 1→b'≠b→
      DiffContOnCl ℂ (fun z=>Δ (ray b b' z)) (ball (t:ℂ) (R/‖b'-b‖))) :
    ‖Δ b'-Δ b‖≤(d/R)*‖b'-b‖ := by
  by_cases hbb:b'=b
  · simp [hbb]
  let r' := R/‖b'-b‖
  have hn:0<‖b'-b‖:=norm_pos_iff.mpr (sub_ne_zero.mpr hbb)
  have hr':0<r':=div_pos hR hn
  let f:ℂ→ℂ:=fun z=>Δ (ray b b' z)
  have hbound (t:ℝ) (ht:t∈Icc (0:ℝ) 1) (z:ℂ) (hz:z∈sphere (t:ℂ) r') : ‖f z‖≤d := by
    apply hΔ
    intro s hs
    have he : (t:ℂ)+(z-(t:ℂ))=z := by ring
    rw [←he]
    have hzn : ‖z-(t:ℂ)‖=r' := by simpa [Metric.mem_sphere,dist_eq_norm] using hz
    apply ray_tail_inside c r b b' hb hb' t ht _ R s _ (hr s hs) (hR.trans_le (hr s hs))
    rw [hzn]
    exact (div_mul_cancel₀ _ hn.ne').le
  have h := Paper.Step13TopInverse.line_deriv_bound f r' d hr' (fun t ht=>hDiff t ht hbb) hbound
  have e1:ray b b' 1=b':=by unfold ray; simp
  have e0:ray b b' 0=b:=by unfold ray; simp
  change ‖Δ (ray b b' 1)-Δ (ray b b' 0)‖≤d/r' at h
  rw [e1,e0] at h
  exact h.trans_eq (by unfold r'; rw [div_div_eq_mul_div,mul_div_right_comm])

/-- Complete physical trial inputs have their OWN holomorphic tail
correction; exact budget (5) and the original larger box give one
unique jointly fitted trajectory. The actual prepared source and
analytic bounds are premises, not inferred from the fit. -/
structure ActualFit (k : ℕ) where
  returnMap : PreparedReturn k
  x : ℂ
  m : ℕ→ℂ
  r : ℕ→ℝ
  d : ℕ→ℝ
  pos : ∀ s,0<r s
  mono : ∀ i j:ℕ, i≤j → r i≤r j
  nonnegD : ∀ j,0≤d j
  step : ∀ s:Fin (k+1),∑ j∈Finset.range s.val,d j≤(r s-r 0)/4
  sum : ∀ s:Fin (k+1),∑ j∈Finset.range s.val,d j/r (j+1)≤1/400
  bound : ∀ j<k,∀ v∈tailBox j (fun s=>centers x m s.val) (fun s=>r s.val),
    ‖discrepancy returnMap m v j‖≤d j
  hol : ∀ j<k,∀ b∈box (fun s=>centers x m s.val) (fun s=>r s.val),
    ∀ b'∈box (fun s=>centers x m s.val) (fun s=>r s.val),∀ t:ℝ,t∈Icc (0:ℝ) 1→b'≠b→
    DiffContOnCl ℂ (fun z=>discrepancy returnMap m (ray b b' z) j)
      (ball (t:ℂ) (r (j+1)/‖b'-b‖))
  realCenters : Paper.Step13ConjugateFit.conjugate
    (fun s=>centers x m s.val : Trial k)=(fun s=>centers x m s.val)
  realDelta : ∀ b j, discrepancy returnMap m (Paper.Step13ConjugateFit.conjugate b) j=
    star (discrepancy returnMap m b j)
  margin : ∀ s:Fin (k+1),r s.val<(centers x m s.val).re

def ActualFit.c {k:ℕ} (P:ActualFit k) : Trial k := fun s=>centers P.x P.m s.val
def ActualFit.R {k:ℕ} (P:ActualFit k) : Fin (k+1)→ℝ := fun s=>P.r s.val
def ActualFit.delta {k:ℕ} (P:ActualFit k) := discrepancy P.returnMap P.m

theorem actual_joint_fit {k:ℕ} (P:ActualFit k) (δ:ℂ) (hδ:‖δ‖≤P.r 0/8) :
    ∃! b,b∈box P.c P.R ∧ phi P.c δ P.delta b=b := by
  have hDelta:∀ b∈box P.c P.R,∀ j<k,‖P.delta b j‖≤P.d j := by
    intro b hb j hj
    apply P.bound j hj
    intro s _
    have h:=hb s
    exact h.trans_lt (by dsimp [ActualFit.R] at *; linarith [P.pos s.val])
  have hLip:∀ b∈box P.c P.R,∀ b'∈box P.c P.R,∀ j<k,
      ‖P.delta b j-P.delta b' j‖≤(P.d j/P.r (j+1))*‖b-b'‖ := by
    intro b hb b' hb' j hj
    exact actual_cauchy_tail j P.c P.R b' b hb' hb (fun v=>P.delta v j) (P.d j) (P.r (j+1))
      (P.nonnegD j) (P.pos _) (fun s hs=>P.mono _ _ hs)
      (P.bound j hj) (P.hol j hj b' hb' b hb)
  exact fixed_fit P.c P.R δ P.delta (fun s=>(P.pos _).le)
    (phi_self P.c P.R δ P.delta P.d hδ (fun s=>P.mono 0 _ (Nat.zero_le _)) hDelta P.step)
    (phi_lip P.c P.R δ P.delta (fun j=>P.d j/P.r (j+1)) P.sum hLip)

/-- This is one actual consecutive real positive trajectory; every
returned coupling agrees with next input and terminal target is exact.
No reselected microscopic bare coefficient for the individual steps. -/
theorem actual_consecutive_real_fit {k:ℕ} (P:ActualFit k)
    (δ:ℂ) (hδ:‖δ‖≤P.r 0/8) (hreal:star δ=δ) :
    ∃ b,b∈box P.c P.R ∧ phi P.c δ P.delta b=b ∧
      (∀ s,(b s).im=0 ∧ 0<(b s).re) ∧
      b 0=P.x+δ ∧
      (∀ j:Fin k,(P.returnMap.step j (b j.succ)
        (arrays P.returnMap b j.succ)).1=b j.castSucc) := by
  obtain ⟨b,hb,hu⟩ := actual_joint_fit P δ hδ
  have hrealb:=Paper.Step13ConjugateFit.unique_fit_real P.c b P.R δ P.delta
    P.realCenters hreal P.realDelta hb.1 hb.2 (fun v hv hf=>hu v ⟨hv,hf⟩)
  have he:=congrFun hb.2 0
  have h0:b 0=P.x+δ:=by simpa [phi,ActualFit.c,centers] using he.symm
  exact ⟨b,hb.1,hb.2,fun s=>⟨hrealb s,
    Paper.Step13ConjugateFit.positive_fit_level P.c b P.R hb.1 s (P.margin s)⟩,
    h0,fun j=>actual_output_matches P.returnMap P.x P.m δ b hb.2 j⟩

end Paper.Step13ScalarAssembly
#print axioms Paper.Step13ScalarAssembly.actual_cauchy_tail
#print axioms Paper.Step13ScalarAssembly.actual_joint_fit
#print axioms Paper.Step13ScalarAssembly.actual_consecutive_real_fit
