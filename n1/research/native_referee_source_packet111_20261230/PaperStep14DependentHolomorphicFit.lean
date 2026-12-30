import PaperStep13DependentLocalFit
import PaperStep14DependentScalarRead
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! Actual fitted curve of one dependent prepared return. This uses
only admitted local tests, not holomorphic extension of every input
array or the global reality field of the older ActualFit receiver. -/
noncomputable section
open Set Filter Topology Metric
open scoped BigOperators
namespace Paper.Step14DependentHolomorphicFit
open Paper.Step13TraceCore Paper.Step13ScalarAssembly Paper.Step13DependentLocalReturn
open Paper.Step13DependentLocalFit
variable {k:ℕ} {R:PreparedReturn k}
  [∀ s,NormedAddCommGroup (R.State s)] [∀ s,NormedSpace ℂ (R.State s)]
  [∀ s,Star (R.State s)] {c:Trial k} {rho:ℕ→ℝ} {m:ℕ→ℂ} {d:ℕ→ℝ}

structure Price where
  pos:∀ s,0<rho s
  mono:∀ i j:ℕ,i≤j → rho i≤rho j
  nonnegD:∀ j,0≤d j
  step:∀ s:Fin (k+1),∑ j∈Finset.range s.val,d j≤(rho s.val-rho 0)/4
  sum:∀ s:Fin (k+1),∑ j∈Finset.range s.val,d j/rho (j+1)≤1/400

variable (S:LocalSource R c (fun s=>rho s.val) m d) (P:Price (k:=k) (rho:=rho) (d:=d))

include S P in
theorem actual_self (δ:ℂ) (hδ:‖δ‖≤rho 0/8) :
    MapsTo (phi c δ (discrepancy R m)) (box c (fun s=>rho s.val)) (box c (fun s=>rho s.val)):=by
  have hDelta:∀ b∈box c (fun s=>rho s.val),∀ j<k,‖discrepancy R m b j‖≤d j:=by
    intro b hb j hj
    apply (correction_point S ⟨j,hj⟩ b ?_).1
    intro s _
    exact (hb s).trans_lt (by linarith [P.pos s.val])
  exact phi_self c (fun s=>rho s.val) δ (discrepancy R m) d hδ
    (fun s=>P.mono _ _ (Nat.zero_le _)) hDelta P.step

include S P in
theorem actual_lip (δ:ℂ) :
    ∀ b∈box c (fun s=>rho s.val),∀ b'∈box c (fun s=>rho s.val),
      ‖phi c δ (discrepancy R m) b-phi c δ (discrepancy R m) b'‖≤(1/400:ℝ)*‖b-b'‖:=by
  have hLip:∀ b∈box c (fun s=>rho s.val),∀ b'∈box c (fun s=>rho s.val),
      ∀ j<k,‖discrepancy R m b j-discrepancy R m b' j‖≤
        (d j/rho (j+1))*‖b-b'‖:=by
    intro b hb b' hb' j hj
    apply actual_cauchy_tail j c (fun s=>rho s.val) b' b hb' hb
      (fun v=>discrepancy R m v j) (d j) (rho (j+1)) (P.nonnegD j) (P.pos _) (fun s hs=>P.mono _ _ hs)
    · intro v hv
      exact (correction_point S ⟨j,hj⟩ v hv).1
    · intro t ht hbb
      have hsub:closedBall (t:ℂ) (rho (j+1)/‖b-b'‖)⊆
          {z:ℂ|ray b' b z∈tailBox j c (fun s=>rho s.val)}:=by
        intro z hz s hs
        have hn:0<‖b-b'‖:=norm_pos_iff.mpr (sub_ne_zero.mpr hbb)
        have hφ:‖z-(t:ℂ)‖*‖b-b'‖≤rho (j+1):=
          (le_div_iff₀ hn).mp (by simpa [mem_closedBall,dist_eq_norm] using hz)
        have he:(t:ℂ)+(z-(t:ℂ))=z:=by ring
        rw [←he]
        exact ray_tail_inside c (fun s=>rho s.val) b' b hb' hb t ht _ _
          s hφ (P.mono _ _ hs) (P.pos _)
      have hdiff:DifferentiableOn ℂ (fun z=>discrepancy R m (ray b' b z) j)
          (closedBall (t:ℂ) (rho (j+1)/‖b-b'‖)):=
        (correction_line S ⟨j,hj⟩ b' b).mono hsub
      exact ⟨hdiff.mono ball_subset_closedBall,hdiff.continuousOn.mono closure_ball_subset_closedBall⟩
  exact phi_lip c (fun s=>rho s.val) δ (discrepancy R m)
      (fun j=>d j/rho (j+1)) P.sum hLip

def iter (R:PreparedReturn k) (m:ℕ→ℂ) (c:Trial k) : ℕ→ℂ→Trial k
  | 0,_=>c
  | n+1,z=>phi c z (discrepancy R m) (iter R m c n z)

def targetDisk (rho:ℕ→ℝ):Set ℂ:=ball 0 (rho 0/8)

def solved (δ:ℂ):Trial k :=
  if h:‖δ‖≤rho 0/8 then
    Classical.choose (local_joint_fit rho S δ P.pos P.mono P.nonnegD h P.step P.sum).exists else c

theorem solved_spec (δ:ℂ) (h:‖δ‖≤rho 0/8):
    solved S P δ∈box c (fun s=>rho s.val) ∧
      phi c δ (discrepancy R m) (solved S P δ)=solved S P δ:=by
  rw [solved,dif_pos h]
  exact Classical.choose_spec (local_joint_fit rho S δ P.pos P.mono P.nonnegD h P.step P.sum).exists

include S P in
theorem iter_box (δ:ℂ) (h:‖δ‖≤rho 0/8):
    ∀ n,iter R m c n δ∈box c (fun s=>rho s.val):=by
  intro n
  induction n with
  | zero=>intro s; simpa [iter] using (P.pos s.val).le
  | succ n ih=>exact actual_self S P δ h ih

theorem uniform_error (δ:ℂ) (h:‖δ‖≤rho 0/8):
    ∀ n,‖iter R m c n δ-solved S P δ‖≤(1/400:ℝ)^n*rho k:=by
  obtain ⟨hb,hb'⟩:=solved_spec S P δ h
  intro n
  induction n with
  | zero=>
    simp only [iter,pow_zero,one_mul]
    apply (pi_norm_le_iff_of_nonneg (P.pos k).le).mpr
    intro s
    rw [Pi.sub_apply,norm_sub_rev]
    exact (hb s).trans (P.mono _ _ (Nat.le_of_lt_succ s.isLt))
  | succ n ih=>
    have he:=actual_lip S P δ (iter R m c n δ) (iter_box S P δ h n) (solved S P δ) hb
    rw [hb'] at he
    rw [iter]
    exact he.trans ((mul_le_mul_of_nonneg_left ih (by norm_num)).trans_eq (by ring))

theorem iter_uniform : TendstoUniformlyOn (iter R m c) (solved S P) atTop (targetDisk rho):=by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hpow:Tendsto (fun n:ℕ=>(1/400:ℝ)^n*rho k) atTop (𝓝 0):=by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ)≤1/400) (by norm_num : (1/400:ℝ)<1)).mul_const (rho k)
  filter_upwards [hpow.eventually (eventually_lt_nhds hε)] with n hn
  intro δ hδ
  rw [dist_eq_norm,norm_sub_rev]
  have hd:‖δ‖≤rho 0/8:=(by simpa [targetDisk,mem_ball,dist_zero_right] using hδ :
    ‖δ‖<rho 0/8).le
  exact (uniform_error S P δ hd n).trans_lt hn

include S P in
theorem iter_differentiable : ∀ n,DifferentiableOn ℂ (iter R m c n) (targetDisk rho):=by
  intro n
  induction n with
  | zero=>exact differentiableOn_const _
  | succ n ih=>
    apply differentiableOn_pi.mpr
    intro s
    change DifferentiableOn ℂ
      (fun z=>c s+z+∑ j∈Finset.range s.val,discrepancy R m (iter R m c n z) j) (targetDisk rho)
    apply DifferentiableOn.add ((differentiableOn_const (c s)).add differentiableOn_id)
    have hsum : DifferentiableOn ℂ (∑ j∈Finset.range s.val,fun z=>discrepancy R m (iter R m c n z) j) (targetDisk rho):=by
      apply DifferentiableOn.sum
      intro j hj
      have hjn:j<k:=by have e:=Finset.mem_range.mp hj; omega
      apply (correction_tracks S ⟨j,hjn⟩ isOpen_ball ?_ ?_).2.1
      · intro δ hδ a _
        have h:‖δ‖≤rho 0/8:=(by simpa [targetDisk,mem_ball,dist_zero_right] using hδ :
          ‖δ‖<rho 0/8).le
        exact (iter_box S P δ h n a).trans_lt (by linarith [P.pos a.val])
      · intro a _
        exact differentiableOn_pi.mp ih a
    have he:(∑ j∈Finset.range s.val,fun z=>discrepancy R m (iter R m c n z) j)=
        (fun z=>∑ j∈Finset.range s.val,discrepancy R m (iter R m c n z) j):=by
      funext z
      simp only [Finset.sum_apply]
    rw [←he]
    exact hsum

theorem actual_holomorphic : DifferentiableOn ℂ (solved S P) (targetDisk rho):=
  (iter_uniform S P).tendstoLocallyUniformlyOn.differentiableOn
    (Filter.Eventually.of_forall (iter_differentiable S P)) isOpen_ball

/-- Actual extensive scalar accumulated from the same local
holomorphic prepared return along the uniquely solved trial. -/
theorem extracted_fit (A:Paper.Step14DependentScalarRead.ScalarSource S) (s:Fin (k+1)):
    DifferentiableOn ℂ (fun δ=>extracted R (solved S P δ) s) (targetDisk rho):=by
  apply Paper.Step14DependentScalarRead.extracted_holomorphic A isOpen_ball (actual_holomorphic S P) _ (fun s=>P.pos s.val)
  intro δ hδ
  have hd:‖δ‖≤rho 0/8:=(by simpa [targetDisk,mem_ball,dist_zero_right] using hδ :
    ‖δ‖<rho 0/8).le
  exact (solved_spec S P δ hd).1

end Paper.Step14DependentHolomorphicFit
#print axioms Paper.Step14DependentHolomorphicFit.actual_self
#print axioms Paper.Step14DependentHolomorphicFit.actual_lip
#print axioms Paper.Step14DependentHolomorphicFit.solved_spec
#print axioms Paper.Step14DependentHolomorphicFit.uniform_error
#print axioms Paper.Step14DependentHolomorphicFit.iter_uniform
#print axioms Paper.Step14DependentHolomorphicFit.iter_differentiable
#print axioms Paper.Step14DependentHolomorphicFit.actual_holomorphic
#print axioms Paper.Step14DependentHolomorphicFit.extracted_fit
