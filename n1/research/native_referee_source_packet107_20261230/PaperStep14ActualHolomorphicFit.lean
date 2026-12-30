import PaperStep13ScalarAssembly
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! The fixed-order actual fitted family is holomorphic on its
prescribed displacement disk: same actual computed return arrays,
actual correction tail, one complex fixed point. This is the source
of the compensated vacuum normal family, not the selected real
increasing-order comparison. -/
noncomputable section
open Set Filter Topology Metric
open scoped BigOperators
namespace Paper.Step14ActualHolomorphicFit
open Paper.Step13TraceCore Paper.Step13ScalarAssembly
variable {k:ℕ}

theorem actual_self (P:ActualFit k) (δ:ℂ) (hδ:‖δ‖≤P.r 0/8) :
    MapsTo (phi P.c δ P.delta) (box P.c P.R) (box P.c P.R) := by
  have hDelta:∀ b∈box P.c P.R,∀ j<k,‖P.delta b j‖≤P.d j := by
    intro b hb j hj
    apply P.bound j hj
    intro s _
    have h:=hb s
    exact h.trans_lt (by dsimp [ActualFit.R] at *; linarith [P.pos s.val])
  exact phi_self P.c P.R δ P.delta P.d hδ
    (fun s=>P.mono 0 _ (Nat.zero_le _)) hDelta P.step

theorem actual_lip (P:ActualFit k) (δ:ℂ) :
    ∀ b∈box P.c P.R,∀ b'∈box P.c P.R,
      ‖phi P.c δ P.delta b-phi P.c δ P.delta b'‖≤(1/400:ℝ)*‖b-b'‖ := by
  have hLip:∀ b∈box P.c P.R,∀ b'∈box P.c P.R,∀ j<k,
      ‖P.delta b j-P.delta b' j‖≤(P.d j/P.r (j+1))*‖b-b'‖ := by
    intro b hb b' hb' j hj
    exact actual_cauchy_tail j P.c P.R b' b hb' hb (fun v=>P.delta v j)
      (P.d j) (P.r (j+1)) (P.nonnegD j) (P.pos _) (fun s hs=>P.mono _ _ hs)
      (P.bound j hj) (P.hol j hj b' hb' b hb)
  exact phi_lip P.c P.R δ P.delta (fun j=>P.d j/P.r (j+1)) P.sum hLip

def iter (P:ActualFit k) : ℕ→ℂ→Trial k
  | 0,_=>P.c
  | n+1,z=>phi P.c z P.delta (iter P n z)

def targetDisk (P:ActualFit k):Set ℂ:=ball 0 (P.r 0/8)

def solved (P:ActualFit k) (δ:ℂ):Trial k :=
  if h:‖δ‖≤P.r 0/8 then Classical.choose (actual_joint_fit P δ h).exists else P.c

theorem solved_spec (P:ActualFit k) (δ:ℂ) (h:‖δ‖≤P.r 0/8) :
    solved P δ∈box P.c P.R ∧ phi P.c δ P.delta (solved P δ)=solved P δ := by
  rw [solved,dif_pos h]
  exact Classical.choose_spec (actual_joint_fit P δ h).exists

theorem iter_box (P:ActualFit k) (δ:ℂ) (h:‖δ‖≤P.r 0/8) :
    ∀ n,iter P n δ∈box P.c P.R := by
  intro n
  induction n with
  | zero=>intro s; simpa [iter,ActualFit.R] using (P.pos s.val).le
  | succ n ih=>exact actual_self P δ h ih

theorem uniform_error (P:ActualFit k) (δ:ℂ) (h:‖δ‖≤P.r 0/8) :
    ∀ n,‖iter P n δ-solved P δ‖≤(1/400:ℝ)^n*P.r k := by
  obtain ⟨hb,hb'⟩:=solved_spec P δ h
  intro n
  induction n with
  | zero=>
    simp only [iter,pow_zero,one_mul]
    apply (pi_norm_le_iff_of_nonneg (P.pos k).le).mpr
    intro s
    rw [Pi.sub_apply,norm_sub_rev]
    exact (hb s).trans (P.mono _ _ (Nat.le_of_lt_succ s.isLt))
  | succ n ih=>
    have he := actual_lip P δ (iter P n δ) (iter_box P δ h n) (solved P δ) hb
    rw [hb'] at he
    rw [iter]
    exact he.trans ((mul_le_mul_of_nonneg_left ih (by norm_num)).trans_eq (by ring))

theorem iter_uniform (P:ActualFit k) :
    TendstoUniformlyOn (iter P) (solved P) atTop (targetDisk P) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hpow:Tendsto (fun n:ℕ=>(1/400:ℝ)^n*P.r k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ)≤1/400) (by norm_num : (1/400:ℝ)<1)).mul_const (P.r k)
  filter_upwards [hpow.eventually (eventually_lt_nhds hε)] with n hn
  intro δ hδ
  rw [dist_eq_norm,norm_sub_rev]
  have hd:‖δ‖≤P.r 0/8:=(by simpa [targetDisk,mem_ball,dist_zero_right] using hδ :
    ‖δ‖<P.r 0/8).le
  exact (uniform_error P δ hd n).trans_lt hn

theorem iter_differentiable (P:ActualFit k)
    (hΔ:∀ j<k,DifferentiableOn ℂ (fun b=>P.delta b j) (tailBox j P.c P.R)) :
    ∀ n,DifferentiableOn ℂ (iter P n) (targetDisk P) := by
  intro n
  induction n with
  | zero=>exact differentiableOn_const _
  | succ n ih=>
    apply differentiableOn_pi.mpr
    intro s
    change DifferentiableOn ℂ
      (fun z=>P.c s+z+∑ j∈Finset.range s.val,P.delta (iter P n z) j) (targetDisk P)
    apply DifferentiableOn.add ((differentiableOn_const (P.c s)).add differentiableOn_id)
    have hsum : DifferentiableOn ℂ (∑ j∈Finset.range s.val,fun z=>P.delta (iter P n z) j) (targetDisk P) := by
      apply DifferentiableOn.sum
      intro j hj
      have hjn:j<k:=by have e:=Finset.mem_range.mp hj; omega
      apply (hΔ j hjn).comp ih
      intro δ hδ a _
      have h : ‖δ‖≤P.r 0/8 := (by simpa [targetDisk,mem_ball,dist_zero_right] using hδ :
        ‖δ‖<P.r 0/8).le
      have hb:=iter_box P δ h n a
      exact hb.trans_lt (by dsimp [ActualFit.R] at *; linarith [P.pos a.val])
    have he : (∑ j∈Finset.range s.val,fun z=>P.delta (iter P n z) j)=
        (fun z=>∑ j∈Finset.range s.val,P.delta (iter P n z) j) := by
      funext z
      simp only [Finset.sum_apply]
    rw [←he]
    exact hsum

theorem actual_holomorphic (P:ActualFit k)
    (hΔ:∀ j<k,DifferentiableOn ℂ (fun b=>P.delta b j) (tailBox j P.c P.R)) :
    DifferentiableOn ℂ (solved P) (targetDisk P) :=
  (iter_uniform P).tendstoLocallyUniformlyOn.differentiableOn
    (Filter.Eventually.of_forall (iter_differentiable P hΔ)) isOpen_ball

/-- Compensation is HOLomorphic for the actual undivided raw
vacuum: do not divide by the vacuum on the complex disk. The actual
complexified raw source and scalar have their declared holomorphic
input suppliers on an enlarged admissible trial domain. -/
def compensated (P:ActualFit k) (Raw u : Trial k→ℂ) (δ:ℂ):ℂ :=
  Complex.exp (-u (solved P δ))*Raw (solved P δ)

theorem compensated_holomorphic (P:ActualFit k)
    (hΔ:∀ j<k,DifferentiableOn ℂ (fun b=>P.delta b j) (tailBox j P.c P.R))
    (Raw u : Trial k→ℂ) (S : Set (Trial k))
    (hRaw:DifferentiableOn ℂ Raw S) (hu:DifferentiableOn ℂ u S)
    (hbox:box P.c P.R⊆S) :
    DifferentiableOn ℂ (compensated P Raw u) (targetDisk P) := by
  have hs:=actual_holomorphic P hΔ
  have hmap:MapsTo (solved P) (targetDisk P) S := by
    intro δ hδ
    have hd:‖δ‖≤P.r 0/8:=(by simpa [targetDisk,mem_ball,dist_zero_right] using hδ :
      ‖δ‖<P.r 0/8).le
    exact hbox (solved_spec P δ hd).1
  have h1:=hu.comp hs hmap
  have h2:=hRaw.comp hs hmap
  exact (Complex.differentiable_exp.differentiableOn.comp h1.neg
    (by intro z hz; exact mem_univ _)).mul h2

end Paper.Step14ActualHolomorphicFit

#print axioms Paper.Step14ActualHolomorphicFit.solved_spec
#print axioms Paper.Step14ActualHolomorphicFit.uniform_error
#print axioms Paper.Step14ActualHolomorphicFit.iter_uniform
#print axioms Paper.Step14ActualHolomorphicFit.actual_holomorphic
#print axioms Paper.Step14ActualHolomorphicFit.compensated_holomorphic
