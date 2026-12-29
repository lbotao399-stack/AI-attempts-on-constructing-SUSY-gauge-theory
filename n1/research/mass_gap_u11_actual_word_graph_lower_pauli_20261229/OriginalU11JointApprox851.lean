import XuGap.OriginalU11GraphWord851

noncomputable section
open Filter Topology
namespace XuGap.NativeSchwartz
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (S:JointSpectrum H)
local notation "D" => S.resolution.smooth
local notation "p" => S.resolution.pieces.p

def OriginalU11WordApprox851 {W:Submodule ℂ D} (u:ℕ→W) (v:D):Prop :=
  ∀ m:ℕ,Tendsto (fun n=>p m ((u n).val-v)) atTop (𝓝 0)

theorem originalU11JointApprox851 {W:Submodule ℂ D}
    (hW:OriginalWordGraphDense851 S W) (v:D):
    ∃ u:ℕ→W,OriginalU11WordApprox851 S u v:=by
  have h (n:ℕ):∃ w:W,p n (w.val-v)<1/(1+(n:ℝ)):=by
    obtain ⟨u,hu⟩:=hW v n
    obtain ⟨k,hk⟩:=(hu.eventually (gt_mem_nhds (by positivity:0<1/(1+(n:ℝ))))).exists
    exact ⟨u k,hk⟩
  choose u hu using h
  refine ⟨u,fun m=>?_⟩
  have hzero:Tendsto (fun n:ℕ=>1/(1+(n:ℝ))) atTop (𝓝 0):=by
    simpa [add_comm] using tendsto_one_div_add_atTop_nhds_zero_nat
  apply squeeze_zero' (g:=fun n:ℕ=>1/(1+(n:ℝ))) (Eventually.of_forall fun _=>apply_nonneg _ _) ?_ hzero
  filter_upwards [eventually_ge_atTop m] with n hn
  exact (S.resolution.pieces.mono hn _).trans (hu n).le

theorem OriginalU11WordApprox851.add {W:Submodule ℂ D} {u v:ℕ→W} {x y:D}
    (hu:OriginalU11WordApprox851 S u x) (hv:OriginalU11WordApprox851 S v y):
    OriginalU11WordApprox851 S (fun n=>u n+v n) (x+y):=by
  intro m
  refine squeeze_zero (g:=fun n=>p m ((u n).val-x)+p m ((v n).val-y))
    (fun _=>apply_nonneg _ _) (fun n=>?_) ?_
  · change p m ((u n).val+(v n).val-(x+y))≤_
    rw [show (u n).val+(v n).val-(x+y)=((u n).val-x)+((v n).val-y) by abel]
    exact map_add_le_add _ _ _
  simpa using (hu m).add (hv m)

theorem OriginalU11WordApprox851.smul {W:Submodule ℂ D} {u:ℕ→W} {x:D}
    (hu:OriginalU11WordApprox851 S u x) (c:ℂ):
    OriginalU11WordApprox851 S (fun n=>c • u n) (c • x):=by
  intro m
  change Tendsto (fun n=>p m (c • (u n).val-c • x)) atTop (𝓝 0)
  simp_rw [←smul_sub,map_smul_eq_mul]
  simpa using (hu m).const_mul ‖c‖

theorem OriginalU11WordApprox851.constant {W:Submodule ℂ D} (w:W):
    OriginalU11WordApprox851 S (fun _:ℕ=>w) w.val:=by
  intro m
  simp

#print axioms XuGap.NativeSchwartz.originalU11JointApprox851
#print axioms XuGap.NativeSchwartz.OriginalU11WordApprox851.add
#print axioms XuGap.NativeSchwartz.OriginalU11WordApprox851.smul
#print axioms XuGap.NativeSchwartz.OriginalU11WordApprox851.constant
end XuGap.NativeSchwartz
