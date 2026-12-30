import PaperStep14DependentHolomorphicFit
import PaperStep14UndividedAnalyticSource
import PaperStep13DependentPhysicalFit

/-! Bind the actual uniquely solved dependent trial to the physically
admitted real finite marked source. Its same undivided normalization
continues across the fixed-order complex displacement disk. -/
noncomputable section
open Set Metric
namespace Paper.Step14ActualFittedSource
open Paper.Step13TraceCore Paper.Step13ScalarAssembly Paper.Step13DependentLocalReturn
open Paper.Step13DependentLocalFit Paper.Step13DependentPhysicalFit
open Paper.Step14DependentHolomorphicFit
open Paper.Step14UndividedAnalyticSource
variable {k:ℕ} {R:PreparedReturn k}
  [∀ s,NormedAddCommGroup (R.State s)] [∀ s,NormedSpace ℂ (R.State s)]
  [∀ s,Star (R.State s)] {rho:ℕ→ℝ} {m:ℕ→ℂ} {d:ℕ→ℝ} {x:ℂ}
  (S:LocalSource R (fun s=>centers x m s.val) (fun s=>rho s.val) m d)
  (P:Price (k:=k) (rho:=rho) (d:=d))

theorem solved_real (δ:ℝ) (h:‖(δ:ℂ)‖≤rho 0/8):
    ∀ s,(solved S P (δ:ℂ) s).im=0:=by
  let b:=solved S P (δ:ℂ)
  have hb: b∈box (fun s=>centers x m s.val) (fun s=>rho s.val) ∧
      phi (fun s=>centers x m s.val) (δ:ℂ) (discrepancy R m) b=b:=
    solved_spec S P (δ:ℂ) h
  have hc:Paper.Step13ConjugateFit.conjugate b∈box (fun s=>centers x m s.val) (fun s=>rho s.val):=
    Paper.Step13ConjugateFit.conjugate_box _ _ _ S.realCenter hb.1
  have hδ:star (δ:ℂ)=(δ:ℂ):=by simp
  have hfixed:phi (fun s=>centers x m s.val) (δ:ℂ) (discrepancy R m)
      (Paper.Step13ConjugateFit.conjugate b)=Paper.Step13ConjugateFit.conjugate b:=by
    rw [phi_real_on_box S (δ:ℂ) P.pos hδ b hb.1,hb.2]
  obtain ⟨a,ha,hu⟩:=local_joint_fit rho S (δ:ℂ) P.pos P.mono P.nonnegD h P.step P.sum
  have he:Paper.Step13ConjugateFit.conjugate b=b:=
    (hu _ ⟨hc,hfixed⟩).trans (hu _ hb).symm
  intro s
  have hs:=congrArg Complex.im (congrFun he s)
  change -(b s).im=(b s).im at hs
  change (b s).im=0
  linarith

theorem actual_real_fit_read {W:Type} (A:ActualRead R W) (δ:ℝ)
    (h:‖(δ:ℂ)‖≤rho 0/8) (hadmit:A.admitted (solved S P (δ:ℂ))) (F:W) (s:Fin (k+1)):
    A.raw (solved S P (δ:ℂ) (Fin.last k)) F =
      Complex.exp (extracted R (solved S P (δ:ℂ)) s) *
        A.read s (solved S P (δ:ℂ) s) (arrays R (solved S P (δ:ℂ)) s) F:=
  actual_read_history R A x m (δ:ℂ) (solved S P (δ:ℂ)) (solved_spec S P (δ:ℂ) h).2
    (solved_real S P δ h) hadmit F s

/-- Fixed-order actual raw word source and actual terminal marked
read, along the same uniquely fitted trial. The admitted real
identity suffices, with actual marked-source holomorphy on that same
disk, for the undivided complex continuation. No nonzero physical
vacuum outside the selected real regime is assumed. -/
theorem actual_complex_fit_read {W:Type} (A:ActualRead R W)
    (L:Paper.Step14DependentScalarRead.ScalarSource S) (F:W) (s:Fin (k+1))
    (hadmit:∀ δ:ℝ,0<δ → δ<rho 0/8 → A.admitted (solved S P (δ:ℂ)))
    (hraw:DifferentiableOn ℂ (fun δ=>A.raw (solved S P δ (Fin.last k)) F) (targetDisk rho))
    (hread:DifferentiableOn ℂ
      (fun δ=>A.read s (solved S P δ s) (arrays R (solved S P δ) s) F) (targetDisk rho)):
    EqOn (fun δ=>Complex.exp (-extracted R (solved S P δ) s) *
        A.raw (solved S P δ (Fin.last k)) F)
      (fun δ=>A.read s (solved S P δ s) (arrays R (solved S P δ) s) F) (targetDisk rho):=by
  apply undivided_compensated_identity (rho 0/8) (by positivity [P.pos 0]) hraw
    (extracted_fit S P L s) hread
  intro δ hd hd'
  have h:‖(δ:ℂ)‖≤rho 0/8:=by simpa [Complex.norm_real,abs_of_pos hd] using hd'.le
  exact actual_real_fit_read S P A δ h (hadmit δ hd hd') F s

end Paper.Step14ActualFittedSource
#print axioms Paper.Step14ActualFittedSource.solved_real
#print axioms Paper.Step14ActualFittedSource.actual_real_fit_read
#print axioms Paper.Step14ActualFittedSource.actual_complex_fit_read
