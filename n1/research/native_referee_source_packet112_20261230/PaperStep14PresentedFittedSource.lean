import PaperStep14ActualFittedSource
import PaperStep13PhysicalLabelPresentation

/-! The actual undivided marked read also uses completed physical
labels rather than an independently declared holomorphic source.
The same fitted trial reaches both the raw and terminal domains. -/
noncomputable section
open Set Metric
namespace Paper.Step14PresentedFittedSource
open Paper.Step13TraceCore Paper.Step13ScalarAssembly Paper.Step13DependentLocalReturn
open Paper.Step14DependentHolomorphicFit Paper.Step14ActualFittedSource
open Paper.Step13PhysicalLabelPresentation
variable {k:ℕ} {R:PreparedReturn k}
  [∀ s,NormedAddCommGroup (R.State s)] [∀ s,NormedSpace ℂ (R.State s)]
  [∀ s,Star (R.State s)] {rho:ℕ→ℝ} {m:ℕ→ℂ} {d:ℕ→ℝ} {x:ℂ}
  (S:LocalSource R (fun s=>centers x m s.val) (fun s=>rho s.val) m d)
  (P:Price (k:=k) (rho:=rho) (d:=d))

theorem fitted_slot_maps (s:Fin (k+1)):
    MapsTo (fun δ=>solved S P δ s) (targetDisk rho) (slot (fun s=>centers x m s.val) (fun s=>rho s.val) s):=by
  intro δ hδ
  have h:‖δ‖≤rho 0/8:=(by simpa [targetDisk,mem_ball,dist_zero_right] using hδ :
    ‖δ‖<rho 0/8).le
  exact ((solved_spec S P δ h).1 s).trans_lt (by linarith [P.pos s.val])

theorem fitted_state_tracks (s:Fin (k+1)):
    MapsTo (fun δ=>arrays R (solved S P δ) s) (targetDisk rho) (S.room s) ∧
      DifferentiableOn ℂ (fun δ=>arrays R (solved S P δ) s) (targetDisk rho):=by
  have h:=state_tracks S (isOpen_ball: IsOpen (targetDisk rho)) (v:=solved S P) s
    (fun t _=>fitted_slot_maps S P t)
    (fun t _=>differentiableOn_pi.mp (actual_holomorphic S P) t)
  exact ⟨h.1,h.2.1⟩

variable {O I:Type*} [Fintype O] [Nonempty O]
  {E:O→Type*} [∀ o,NormedAddCommGroup (E o)] [∀ o,NormedSpace ℂ (E o)]
  [∀ o,CompleteSpace (E o)]

theorem actual_presented_fit_read
    {O₂ I₂:Type*} [Fintype O₂] [Nonempty O₂]
    {E₂:O₂→Type*} [∀ o,NormedAddCommGroup (E₂ o)] [∀ o,NormedSpace ℂ (E₂ o)]
    [∀ o,CompleteSpace (E₂ o)]
    {W:Type} (A:ActualRead R W) (L:Paper.Step14DependentScalarRead.ScalarSource S)
    (F:W) (s:Fin (k+1))
    (Raw:Presentation (E:=E)
      (D:=slot (fun s=>centers x m s.val) (fun s=>rho s.val) (Fin.last k)) I
      (fun z=>A.raw z F))
    (Read:Presentation (E:=E₂)
      (D:=slot (fun s=>centers x m s.val) (fun s=>rho s.val) s ×ˢ S.room s) I₂
      (fun z=>A.read s z.1 z.2 F))
    (hadmit:∀ δ:ℝ,0<δ → δ<rho 0/8 → A.admitted (solved S P (δ:ℂ))):
    EqOn (fun δ=>Complex.exp (-extracted R (solved S P δ) s) *
        A.raw (solved S P δ (Fin.last k)) F)
      (fun δ=>A.read s (solved S P δ s) (arrays R (solved S P δ) s) F) (targetDisk rho):=by
  have hsol:=differentiableOn_pi.mp (actual_holomorphic S P)
  have hslot:=fitted_slot_maps S P
  obtain ⟨hsroom,hshol⟩:=fitted_state_tracks S P s
  have hRaw:=actual_curve Raw (isOpen_ball:IsOpen (targetDisk rho)) (hsol (Fin.last k)) (hslot (Fin.last k))
  have hRead:=actual_curve Read (isOpen_ball:IsOpen (targetDisk rho)) ((hsol s).prodMk hshol)
      (fun δ hδ=>⟨hslot s hδ,hsroom hδ⟩)
  exact actual_complex_fit_read S P A L F s hadmit hRaw hRead

end Paper.Step14PresentedFittedSource
#print axioms Paper.Step14PresentedFittedSource.fitted_slot_maps
#print axioms Paper.Step14PresentedFittedSource.fitted_state_tracks
#print axioms Paper.Step14PresentedFittedSource.actual_presented_fit_read
