import PaperStep13DependentLocalReturn

/-! Actual dependent-state scalar extraction on one physical prepared
return. The extensive scalar is its own second projection of each
literal step; it is not inferred from the intensive E/K cap. -/
noncomputable section
open Set
namespace Paper.Step14DependentScalarRead
open Paper.Step13TraceCore Paper.Step13ScalarAssembly Paper.Step13DependentLocalReturn
variable {k:ℕ} {R:PreparedReturn k}
  [∀ s,NormedAddCommGroup (R.State s)] [∀ s,NormedSpace ℂ (R.State s)]
  [∀ s,Star (R.State s)]
  {c:Trial k} {r:Fin (k+1)→ℝ} {m:ℕ→ℂ} {d:ℕ→ℝ}

structure ScalarSource (S:LocalSource R c r m d) where
  topHol : DifferentiableOn ℂ R.startupScalar (slot c r (Fin.last k))
  stepCurve : ∀ j {U:Set ℂ},IsOpen U→∀ {z:ℂ→ℂ} {a:ℂ→R.State j.succ},
    DifferentiableOn ℂ z U→DifferentiableOn ℂ a U→
    MapsTo z U (slot c r j.succ)→MapsTo a U (S.room j.succ)→
    DifferentiableOn ℂ (fun t=>(R.step j (z t) (a t)).2.1) U

theorem extracted_holomorphic {S:LocalSource R c r m d} (A:ScalarSource S)
    {U:Set ℂ} (ho:IsOpen U) {v:ℂ→Trial k}
    (hhol:DifferentiableOn ℂ v U) (hv:MapsTo v U (box c r))
    (hr:∀ s,0<r s) (s:Fin (k+1)):
    DifferentiableOn ℂ (fun z=>extracted R (v z) s) U:=by
  have hslots (t:Fin (k+1)):MapsTo (fun z=>v z t) U (slot c r t):=by
    intro z hz
    exact (hv hz t).trans_lt (by linarith [hr t])
  have hh (t:Fin (k+1)):DifferentiableOn ℂ (fun z=>v z t) U:=differentiableOn_pi.mp hhol t
  induction s using Fin.reverseInduction with
  | last =>
    have he:(fun z=>extracted R (v z) (Fin.last k))=
        R.startupScalar ∘ (fun z=>v z (Fin.last k)):=by funext z; simp
    rw [he]
    exact A.topHol.comp (hh _) (hslots _)
  | cast i ih =>
    obtain ⟨ha,hh',_⟩:=state_tracks S ho i.succ (fun t _=>hslots t) (fun t _=>hh t)
    have he:(fun z=>extracted R (v z) i.castSucc)=
      (fun z=>extracted R (v z) i.succ)+(fun z=>(R.step i (v z i.succ) (arrays R (v z) i.succ)).2.1):=by
        funext z; simp
    rw [he]
    exact ih.add (A.stepCurve i ho (hh i.succ) hh' (hslots i.succ) ha)

omit [∀ s,NormedAddCommGroup (R.State s)] [∀ s,NormedSpace ℂ (R.State s)] [∀ s,Star (R.State s)] in
/-- At arbitrary ordered word F the actual undivided compensated
source is the same literal terminal state reading. No complex
denominator and no second scalar choice per source. -/
theorem compensated_read_identity {W:Type} (A:ActualRead R W)
    (x δ:ℂ) (b:Trial k)
    (hfit:phi (fun s=>centers x m s.val) δ (discrepancy R m) b=b)
    (hreal:∀ s,(b s).im=0) (hadmit:A.admitted b)
    (F:W) (s:Fin (k+1)):
    Complex.exp (-extracted R b s)*A.raw (b (Fin.last k)) F =
      A.read s (b s) (arrays R b s) F:=by
  rw [actual_read_history R A x m δ b hfit hreal hadmit F s]
  rw [←mul_assoc,←Complex.exp_add,neg_add_cancel,Complex.exp_zero,one_mul]

end Paper.Step14DependentScalarRead
#print axioms Paper.Step14DependentScalarRead.extracted_holomorphic
#print axioms Paper.Step14DependentScalarRead.compensated_read_identity
