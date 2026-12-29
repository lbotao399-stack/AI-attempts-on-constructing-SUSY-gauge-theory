import XuGap.ActualU03TrajectoryPacket948
import XuGap.ActualStationaryScalarRecurrence948

/-! Original overlap trajectory §2: one trial array recursion from
the actual bare density. Each reset returns its coarse array AND its
actual matching-error scalar on the SAME evaluation. The fine-to-coarse
index in stationary history is reversed relative to the coarse level. -/
noncomputable section
namespace XuGap.ActualStationaryTrialHistory948
open Set
open XuGap.ActualU03FixedTrajectory948 XuGap.ActualU03TrajectoryResponse948
open XuGap.ActualU03TrajectoryPacket948
open XuGap.ActualStationaryHistoryProvider948
open XuGap.ActualStationaryScalarRecurrence948

structure ResetResult (State:Type*) where
  array : State
  Δ : ℂ

structure TrialSource (N:ℕ) (State:Type*) where
  /-- Actual original bare input after beta_bare=beta_N−2κ. -/
  startup : ℂ→State
  /-- Literal update of the j-th original reset with actual finer
  inverse coupling and its array; includes common fixed stationary data. -/
  reset : Fin N→ℂ→State→ResetResult State

variable {N:ℕ} {State:Type*}

def TrialSource.array (T:TrialSource N State) (b:Trial N):ℕ→State
  | 0=>T.startup (b (Fin.last N))
  | t+1=>if h:t<N then
      (T.reset ⟨N-1-t,by omega⟩ (b ⟨N-t,by omega⟩) (T.array b t)).array
    else T.array b t

def TrialSource.delta (T:TrialSource N State) (b:Trial N) (j:ℕ):ℂ :=
  if h:j<N then
    (T.reset ⟨j,h⟩ (b ⟨j+1,by omega⟩) (T.array b (N-1-j))).Δ else 0

theorem actual_array_step (T:TrialSource N State) (b:Trial N) (j:Fin N) :
    T.array b (N-j.val) =
      (T.reset j (b j.succ) (T.array b (N-1-j.val))).array := by
  have h:N-1-j.val<N:=by omega
  have e:N-j.val=N-1-j.val+1:=by omega
  rw [e,TrialSource.array,dif_pos h]
  have ej:(⟨N-1-(N-1-j.val),by omega⟩:Fin N)=j:=by apply Fin.ext; change N-1-(N-1-j.val)=j.val; omega
  have es:(⟨N-(N-1-j.val),by omega⟩:Fin (N+1))=j.succ:=by ext; simp; omega
  rw [ej,es]

theorem actual_delta_step (T:TrialSource N State) (b:Trial N) (j:Fin N) :
    T.delta b j.val=(T.reset j (b j.succ) (T.array b (N-1-j.val))).Δ := by
  unfold TrialSource.delta
  rw [dif_pos j.isLt]
  rfl


/-- Actual reset array only reads the finer trial tail; startup
at beta_N and all subsequent input couplings are fixed when that
tail is fixed. This is the source of δ_j's analytic tail domain. -/
theorem actual_array_tail (T:TrialSource N State) (b b':Trial N) :
    ∀ t≤N,(∀ s:Fin (N+1),N-t≤s.val→b s=b' s)→T.array b t=T.array b' t := by
  intro t
  induction t with
  | zero =>
    intro _ h
    rw [TrialSource.array,TrialSource.array]
    congr 1
    exact h (Fin.last N) (by simp)
  | succ t ih =>
    intro ht h
    have e:t<N:=by omega
    rw [TrialSource.array,TrialSource.array,dif_pos e,dif_pos e]
    have hb : b ⟨N-t,by omega⟩=b' ⟨N-t,by omega⟩:=h _ (by change N-(t+1)≤N-t; omega)
    have ha:=ih (by omega) (fun s hs=>h s (by omega))
    rw [hb,ha]

theorem actual_delta_tail (T:TrialSource N State) (b b':Trial N) (j:Fin N)
    (h:∀ s:Fin (N+1),j.val<s.val→b s=b' s) :
    T.delta b j.val=T.delta b' j.val := by
  rw [actual_delta_step,actual_delta_step]
  have hb:b j.succ=b' j.succ:=h j.succ (by simp)
  have ha:=actual_array_tail T b b' (N-1-j.val) (by omega)
    (fun s hs=>h s (by omega))
  rw [hb,ha]

/-- Same actual graph/scalar history's extracted increment, indexed
at the finer→coarser step, with the literal gauge endpoint increment. -/
def actualIncrement {Hist:Type*} {R:OriginalHistory Hist} (A:ScalarHistory R)
    (h:Hist) (N:ℕ) (ug:ℕ→ℂ) (j:ℕ):ℂ :=
  ug j+(A.u h (N-1-j):ℂ)


theorem actual_increment_scalar_bound {Hist:Type*} {R:OriginalHistory Hist}
    (A:ScalarHistory R) (h:Hist) (hv:R.valid h) (N:ℕ) (hDepth:R.depth h=N)
    (ug:ℕ→ℂ) (j:Fin N) :
    ‖actualIncrement A h N ug j.val-ug j.val‖≤4*A.BI := by
  have hj:N-1-j.val<R.depth h:=by rw [hDepth]; omega
  have hu:=((scalar_uniform A h hv).2 (N-1-j.val) hj).2
  simpa [actualIncrement,Real.norm_eq_abs] using hu

def TrialSource.physicalStep (T:TrialSource N State) (m:ℕ→ℂ) (j:Fin N)
    (finer:ℂ×State):ℂ×State :=
  let coarse:=T.reset j finer.1 finer.2
  (finer.1+m j.val-coarse.Δ,coarse.array)

/-- At the same fitted vector, the original trial arrays are the
consecutive physical reset integrals. Delta cannot come from a
different fitted source since it is read from T.reset itself. -/
theorem actual_physical_step (T:TrialSource N State) (m:ℕ→ℂ)
    (x δ:ℂ) (b:Trial N)
    (hf:phi (fun s=>centers x m s.val) δ T.delta b=b) (j:Fin N) :
    T.physicalStep m j (b j.succ,T.array b (N-1-j.val))=
      (b j.castSucc,T.array b (N-j.val)) := by
  apply Prod.ext
  · have h:=actual_adjacent x m δ T.delta b hf j
    change b j.succ+m j.val-(T.reset j (b j.succ) (T.array b (N-1-j.val))).Δ=b j.castSucc
    rw [←actual_delta_step T b j]
    exact h.symm
  · exact (actual_array_step T b j).symm

theorem actual_fitted_history (T:TrialSource N State)
    {Hist:Type*} {R:OriginalHistory Hist} (A:ScalarHistory R) (h:Hist) (hv:R.valid h)
    (ug:ℕ→ℂ) (P:OriginalFit N) (δ:ℂ) (hδ:‖δ‖≤P.r 0/8)
    (hm:P.m=actualIncrement A h N ug)
    (hΔ:P.delta=T.delta) (hDepth:R.depth h=N) :
    ∃ b:Trial N,b∈box P.c P.R ∧
      T.array b 0=T.startup (b (Fin.last N)) ∧
      (∀ j:Fin N,‖P.m j.val-ug j.val‖≤4*A.BI) ∧
      ∀ j:Fin N,
        T.physicalStep (actualIncrement A h (R.depth h) ug) j
            (b j.succ,T.array b (N-1-j.val))=
          (b j.castSucc,T.array b (N-j.val)) := by
  obtain ⟨b,hb,_⟩:=actual_fit P δ hδ
  refine ⟨b,hb.1,rfl,?_,?_⟩
  · intro j
    rw [hm]
    exact actual_increment_scalar_bound A h hv N hDepth ug j
  intro j
  rw [hDepth,←hm]
  have hf:=hb.2
  rw [hΔ] at hf
  exact actual_physical_step T P.m P.x δ b hf j

end XuGap.ActualStationaryTrialHistory948
end
#print axioms XuGap.ActualStationaryTrialHistory948.actual_array_step
#print axioms XuGap.ActualStationaryTrialHistory948.actual_delta_step
#print axioms XuGap.ActualStationaryTrialHistory948.actual_physical_step
#print axioms XuGap.ActualStationaryTrialHistory948.actual_fitted_history

#print axioms XuGap.ActualStationaryTrialHistory948.actual_array_tail
#print axioms XuGap.ActualStationaryTrialHistory948.actual_delta_tail

#print axioms XuGap.ActualStationaryTrialHistory948.actual_increment_scalar_bound
