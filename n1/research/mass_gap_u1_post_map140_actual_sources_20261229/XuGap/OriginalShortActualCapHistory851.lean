import XuGap.OriginalShortPackingHolomorphic851
namespace XuGap.NativeSchwartz
noncomputable section
variable {S:Type*}
/-- One actual downward trajectory of complete vacuum data. The step
is the original integrated generator with fixed trials and actual
scalar/kinetic normalization. Source marks never change this map. -/
def originalShortActualHistory851 (N:ℕ)(top:S)(step:ℕ→S→S):ℕ→S
  | 0=>top
  | k+1=>step (N-(k+1)) (originalShortActualHistory851 N top step k)
/-- Original Schedule Step(5) startup and adjacent cap propagate on
the same history, including index joints. The hypothesis localStep
is precisely the original actual normalized coefficient estimate,
not an independently fitted cap at each later level. -/
theorem originalShortActualCapHistory851
    (N:ℕ)(top:S)(step:ℕ→S→S)(w:ℕ→ℝ)
    (hW:∀ j,0≤w j)(hMon:∀ j,w (j+1)≤w j)
    (regular exceptional:S→ℝ)(zeros:ℕ→S→Prop)
    (hTop:regular top+exceptional top≤w N∧zeros N top)
    (localStep:∀ s<N,∀ u:S,
       regular u+exceptional u≤16*w s→zeros (s+1) u→
       regular (step s u)+exceptional (step s u)≤w s/1000 ∧ zeros s (step s u)):
    ∀ k≤N,
      regular (originalShortActualHistory851 N top step k)+
      exceptional (originalShortActualHistory851 N top step k)≤w (N-k) ∧
      zeros (N-k) (originalShortActualHistory851 N top step k):=by
  intro k
  induction k with
  | zero=>intro _;simpa [originalShortActualHistory851] using hTop
  | succ k ih=>
    intro hk
    have hk':k≤N:=by omega
    obtain ⟨hcap,hz⟩:=ih hk'
    have he:N-k=(N-(k+1))+1:=by omega
    rw [he] at hcap hz
    have hIn:regular (originalShortActualHistory851 N top step k)+
        exceptional (originalShortActualHistory851 N top step k)≤16*w (N-(k+1)):=by
      have hh:=hMon (N-(k+1))
      linarith [hW (N-(k+1))]
    have h:=localStep (N-(k+1)) (by omega) _ hIn hz
    constructor
    · change regular (step (N-(k+1)) (originalShortActualHistory851 N top step k))+
        exceptional (step (N-(k+1)) (originalShortActualHistory851 N top step k))≤w (N-(k+1))
      exact h.1.trans (by linarith [hW (N-(k+1))])
    · exact h.2
/-- The actual interior step obtains the stronger returned cap, not
just the looser admissible trial-input ball. -/
theorem originalShortActualReturnedCap851
    (N:ℕ)(top:S)(step:ℕ→S→S)(w:ℕ→ℝ)
    (hW:∀ j,0≤w j)(hMon:∀ j,w (j+1)≤w j)
    (regular exceptional:S→ℝ)(zeros:ℕ→S→Prop)
    (hTop:regular top+exceptional top≤w N∧zeros N top)
    (localStep:∀ s<N,∀ u:S,regular u+exceptional u≤16*w s→zeros (s+1) u→
       regular (step s u)+exceptional (step s u)≤w s/1000 ∧ zeros s (step s u))
    (k:ℕ)(hk:k+1≤N):
    regular (originalShortActualHistory851 N top step (k+1))+
    exceptional (originalShortActualHistory851 N top step (k+1))≤w (N-(k+1))/1000:=by
  obtain ⟨hcap,hz⟩:=originalShortActualCapHistory851 N top step w hW hMon regular exceptional zeros hTop localStep k (by omega)
  have he:N-k=(N-(k+1))+1:=by omega
  rw [he] at hcap hz
  have hIn:regular (originalShortActualHistory851 N top step k)+
      exceptional (originalShortActualHistory851 N top step k)≤16*w (N-(k+1)):=by
    have hh:=hMon (N-(k+1))
    linarith [hW (N-(k+1))]
  exact (localStep (N-(k+1)) (by omega) _ hIn hz).1
#print axioms originalShortActualCapHistory851
#print axioms originalShortActualReturnedCap851
end
end XuGap.NativeSchwartz
