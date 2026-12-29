import XuGap.OriginalShortScheduleFitBudget851
namespace XuGap.NativeSchwartz
noncomputable section
variable {V:Type*}[AddCommGroup V][Module ℂ V]
/-- Apply the literal source-polynomial linear transfer, including its
original marked birth operators and actual auxiliary kernel, from the
bare cutoff down. The complete polynomial gets one scalar at a step. -/
def originalShortRawTransfer851 (N:ℕ)(T:ℕ→V→ₗ[ℂ]V)(v:V):ℕ→V
  | 0=>v
  | k+1=>T (N-(k+1)) (originalShortRawTransfer851 N T v k)
/-- Original scalar extraction from the unmarked trajectory is shared
by all marked coefficients. Iterating original exact step identities
restores the whole raw polynomial, with the same scalar telescope.
The step identity refers to the original same physical marked
generator after same vacuum normalization, not separate fits. -/
theorem originalShortActualSourceHistory851
    (N:ℕ)(T:ℕ→V→ₗ[ℂ]V)(Q:ℕ→V)(u:ℕ→ℂ)
    (hStep:∀ s<N,T s (Q (s+1))=Complex.exp (u s-u (s+1))•Q s):
    ∀ k≤N,originalShortRawTransfer851 N T (Q N) k=
      Complex.exp (u (N-k)-u N)•Q (N-k):=by
  intro k
  induction k with
  | zero=>intro _;simp [originalShortRawTransfer851]
  | succ k ih=>
    intro hk
    have hk':k≤N:=by omega
    have hs:N-k=(N-(k+1))+1:=by omega
    have hh:=ih hk'
    rw [hs] at hh
    rw [originalShortRawTransfer851,hh,map_smul,hStep _ (by omega),smul_smul,←Complex.exp_add]
    congr 2
    ring
/-- Terminal normalized word read, for any original signed source
coefficient and the actual empty source read. No independent
denominator is allocated to a subset or birth level. -/
theorem originalShortActualNormalizedWord851
    (N:ℕ)(T:ℕ→V→ₗ[ℂ]V)(Q:ℕ→V)(u:ℕ→ℂ)
    (hStep:∀ s<N,T s (Q (s+1))=Complex.exp (u s-u (s+1))•Q s)
    (read empty:V→ₗ[ℂ]ℂ):
    read (originalShortRawTransfer851 N T (Q N) N)/
      empty (originalShortRawTransfer851 N T (Q N) N)=read (Q 0)/empty (Q 0):=by
  rw [originalShortActualSourceHistory851 N T Q u hStep N (Nat.le_refl N)]
  simp only [Nat.sub_self,map_smul,smul_eq_mul]
  exact mul_div_mul_left _ _ (Complex.exp_ne_zero _)
#print axioms originalShortActualSourceHistory851
#print axioms originalShortActualNormalizedWord851
end
end XuGap.NativeSchwartz
