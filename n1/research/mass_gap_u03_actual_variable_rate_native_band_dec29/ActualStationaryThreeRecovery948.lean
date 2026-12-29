import XuGap.ActualStationaryPlateauRecovery948

/-! Original schedule §2: recover graph order1, then graph order2,
then scalar, never requiring the earlier ratio be chosen using a
later ratio. The input is actual transition output followed by
a single plateau. -/
noncomputable section
namespace XuGap.ActualStationaryThreeRecovery948
open XuGap.ActualStationaryPlateauRecovery948

theorem radius_tail (x:ℕ→ℝ) (B:ℝ) (n0:ℕ) (hB:0<B)
    (hstep:∀ n≥n0,x (n+1)≤B/4+x n/4) :
    ∃ N,∀ n≥n0+N,x n≤B := by
  let y:=fun n:ℕ=>x (n0+n)
  have hy:∀ n,y (n+1)≤B/4+y n/4:=by
    intro n
    simpa [y,Nat.add_assoc] using hstep (n0+n) (by omega)
  obtain ⟨N,hN⟩:=finite_recovery y B (y 0) 1 1 hB (by norm_num) le_rfl le_rfl hy
  refine ⟨N,?_⟩
  intro n hn
  have e:n0+(n-n0)=n:=by omega
  have he:= (hN (n-n0) (by omega)).1
  simpa [y,e] using he

theorem triangular_recovery (x1 x2 x3:ℕ→ℝ) (B1 B2 B3:ℝ)
    (hB1:0<B1) (hB2:0<B2) (hB3:0<B3)
    (h1:∀ n,x1 (n+1)≤B1/4+x1 n/4)
    (h2:∀ n,x1 n≤B1→x1 (n+1)≤B1→x2 (n+1)≤B2/4+x2 n/4)
    (h3:∀ n,x1 n≤B1→x1 (n+1)≤B1→x2 n≤B2→x2 (n+1)≤B2→
      x3 (n+1)≤B3/4+x3 n/4) :
    ∃ N,∀ n≥N,x1 n≤B1 ∧ x2 n≤B2 ∧ x3 n≤B3 := by
  obtain ⟨N1,hN1⟩:=radius_tail x1 B1 0 hB1 (fun n _=>h1 n)
  have h1' : ∀ n≥N1,x1 n≤B1:=by simpa using hN1
  have hstep2 : ∀ n≥N1,x2 (n+1)≤B2/4+x2 n/4 :=
    fun n hn=>h2 n (h1' n hn) (h1' (n+1) (by omega))
  obtain ⟨N2,hN2⟩:=radius_tail x2 B2 N1 hB2 hstep2
  have hstep3 : ∀ n≥N1+N2,x3 (n+1)≤B3/4+x3 n/4 :=
    fun n hn=>h3 n (h1' n (by omega)) (h1' (n+1) (by omega))
      (hN2 n hn) (hN2 (n+1) (by omega))
  obtain ⟨N3,hN3⟩:=radius_tail x3 B3 (N1+N2) hB3 hstep3
  exact ⟨N1+N2+N3,fun n hn=>⟨h1' n (by omega),hN2 n (by omega),hN3 n hn⟩⟩

end XuGap.ActualStationaryThreeRecovery948
end
#print axioms XuGap.ActualStationaryThreeRecovery948.radius_tail
#print axioms XuGap.ActualStationaryThreeRecovery948.triangular_recovery
