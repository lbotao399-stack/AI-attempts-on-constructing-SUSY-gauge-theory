import XuGap.ActualStationaryCompleteGeneratedGraph948

/-! Realize the actual original bounded curvature slots on a
complete path budget. Absolute evaluation follows from the same
pretransport cost, not an independently assumed summation. -/
noncomputable section
namespace XuGap.ActualStationaryCompleteBudgetRead948
open scoped Matrix BigOperators
open XuGap.ActualStationaryGeneratedRoster948
open XuGap.ActualStationaryCountableMarkedEval948
open XuGap.ActualStationaryGeneratedJetRoster948
open XuGap.ActualStationaryCompleteFamilyBudget948
open XuGap.ActualStationaryCompletePacketBudget948
open XuGap.ActualStationaryCompleteGraphBudget948
open XuGap.ActualStationaryCompleteRadius948 XuGap.NativeStationaryInheritanceWeight947
variable {X M:Type} [Fintype X]

theorem bounded_word_prod (u:M→ℂ) (K:ℝ) (hK:0≤K) (hu:∀ m,‖u m‖≤K):
    ∀ l:List M,‖(l.map u).prod‖≤K^l.length := by
  intro l
  induction l with
  | nil=>simp
  | cons m l ih =>
    simp only [List.map_cons,List.prod_cons,norm_mul,List.length_cons,pow_succ]
    calc
      _≤K*K^l.length:=mul_le_mul (hu m) ih (norm_nonneg _) hK
      _=_:=by ring

theorem actual_abs_read {L:Type} {k:ℕ} (A:Family X M L k) (u:M→ℂ)
    (d:X→X→ℝ) (ρ:X→M→ℝ) (a C K:ℝ)
    (hd:∀ x y,0≤d x y) (hρ0:∀ x m,0≤ρ x m) (ha:0≤a)
    (hK:0≤K) (hu:∀ m,‖u m‖≤K)
    (h:budget A d ρ a C) : A.absRead u := by
  intro x y
  have hs:Summable (fun l=>K^k*cost A d ρ a x y l):=(h.1 x y).mul_left _
  apply Summable.of_nonneg_of_le (fun _=>norm_nonneg _) _ hs
  intro l
  have hprod:=bounded_word_prod u K hK hu (A.marks x y l)
  rw [A.degree] at hprod
  have hr:=completeRadius_nonneg d ρ hd hρ0 x y (A.marks x y l)
  have hw:1≤rootedWeight a (completeRadius d ρ x y (A.marks x y l)):=by
    unfold rootedWeight
    have he:1≤Real.exp (a*completeRadius d ρ x y (A.marks x y l)):=
      Real.one_le_exp (mul_nonneg ha hr)
    exact one_le_mul_of_one_le_of_one_le (by linarith) he
  calc
    _≤‖A.coefficient x y l‖*K^k:=by unfold eval; rw [norm_mul]; exact mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
    _=K^k*‖A.coefficient x y l‖:=by ring
    _≤_:=by
      unfold cost
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (norm_nonneg _) hw) (by positivity)

theorem actual_packet_read (A:Packet X M) (u:M→ℂ)
    (d:X→X→ℝ) (ρ:X→M→ℝ) (a C0 C1 C2 K:ℝ)
    (hd:∀ x y,0≤d x y) (hρ0:∀ x m,0≤ρ x m) (ha:0≤a) (hK:0≤K)
    (hu:∀ m,‖u m‖≤K) (h:packetBudget A d ρ a C0 C1 C2):
    A.ok u :=
  ⟨actual_abs_read A.p0 u d ρ a C0 K hd hρ0 ha hK hu h.1,
    actual_abs_read A.p1 u d ρ a C1 K hd hρ0 ha hK hu h.2.1,
    actual_abs_read A.p2 u d ρ a C2 K hd hρ0 ha hK hu h.2.2⟩

end XuGap.ActualStationaryCompleteBudgetRead948
end

#print axioms XuGap.ActualStationaryCompleteBudgetRead948.bounded_word_prod
#print axioms XuGap.ActualStationaryCompleteBudgetRead948.actual_abs_read
#print axioms XuGap.ActualStationaryCompleteBudgetRead948.actual_packet_read
