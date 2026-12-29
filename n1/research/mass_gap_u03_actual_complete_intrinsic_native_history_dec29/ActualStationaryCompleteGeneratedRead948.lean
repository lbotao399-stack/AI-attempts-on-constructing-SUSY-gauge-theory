import XuGap.ActualStationaryCompleteBudgetRead948

/-! True generated complete-radius packet now has actual absolute
read automatically on bounded original curvature slots. The read
is the exact lower-subtracted graph, not merely a bounded matrix. -/
noncomputable section
namespace XuGap.ActualStationaryCompleteGeneratedRead948
open scoped Matrix BigOperators
open XuGap.ActualStationaryGeneratedJets948 XuGap.ActualStationaryGeneratedJetRoster948
open XuGap.ActualStationaryGraphRoster948 XuGap.ActualStationaryInverseRoster948
open XuGap.ActualStationaryCompleteGraphBudget948 XuGap.ActualStationaryCompleteGeneratedGraph948
open XuGap.ActualStationaryCompleteBudgetRead948 XuGap.NativeStationaryInheritanceWeight947
variable {X M:Type} [Fintype X] [DecidableEq X]
variable {d:X→X→ℝ} {ρ:X→M→ℝ} {a:ℝ}

omit [DecidableEq X] in
theorem Cert.ok_of_bound {b:ℝ} (A:Cert d ρ b) (u:M→ℂ) (K:ℝ)
    (hd:∀ x y,0≤d x y) (hρ0:∀ x m,0≤ρ x m) (hb:0≤b) (hK:0≤K)
    (hu:∀ m,‖u m‖≤K):A.p.ok u :=
  actual_packet_read A.p u d ρ b A.c0 A.c1 A.c2 K hd hρ0 hb hK hu A.bound

theorem actual_generated_read (U H Dd D G:Cert d ρ (27*a))
    (Z:Cert d ρ (81*(27*a))) (Q0:Matrix X X ℂ) (CQ:ℝ) (hCQ:0≤CQ)
    (hrow:∀ x,∑ y,rootedWeight (81*(27*a)) (d x y)*‖Q0 x y‖≤CQ)
    (hcol:∀ y,∑ x,rootedWeight (81*(27*a)) (d x y)*‖Q0 x y‖≤CQ)
    (hd:∀ x y,0≤d x y) (hρ0:∀ x m,0≤ρ x m)
    (hρ:∀ x y m,ρ x m≤d x y+ρ y m) (ht:∀ x y z,d x z≤d x y+d y z) (ha:0≤a)
    (u:M→ℂ) (K:ℝ) (hK:0≤K) (hu:∀ m,‖u m‖≤K)
    (hOne:U.p.read u=one)
    (Q:Jet (R:=Matrix X X ℂ)) (hQ:mul (Z.p.read u) Q=one) (hQ0:Q0=Q.c0)
    (hleft:Q.c0*(Z.p.read u).c0=1):
    let A:=actualGenerated U H Dd D G Z Q0 CQ hCQ hrow hcol hd hρ0 hρ ht ha
    A.p.ok u ∧ A.p.read u=unmatched (H.p.read u) (Dd.p.read u) Q (D.p.read u) (G.p.read u) := by
  have hb : 0≤27*a:=by positivity
  have hbZ :0≤81*(27*a):=by positivity
  have u0:=Cert.ok_of_bound U u K hd hρ0 hb hK hu
  have h0:=Cert.ok_of_bound H u K hd hρ0 hb hK hu
  have d0:=Cert.ok_of_bound Dd u K hd hρ0 hb hK hu
  have d1:=Cert.ok_of_bound D u K hd hρ0 hb hK hu
  have g0:=Cert.ok_of_bound G u K hd hρ0 hb hK hu
  have z0:=Cert.ok_of_bound Z u K hd hρ0 hbZ hK hu
  have q:=inverse_roster_read Z.p Q0 u z0 Q hQ hQ0 hleft
  have graph:=graph_roster_read U.p H.p Dd.p (inverseRoster Z.p Q0) D.p G.p u
    u0 h0 d0 q.1 d1 g0 hOne
  rw [q.2] at graph
  change (actualGenerated U H Dd D G Z Q0 CQ hCQ hrow hcol hd hρ0 hρ ht ha).p.ok u ∧
    (actualGenerated U H Dd D G Z Q0 CQ hCQ hrow hcol hd hρ0 hρ ht ha).p.read u = _
  rw [actualGenerated_exact]
  exact graph

end XuGap.ActualStationaryCompleteGeneratedRead948
end

#print axioms XuGap.ActualStationaryCompleteGeneratedRead948.actual_generated_read
