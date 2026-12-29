import XuGap.ActualStationaryLiteralPathPacket948
import XuGap.ActualStationaryLiteralPathInverseRead948
import XuGap.ActualStationaryUncollapsedInverseRoster948

/-! Full original inverse Taylor roster with its actual degree-zero
ordered Neumann read. All lower graph and first/second original
curvature labels survive in both the coefficient read and true
total connected read length. No independent inverse coefficient. -/
noncomputable section
namespace XuGap.ActualStationaryLiteralPathInversePacket948
open scoped Matrix BigOperators
open XuGap.ActualStationaryGeneratedJets948
open XuGap.ActualStationaryGeneratedJetRoster948
open XuGap.ActualStationaryGeneratedRoster948
open XuGap.ActualStationaryLiteralPathFamily948
open XuGap.ActualStationaryLiteralPathPacket948
open XuGap.ActualStationaryLiteralPathNeumann948
open XuGap.ActualStationaryLiteralPathInverseRead948
open XuGap.ActualStationaryUncollapsedInverseRoster948
variable {X M S L K:Type} [Fintype X] [DecidableEq X] [DecidableEq S]

def fullInverse (Z:FullPacket X M S) (q:LiteralPath X M L S 0):FullPacket X M S:=
  ⟨_,_,_,q,
    minus (concat (concat q Z.p1) q),
    plus (concat (concat (concat (concat q Z.p1) q) Z.p1) q)
      (minus (concat (concat q Z.p2) q))⟩

omit [Fintype X] [DecidableEq X] in
theorem full_inverse_base (Z:FullPacket X M S) (q:LiteralPath X M L S 0):
    (fullInverse Z q).base=inverseActualRoster Z.base q.source:=rfl

omit [DecidableEq X] in
theorem full_inverse_budget (Z:FullPacket X M S) (q:LiteralPath X M L S 0)
    (a C C1 C2:ℝ) (hC:0≤C) (h1:0≤C1) (h2:0≤C2)
    (hq:bound q a C) (hZ1:bound Z.p1 a C1) (hZ2:bound Z.p2 a C2):
    (fullInverse Z q).budget a C (C*C1*C)
      ((((C*C1)*C)*C1)*C+(C*C2)*C):=by
  have hqz:=concat_budget q Z.p1 a C C1 hC h1 hq hZ1
  have hqzq:=concat_budget (concat q Z.p1) q a (C*C1) C (mul_nonneg hC h1) hC hqz hq
  have hqzqz:=concat_budget (concat (concat q Z.p1) q) Z.p1 a (C*C1*C) C1 (by positivity) h1 hqzq hZ1
  have hqzqzq:=concat_budget (concat (concat (concat q Z.p1) q) Z.p1) q a (C*C1*C*C1) C (by positivity) hC hqzqz hq
  have hq2:=concat_budget q Z.p2 a C C2 hC h2 hq hZ2
  have hq2q:=concat_budget (concat q Z.p2) q a (C*C2) C (by positivity) hC hq2 hq
  exact ⟨hq,minus_budget _ _ _ hqzq,plus_budget _ _ _ _ _ hqzqzq (minus_budget _ _ _ hq2q)⟩

def actualFullInverse (Z:FullPacket X M S) (Seed:LiteralPath X M K S 0)
    (E:LiteralPath X M L S 0):FullPacket X M S:=fullInverse Z (neumannPaths Seed E)

theorem actual_full_inverse_budget (Z:FullPacket X M S) (Seed:LiteralPath X M K S 0)
    (E:LiteralPath X M L S 0)
    (a C ρ C1 C2:ℝ) (hC:0≤C) (hρ:0≤ρ) (hρ1:ρ<1) (h1:0≤C1) (h2:0≤C2)
    (hSeed:bound Seed a C) (hE:bound E a ρ)
    (hZ1:bound Z.p1 a C1) (hZ2:bound Z.p2 a C2):
    let CQ:=C/(1-ρ)
    (actualFullInverse Z Seed E).budget a CQ (CQ*C1*CQ)
      ((((CQ*C1)*CQ)*C1)*CQ+(CQ*C2)*CQ):=by
  intro CQ
  exact full_inverse_budget Z (neumannPaths Seed E) a CQ C1 C2
    (div_nonneg hC (by linarith)) h1 h2
    (actual_neumann_budget Seed E a C ρ hC hρ hρ1 hSeed hE) hZ1 hZ2

theorem actual_full_inverse_read (Z:FullPacket X M S) (Seed:LiteralPath X M K S 0)
    (E:LiteralPath X M L S 0) (a C ρ:ℝ) (ha:0≤a) (hC:0≤C)
    (hρ:0≤ρ) (hρ1:ρ<1) (hSeed:bound Seed a C) (hE:bound E a ρ)
    (u:M→ℂ) (hZ:Z.base.ok u) (Q:Jet (R:=Matrix X X ℂ))
    (hQ:mul (Z.base.read u) Q=one)
    (hResidual:(Z.base.read u).c0*Seed.source.read u=1-E.source.read u):
    (actualFullInverse Z Seed E).base.ok u ∧ (actualFullInverse Z Seed E).base.read u=Q:=by
  let q:=neumannPaths Seed E
  have hqb:=actual_neumann_budget Seed E a C ρ hC hρ hρ1 hSeed hE
  have hq:=bounded_abs_read q a _ ha hqb u
  have hi:=actual_same_inverse Seed E a C ρ ha hC hρ hρ1 hSeed hE u (Z.base.read u).c0 hResidual
  have hQ0:(Z.base.read u).c0*Q.c0=1:=congrArg Jet.c0 hQ
  have hq0:q.source.read u=Q.c0:=by
    calc
      _=q.source.read u*((Z.base.read u).c0*Q.c0):=by rw [hQ0,mul_one]
      _=(q.source.read u*(Z.base.read u).c0)*Q.c0:=by rw [mul_assoc]
      _=Q.c0:=by rw [hi.2,one_mul]
  rw [actualFullInverse,full_inverse_base]
  exact inverse_actual_roster_read Z.base q.source u hZ hq Q hQ hq0 (Matrix.mul_eq_one_comm.mp hQ0)

theorem actual_full_graph_read (U H Dd D G Z:FullPacket X M S)
    (Seed:LiteralPath X M K S 0) (E:LiteralPath X M L S 0)
    (a C ρ:ℝ) (ha:0≤a) (hC:0≤C) (hρ:0≤ρ) (hρ1:ρ<1)
    (hSeed:bound Seed a C) (hE:bound E a ρ) (u:M→ℂ)
    (hU:U.base.ok u) (hH:H.base.ok u) (hDd:Dd.base.ok u) (hD:D.base.ok u) (hG:G.base.ok u)
    (hZ:Z.base.ok u) (hOne:U.base.read u=one)
    (Q:Jet (R:=Matrix X X ℂ)) (hQ:mul (Z.base.read u) Q=one)
    (hResidual:(Z.base.read u).c0*Seed.source.read u=1-E.source.read u):
    (fullGraph U H Dd (actualFullInverse Z Seed E) D G).base.ok u ∧
      (fullGraph U H Dd (actualFullInverse Z Seed E) D G).base.read u=
      unmatched (H.base.read u) (Dd.base.read u) Q (D.base.read u) (G.base.read u):=by
  have h:=actual_full_inverse_read Z Seed E a C ρ ha hC hρ hρ1 hSeed hE u hZ Q hQ hResidual
  rw [full_graph_base]
  obtain ⟨h0,h1⟩:=
    XuGap.ActualStationaryGraphRoster948.graph_roster_read
      U.base H.base Dd.base (actualFullInverse Z Seed E).base D.base G.base u hU hH hDd h.1 hD hG hOne
  exact ⟨h0,by rw [h1,h.2]⟩

end XuGap.ActualStationaryLiteralPathInversePacket948
end
#print axioms XuGap.ActualStationaryLiteralPathInversePacket948.full_inverse_base
#print axioms XuGap.ActualStationaryLiteralPathInversePacket948.full_inverse_budget
#print axioms XuGap.ActualStationaryLiteralPathInversePacket948.actual_full_inverse_budget
#print axioms XuGap.ActualStationaryLiteralPathInversePacket948.actual_full_inverse_read
#print axioms XuGap.ActualStationaryLiteralPathInversePacket948.actual_full_graph_read
