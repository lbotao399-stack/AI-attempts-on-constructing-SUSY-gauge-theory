import XuGap.ActualStationaryCanonicalRosterHistory948
import XuGap.ActualStationaryHistoryProvider948

/-! The original stationary history majorant now comes from actual
countable physical rosters at every level, and literal generated /
inherited updates. No independently chosen m1/m2 input. Fixed-rate
plateau and matching original lower-degree bounds. -/
noncomputable section
namespace XuGap.ActualStationaryCanonicalHistoryCtor948
open XuGap.ActualStationaryCanonicalRosterHistory948
open XuGap.ActualStationaryHistoryProvider948
open XuGap.NativeStationaryGraphHistory947
variable {Hist:Type*}

structure ActualHistory (Hist:Type*) where
  valid : Hist→Prop
  depth : Hist→ℕ
  a : ℝ
  ha : 0<a
  r1 : Hist→ℕ→RootedRoster 1 a
  r2 : Hist→ℕ→RootedRoster 2 a
  B1 : ℝ
  B2 : ℝ
  q1 : ℝ
  q2 : ℝ
  hB1 : 0≤B1
  hB2 : 0≤B2
  hq1 : q1≤1/2
  hq2 : q2≤1/2
  init1 : ∀ h,valid h→(r1 h 0).mass=0
  init2 : ∀ h,valid h→(r2 h 0).mass=0
  step1 : ∀ h,valid h→∀ t,t<depth h→RosterUpdate (r1 h t) (r1 h (t+1)) B1 q1
  step2 : ∀ h,valid h→∀ t,t<depth h→(r1 h t).mass≤2*B1→(r1 h (t+1)).mass≤2*B1→
    RosterUpdate (r2 h t) (r2 h (t+1)) B2 q2

def ActualHistory.original (P:ActualHistory Hist): OriginalHistory Hist where
  valid:=P.valid
  depth:=P.depth
  m1:=fun h t=>(P.r1 h t).mass
  m2:=fun h t=>(P.r2 h t).mass
  B1:=P.B1
  B2:=P.B2
  hB1:=P.hB1
  hB2:=P.hB2
  init1:=P.init1
  init2:=P.init2
  step1:=fun h hh t ht=>by
    have e:=(P.step1 h hh t ht).actual_mass_step P.hq1
    linarith
  step2:=fun h hh t ht h1 h1'=>by
    have e:=(P.step2 h hh t ht h1 h1').actual_mass_step P.hq2
    linarith
  a:=P.a
  ha:=P.ha

theorem actual_terminal_mass (P:ActualHistory Hist) (h:Hist) :
    P.original.terminalCost h=(P.r1 h (P.depth h)).mass+(P.r2 h (P.depth h)).mass := rfl

theorem actual_terminal_uniform (P:ActualHistory Hist) (h:Hist) (hv:P.valid h) :
    (P.r1 h (P.depth h)).mass+(P.r2 h (P.depth h)).mass≤2*P.B1+2*P.B2 :=
  P.original.terminal_le h hv

end XuGap.ActualStationaryCanonicalHistoryCtor948
end

#print axioms XuGap.ActualStationaryCanonicalHistoryCtor948.actual_terminal_mass
#print axioms XuGap.ActualStationaryCanonicalHistoryCtor948.actual_terminal_uniform
