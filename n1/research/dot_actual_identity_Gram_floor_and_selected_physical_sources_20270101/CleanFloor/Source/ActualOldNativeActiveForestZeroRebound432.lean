import ActualOldNativeIdentityInputRowBankRebound432

/-! Exact original actual old selected active vector, expanded by
physical color. The literal active mask excludes every tree link.
No standalone tree-zero field hypothesis survives on this vector. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualGeneratedAffineMask851 XuGap.ActualNativeAdditiveAxialCurl851
noncomputable section
variable (N M:ℕ+)(L:ℕ)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {Seed:Type}[Fintype Seed]
variable (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool)
local notation "Col"=>ActualOldOrdinaryNativeCol432 N
local notation "Win"=>actualOldOrdinaryNativeWindows432 N M L sites r tree

def actualOldNativeActiveColorCochain432(v:Col→ℝ)(c:Fin 3):Cochain N.val:=
  fun e=>if (e,c)∈(Win).active then v (e,c) else 0

theorem actualOldNativeActiveColorCochainTreeZero432(v:Col→ℝ)(c:Fin 3)
    (e:Link N.val)(he:tree e=true):
    actualOldNativeActiveColorCochain432 N M L sites r tree v c e=0:=by
  classical
  unfold actualOldNativeActiveColorCochain432
  have hn:(e,c)∉(Win).active:=by
    intro hp
    change (e,c)∈(Finset.univ.filter fun q:Col=>actualActiveLink sites L r tree q.1=true) at hp
    have h := (Finset.mem_filter.mp hp).2
    simp [actualActiveLink,he] at h
  simp [hn]

theorem actualOldNativeActiveColorCoordinate432(v:Col→ℝ)(e:Link N.val)(c:Fin 3)
    (he:(e,c)∈(Win).active):
    actualOldNativeActiveColorCochain432 N M L sites r tree v c e=v (e,c):=by
  simp [actualOldNativeActiveColorCochain432,he]

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeActiveColorCochainTreeZero432
#print axioms Step17Source.Occupied.Marked.actualOldNativeActiveColorCoordinate432
