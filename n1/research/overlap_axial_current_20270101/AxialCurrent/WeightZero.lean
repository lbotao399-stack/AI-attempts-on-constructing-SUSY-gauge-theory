import AxialCurrent.Detector

/-! Free3 transfers a normalized nonzero vector and its first dotted variation on the same subsequence. No identification of a prescribed current at the free end is needed. -/

noncomputable section

open Filter Topology Set Function
open Complex Matrix GoT.WardLib LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel
open Recon.Free Recon.Free.Tab
open GoT GoT.Theory LatticeGap
namespace AxialCurrent

variable {T : Theory} {F : Frame freeM T}

theorem weight_zero (f : F.Free3) {x : T.L} (mem : x ∈ T.dim 7)
    (l : ∀ z : ℂˣ, T.rot (Sl2.dg z,1) x = (z:ℂ) ^ 2 • x)
    (r : ∀ z : ℂˣ, T.rot (1,Sl2.dg z) x = (z:ℂ) • x) (d : T.δb 1 x = 0) : x = 0 := by
  by_contra ne
  obtain ⟨τ,t,v,up,vn,lim⟩ := F.normal id mem ne
  have push {g : SL2 × SL2} {c : ℂ} (h : T.rot g x = c • x) :
      rotA g (inc 7 v) = c • inc 7 v := by
    have a : rt 7 g v = c • v :=
      (f.rot g 7 _ _ _ up.tendsto_atTop lim).unique
        ((lim.smul c).congr fun i => by rw [map_smul,h,smul_comm])
    rw [← inc_rot grade colour',a,map_smul]
  have hr : RW 1 (inc 7 v) := fun z => by simpa using push (r z)
  have hl : LW 2 (inc 7 v) := fun z => by simpa using push (l z)
  obtain ⟨a,ha⟩ := expand (inc_low v) hr hl
  have z : dq 7 1 v = 0 := Frame.closed_lim f up.tendsto_atTop lim
    (fun i => by rw [map_smul,d,smul_zero])
  have e := congrArg (inc 8) z
  rw [inc_dq grade colour',ha,map_smul,map_zero] at e
  rw [(smul_eq_zero.mp e).resolve_right active,zero_smul,← map_zero (inc 7)] at ha
  exact vn (inc_inj ha)

end AxialCurrent

#print axioms AxialCurrent.weight_zero
