import PositiveMass.FiniteWords

/-! Preserve the very same box values, limiting vacua and every further selection. -/
noncomputable section
namespace PositiveMass
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Compact LatticeDag.Ordered
variable {tr : Trajectory} {R : Renormalization tr} {D : Notes tr} {i N n B k : ℕ}
variable {z : ℕ → ℕ → Label → Test → ℂ} {w : Word} {η : ℝ}
open OrderedMass
variable {X : Notes tr} {F H : ℕ → ℕ → Word → ℂ}
variable {tr' : Trajectory} {S : Renormalization tr'} {W : Schwinger} {v : Vacua}

theorem SameCorr.swap (h : SameCorr R S) : SameCorr S R := by
  intro i k V f
  simpa only [neg_zero, neg_sub] using (h i k V f).neg

theorem SameCorr.sub (h : SameCorr R S) (p c : ℕ → ℕ) (hp : StrictMono p) (hc : StrictMono c) :
    SameCorr (R.sub p c hp hc) (S.sub p c hp hc) :=
  fun i k V f => (h (p i) k V f).comp hc.tendsto_atTop

theorem SameCorr.fixed (h : SameCorr R S) (i : ℕ) {k : ℕ} {V : Fin k → Label}
    {f : Fin k → Test} {x : ℂ} (hS : Tendsto (fun N => S.corr i N V f) atTop (𝓝 x)) :
    Tendsto (fun N => R.corr i N V f) atTop (𝓝 x) := by
  simpa only [sub_add_cancel, zero_add] using (h i k V f).add hS

theorem SameCorr.limit (h : SameCorr R S) (hs : LimitIs S W) : LimitIs R W := by
  obtain ⟨b,hb⟩ := hs
  refine ⟨b,fun k V f hf => ?_⟩
  obtain ⟨h₁,h₂⟩ := hb k V f hf
  exact ⟨h₁.mono fun i hi => h.fixed i hi,h₂⟩

theorem SameCorr.lattice (h : SameCorr R S) (hs : IsLatticeLimit S v) : IsLatticeLimit R v := by
  obtain ⟨b,hb⟩ := hs.converges
  refine ⟨⟨b,fun k V f hf => ?_⟩,hs.continues,hs.onto,hs.dim,hs.star,hs.bounded,hs.null⟩
  obtain ⟨h₁,h₂⟩ := hb k V f hf
  exact ⟨h₁.mono fun i hi => h.fixed i hi,h₂⟩

theorem SameCorr.limits (h : SameCorr R S) (p c : ℕ → ℕ) (hp : StrictMono p) (hc : StrictMono c) :
    (∀ W, LimitIs (R.sub p c hp hc) W ↔ LimitIs (S.sub p c hp hc) W) ∧
    (∀ v, IsLatticeLimit (R.sub p c hp hc) v ↔ IsLatticeLimit (S.sub p c hp hc) v) := by
  have t := h.sub p c hp hc
  exact ⟨fun _ => ⟨t.swap.limit,t.limit⟩,fun _ => ⟨t.swap.lattice,t.lattice⟩⟩

def transfer (h : SameCorr R S) (s : Selection S) : Selection R :=
  ⟨s.p,s.c,s.hp,s.hc,s.S,(h.sub s.p s.c s.hp s.hc).limit s.limit⟩

def selections (h : SameCorr R S) : Selection R ≃ Selection S where
  toFun := transfer h.swap
  invFun := transfer h
  left_inv _ := rfl
  right_inv _ := rfl

#print axioms PositiveMass.SameCorr.swap
#print axioms PositiveMass.SameCorr.sub
#print axioms PositiveMass.SameCorr.fixed
#print axioms PositiveMass.SameCorr.limit
#print axioms PositiveMass.SameCorr.lattice
#print axioms PositiveMass.SameCorr.limits
#print axioms PositiveMass.transfer
#print axioms PositiveMass.selections

end PositiveMass
end
