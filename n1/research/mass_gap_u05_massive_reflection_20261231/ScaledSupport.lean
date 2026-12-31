import MassBridge.Dilation

/-! Scaling the letters preserves support in one half, gauge covariance and continuity of finite coefficients. -/
noncomputable section
namespace MassBridge
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap hiding Good
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open scoped Matrix Matrix.L2OpNorm ComplexConjugate ComplexOrder
open XuGap.ActualU2GaugeMass XuGap.ActualU1GaugeContinuityU01
open TwistedVacuum PairedWords ThermalWords BoundaryWords
open XuGap.ActualU1BlockShiftU01 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualMicroscopicRowsU01 LatticeDag.Periodic
open LatticeDag.BoundsSplit LatticeDag.OneMap
variable {n : ℕ} [NeZero n] {P Q : Config n → Obs n} {U : Config n}
variable {β u m s r t η : ℝ} {a : Fin 4} {d : ℕ}
variable {tr : Trajectory} {i N k l : ℕ} {μ : Fin 4} {δ : ℝ}
variable {D : Notes tr} {W : Fin k → Word} {z : Constants}
open LatticeMove
open XuGap.ActualU2SpinReality XuGap.ActualU1AdmittedPolarityU01
variable {c : ℂ} {X Y : Obs n}

def stretch (c : ℂ) (P : Config n → Obs n) := fun U => rescale n c (P U)

theorem good_stretch (c : ℂ) (h : P ∈ Good n) : stretch c P ∈ Good n := by
  unfold stretch
  induction h using Submodule.span_induction with
  | mem Q e =>
    obtain ⟨f,hf,w,rfl⟩ := e
    simpa only [map_smul] using good_smul hf (rescale n c w)
  | zero =>
    simpa only [Pi.zero_apply,map_zero] using good_const (0 : Obs n)
  | add x y _ _ hx hy =>
    simpa only [Pi.add_def,map_add] using (Good n).add_mem hx hy
  | smul a x _ hx =>
    simpa only [Pi.smul_def,map_smul] using (Good n).smul_mem a hx

theorem mon_scale (c : ℂ) (w : List (Slot n)) :
    rescale n c (mon w) = c^w.length • mon w := by
  induction w with
  | nil => rw [mon_nil,map_one,List.length_nil,pow_zero,one_smul]
  | cons j w ih =>
    rw [mon_cons,map_mul,dilate_slot,ih,smul_mul_smul_comm,List.length_cons,pow_succ']

theorem sites_stretch (c : ℂ) {S : Set (Site n)} (h : X ∈ localized S) :
    rescale n c X ∈ localized S := by
  induction h using Submodule.span_induction with
  | mem x e =>
    obtain ⟨l,p,rfl⟩ := e
    rw [mon_scale]
    exact (localized S).smul_mem _ (local_single p)
  | zero => rw [map_zero]; exact (localized S).zero_mem
  | add x y _ _ hx hy => rw [map_add]; exact (localized S).add_mem hx hy
  | smul a x _ hx => rw [map_smul]; exact (localized S).smul_mem a hx

theorem stretch_physical (c : ℂ) (h : Physical a P) : Physical a (stretch c P) where
  good := good_stretch c h.good
  sites U := sites_stretch c (h.sites U)
  links U V e := congrArg (rescale n c) (h.links U V e)
  gauge g U := by simp only [stretch,h.gauge g U,change_scale]

#print axioms MassBridge.stretch
#print axioms MassBridge.good_stretch
#print axioms MassBridge.mon_scale
#print axioms MassBridge.sites_stretch
#print axioms MassBridge.stretch_physical

end MassBridge
end
