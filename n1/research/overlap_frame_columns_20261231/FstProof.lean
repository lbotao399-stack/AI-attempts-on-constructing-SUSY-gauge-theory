import FstClaim
import ShcCriterion

/-!
# Recovering the original frame at every selection
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory GoT.WardLib.UnitaryMean LatticeGap LatticeDag LatticeDag.RingSplit Module
namespace FrameRotation

open LatticeDag.RingSplit.FreeModel

theorem intertwiners : IntertwinerClaim := by
  intro T M F h r
  exact exact_rotations h r

theorem compact_samples : CompactClaim := by
  intro T h N e
  obtain ⟨E⟩ := e
  letI : FiniteDimensional ℂ (T.dim N) := Module.Finite.equiv E.symm
  exact ⟨sample h N,sample_covers h N,sample_bound h N E,fun _ =>
    ⟨fun r k _ => r k.val,fun r => reconstruct _ (sample_covers h N) r⟩⟩

theorem charges : ChargeClaim := by
  intro T F h
  exact ⟨tail_nonzero Recon.freeFacts h,raise_dim Recon.freeFacts h⟩

theorem growth : GrowthClaim := by
  intro T F
  exact growth_iff F

theorem shell : ShellClaim := by
  intro T F
  exact shell_iff F

theorem frame : FrameClaim := by
  intro P
  rw [← matrix_frame]
  constructor
  · intro a s z r
    obtain ⟨F,b,c,d,e⟩ := a s z r
    refine ⟨F,?_,c,d,e⟩
    intro N k _
    obtain ⟨t,p,_,q⟩ := b N
    exact reconstruct t p q k.val
  · intro a s z r
    obtain ⟨F,b,c,d,e⟩ := a s z r
    refine ⟨F,?_,c,d,e⟩
    intro N
    obtain ⟨t,p,w,q⟩ := compact_samples r N ⟨F.J N 0⟩
    exact ⟨t,p,w,(q F).mp (recover_sample (b N))⟩

#print axioms FrameRotation.intertwiners
#print axioms FrameRotation.compact_samples
#print axioms FrameRotation.charges
#print axioms FrameRotation.growth
#print axioms FrameRotation.shell
#print axioms FrameRotation.frame
end FrameRotation
