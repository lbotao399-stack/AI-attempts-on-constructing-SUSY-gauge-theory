import TransportEntry
import StationaryRows

/-!
# One or two based factors with the original winding convention
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Matrix
open scoped Matrix.L2OpNorm
open XuGap.NativePTransitions947 (Mat)
open XuGap.ActualFiniteSU2OverlapU01 (Site Config SU2 advance fundamental colorBasis)
open XuGap.ActualMagneticSignedPaths (Step)
variable {n : ℕ} [NeZero n]
open XuGap.ActualNativeStationaryRows
open XuGap.ActualNativePhysicalSignMatrix (FullIndex)
open XuGap.ActualNativeTorusWeight (torusNatDist torusShift torusNatDist_le indexNatLength torusWeight)
open XuGap.ActualNativeHaarWeights (Index)
open XuGap.ActualNativeStationaryGraph (stationaryWeight)
open XuGap.ActualNativePhysicalSignDefect (nativeRate nativeRate_nonneg)
variable {s : Selection} {A : Config n} {a C : ℝ}

def hasWinding (z : LoopSlot n) (y : Option (LoopSlot n)) : Bool :=
  z.long || (y.map LoopSlot.long).getD false

structure RootedTerm (n : ℕ) where
  coeff : ℂ
  transport : List (ColorEntry n)
  first : LoopSlot n
  second : Option (LoopSlot n)
  radius : ℕ
  long : hasWinding first second = true → n ≤ radius

def RootedTerm.eval (A : Config n) (t : RootedTerm n) : RowTerm where
  coef := coefficientAt A t.coeff t.transport
  radius := t.radius
  first := t.first.read A
  second := t.second.map (LoopSlot.read A)
  winding := hasWinding t.first t.second

theorem rooted_first (q : A ∈ patch (reference s.ε n) ((n:ℝ)⁻¹^4)) (t : RootedTerm n) :
    ‖(t.eval A).first‖ ≤ if (t.eval A).winding then 1 else chartPrice s*(n:ℝ)⁻¹^2 :=
  loop_factor q t.first _ (fun h => by simp [RootedTerm.eval,hasWinding,h])

theorem rooted_second (q : A ∈ patch (reference s.ε n) ((n:ℝ)⁻¹^4)) (t : RootedTerm n)
    (z : ℂ) (p : (t.eval A).second = some z) :
    ‖z‖ ≤ if (t.eval A).winding then 1 else chartPrice s*(n:ℝ)⁻¹^2 := by
  change t.second.map (LoopSlot.read A) = some z at p
  obtain ⟨y,e,rfl⟩ := Option.map_eq_some_iff.mp p
  exact loop_factor q y _ (fun h => by simp [RootedTerm.eval,hasWinding,e,h])

def RootedTerm.cost (a : ℝ) (t : RootedTerm n) :=
  ‖t.coeff‖ * ((1+(t.radius:ℝ))*Real.exp (a*t.radius))

def joins (i j : FullIndex n) (t : RootedTerm n) : Prop :=
  ∃ z : Index, torusShift n i.1 z = j.1 ∧ ∀ k, (z k).natAbs ≤ t.radius

theorem joins_le (i j : FullIndex n) (t : RootedTerm n) (h : joins i j t) :
    (torusNatDist n i.1 j.1:ℝ) ≤ 4*t.radius := by
  obtain ⟨z,e,b⟩ := h
  have p : indexNatLength z ≤ 4*t.radius := by
    rw [indexNatLength,Fin.sum_univ_four]
    have := b 0
    have := b 1
    have := b 2
    have := b 3
    omega
  exact_mod_cast (torusNatDist_le n i.1 j.1 z e).trans p

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.rooted_first
#print axioms XuGap.MagneticGrid.rooted_second
#print axioms XuGap.MagneticGrid.joins_le
