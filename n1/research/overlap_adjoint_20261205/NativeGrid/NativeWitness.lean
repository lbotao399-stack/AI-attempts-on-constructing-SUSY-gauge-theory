import GraphEntry
import DiracKernel
import PairedReading

/-!
# The sampled graph has exactly four missing columns and an oriented reading
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Matrix Submodule Module
open XuGap.ActualFiniteSU2OverlapU01 (Config Op Site Slot)
open XuGap.ActualNativePhysicalSignMatrix (FullIndex)
open XuGap.ActualMagneticGraphProjector XuGap.ActualMagneticGraphClosure
open XuGap.ActualMagneticGraphInverse (geomTail)
variable {n : ℕ} [NeZero n] {D W : ℝ} {U : Config n}
variable {G : Matrix (FullIndex n) (FullIndex n) ℂ}
variable {s : Selection} {k K : ℕ} {c B : ℝ}

def sampledC (k : ℕ) (U : Config n) (G : Matrix (FullIndex n) (FullIndex n) ℂ) : Op n :=
  pullMatrix (graphC (occupiedNative k (seam U)) G)

/-- All operators in the conclusions are evaluated at the given links.
The determinant is the single compression of H+C in paired frames. -/
structure Witness (s : Selection) (c : ℝ) (k K : ℕ) (U : Config n)
    (G : Matrix (FullIndex n) (FullIndex n) ℂ) (F : Op n) : Prop where
  formula : F = terminalGraph k U G
  idempotent : F*F=F
  hermitian : Fᴴ=F
  range : occupied F = LinearMap.range (onFields (sampledH k (seam U) + sampledC k U G))
  rank : finrank ℂ (occupied F) + 4 = 6*n^4
  kernel : LinearMap.ker (bandDirac F) = missing F
  four : finrank ℂ (missing F) = 4
  opposite : ∀ y ∈ (physicalPlus n)ᗮ, s.ε/(96*n)*‖y‖ ≤ ‖y-onFields F y‖
  reduced : ∀ u ∈ (missing F)ᗮ, s.ε/(192*n)*‖u‖ ≤ ‖bandDirac F u‖
  compression : captures F K
  pair : measuredPair (missing F) physicalJ K
  signed : ∃ B, ∃ d : Band U B, d.H = sampledH k (seam U) ∧ d.C₀ = sampledC k U G ∧
    d.width = k ∧ d.F = F ∧ ∃ m, ∃ T : Reading d m, Nonempty (Ordered T) ∧
      m + 4 = 6*n^4 ∧ T.D.det = (T.D.det.re:ℂ) ∧ (c/(n:ℝ)) ^ (6*n^4-4) ≤ T.D.det.re

theorem band_idempotent (d : Band U B) : d.F*d.F = d.F :=
  (graph_exact_weighted_closure d.w d.hw d.hd d.ht d.hs d.H d.C₀ d.hh d.hH d.hc d.ch
    d.A d.b d.ha d.hb d.hb' d.hHr d.hHc d.hCr d.hCc).2.1

theorem native_frames (p : 0 ≤ D) (h : loops (seam U) (D*(n:ℝ)⁻¹^2))
    (t : nativeTime D W n) (r : Stationary G W)
    (a : ready s (totalPrice D W) n K) (q : U ∈ patch (reference s.ε n) ((n:ℝ)⁻¹^4))
    (k : ℕ) :
    ∃ m, ∃ T : Reading (sampledBand k p h t r) m, Nonempty (Ordered T) := by
  refine reading_exists _ (native_pair s a _ q).2.2.2.1 ?_
  have d : 0 ≤ D*(n:ℝ)⁻¹^2 := by positivity
  have b := loss_ready t
  exact native_commute (occupied_real d h (by linarith only [b]) k)

theorem native_witness (p : 0 ≤ D) (h : loops (seam U) (D*(n:ℝ)⁻¹^2))
    (t : nativeTime D W n) (r : Stationary G W)
    (a : ready s (totalPrice D W) n K) (q : U ∈ patch (reference s.ε n) ((n:ℝ)⁻¹^4))
    (hc : 0 < c) (small : 192*c ≤ s.ε) (k : ℕ) :
    Witness s c k K U G (terminalGraph k U G) := by
  let d := sampledBand k p h t r
  have f : terminalGraph k U G = d.F := terminal_graph k p h t r
  obtain ⟨ran,rank,four,_,_,_,pair,_⟩ := native_pair s a d q
  obtain ⟨ker,low,opp⟩ := dirac_estimates s a d q
  obtain ⟨m,T,⟨b⟩⟩ := native_frames p h t r a q k
  obtain ⟨_,sgn,det⟩ := ordered_volume s a q hc small T b
  have len := reading_size d T
  rw [f]
  exact ⟨f.symm,band_idempotent d,(band_graph d).2.2.1,ran,rank,ker,four,opp,low,
    (band_estimates s a d q).2.1,pair,_,d,rfl,rfl,rfl,rfl,m,T,⟨b⟩,
      (congrArg (fun x => x+4) len.symm).trans rank,sgn,det⟩

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.band_idempotent
#print axioms XuGap.MagneticGrid.native_frames
#print axioms XuGap.MagneticGrid.native_witness
