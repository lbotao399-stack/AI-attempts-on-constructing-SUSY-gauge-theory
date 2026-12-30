import Recovered.Limit

/-! One fixed continuum pair before all probe functions and all terminal parameters. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open XuGap.NativeStationaryInheritanceWeight947
open XuGap.ActualFiniteSU2OverlapU01 (Config Op Slot)
variable {n k : ℕ} [NeZero n] {a b r : ℝ} {s : Selection} {A : Config n}
open XuGap.ActualStationaryReflectedPair948 XuGap.ActualStationaryReflectedPairReality948
open XuGap.ActualStationaryReflectedGraphRegistration948
open XuGap.ActualStationaryReflectedPositive948
open XuGap.ActualNativePhysicalSignMatrix (FullIndex)
open XuGap.ActualNativeQuaternionicMatrix
open XuGap.ActualNativeSpectralProjection
open XuGap.ActualMagneticGraphProjector XuGap.ActualMagneticGraphClosure
variable {K : Op n} {M : Type} {E : Chart n M} {V : Data E A} {B W : ℝ}

variable {p : PatchChoice} {C : ℝ}
variable {x y : CellSpace} {h g : C(UnitBox,ℝ)} {ε : ℝ}

structure Sight (p : PatchChoice) where
  left : CellSpace
  right : CellSpace
  lines : FixedLines p.s left right
  margin : 1/32 ≤
    (continuumPair (probeBox (3^p.j) 0) (probeBox (3^p.j) Real.pi) left right).re

theorem fixed_sight (p : PatchChoice) : Nonempty (Sight p) := by
  obtain ⟨x,y,v⟩ := lines_exist p.s
  exact ⟨⟨x,y,v,(continuum_margin v p.probes).1⟩⟩

theorem paired_exists (v : registered p W A k K) :
    ∃ u w, PairedRead (physicalGraph k A K) u w := by
  obtain ⟨u,hu,w,hw,a,b,c,d,_⟩ := v.1.pair
  exact ⟨u,w,hu,hw,a,b,c,d⟩

theorem limit_basic (z : Sight p) (B : ℝ) (h g : C(UnitBox,ℝ)) (e : 0 < ε) :
    ∃ L : ℕ, ∀ i l : ℕ, L ≤ l → ∀ n : ℕ, ∀ [NeZero n], n = 32*3^i*3^l →
      ∀ A ∈ patch (reference p.s.ε n) ((n:ℝ)⁻¹^4), ∀ k : ℕ, ∀ {M : Type} {E : Chart n M},
        ∀ V : Data E A, V.pairedTerms → capped V B →
        identifies p (uniformPrice p.s B) z.left z.right h g ε A k V.raw := by
  obtain ⟨L,t⟩ := uniform_registration (p:=p) z.lines (uniformPrice p.s B) (markPrice p.s) h g e
  refine ⟨L,?_⟩
  intro i l j n _ side A q k M E V u b
  obtain ⟨w,d⟩ := t i l j n side
  exact d A q k V.raw (exactStationary (data_real u) b q w.2.2)

#print axioms XuGap.MagneticGrid.Recovered.Sight
#print axioms XuGap.MagneticGrid.Recovered.fixed_sight
#print axioms XuGap.MagneticGrid.Recovered.paired_exists
#print axioms XuGap.MagneticGrid.Recovered.limit_basic

end XuGap.MagneticGrid.Recovered
end
