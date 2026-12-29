import FinitePatterns

/-!
# A finite list of possible ordered curvature slots after the final color restoration
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators ComplexConjugate
open Filter Topology Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Config)
open XuGap.ActualNativeTorusWeight (Site)
open XuGap.ActualMagneticSignedPaths (Step)
open XuGap.ActualNativeStationaryRows (RowTerm)
open XuGap.ActualNativePhysicalSignMatrix (FullIndex)
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 5000

variable {m n k : ℕ} [NeZero n] [NeZero m] {a M : ℝ}
variable {Λ : Type} {i j : FullIndex n} {A : Config n}

abbrev squareAxes := {z : Fin 4 × Fin 4 // z.1 ≠ z.2}

abbrev restoredSlot (n : ℕ) :=
  (historyLink n × historyLabel n) ⊕ (Site n × Fin 3 × (squareAxes ⊕ Step))

def slotAt (u : Site n) : restoredSlot n → LoopSlot n
  | .inl (x,l) => (axialColumn u x l).2
  | .inr (x,r,.inl z) => .localSquare ((neutralSite n).symm u)
      (axialRoute u x) z.val.1 z.val.2 z.property r
  | .inr (x,r,.inr z) => .winding ((neutralSite n).symm u)
      (axialRoute u x) z r

def slotKey (p : LoopSlot n) : restoredSlot n :=
  match p with
  | .localSquare _ _ i j h r => .inr (p.site,r,.inl ⟨(i,j),h⟩)
  | .winding _ _ z r => .inr (p.site,r,.inr z)

theorem slotKey_exact (u : Site n) (p : LoopSlot n) :
    slotAt u (slotKey p) = p.atRoot u := by
  cases p <;> rfl

abbrev restoredOrder (n k : ℕ) := Fin 3 × (Fin k → restoredSlot n)

def rowAt (i j : FullIndex n) (r : restoredOrder n k) (z : ℂ) : OrderedRow n k where
  coeff := z
  transport := [attachColor i j r.1]
  mark l := slotAt i.1 (r.2 l)

def GraphPart.restored (r : GraphPart n k) :=
  ∀ i j l, ∃ u : restoredOrder n k, r.terms i j l = rowAt i j u (r.terms i j l).coeff

theorem GraphPart.start_restored (n k : ℕ) [NeZero n] : (GraphPart.start n k).restored :=
  fun _ _ l => Empty.elim l

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.slotKey_exact
#print axioms XuGap.MagneticGrid.GraphPart.start_restored
