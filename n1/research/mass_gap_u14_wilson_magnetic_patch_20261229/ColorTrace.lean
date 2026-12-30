import WilsonPatch.ColorPrefix

/-!
# Gauge invariance for the ordered pair on arbitrary real source arrays
-/
noncomputable section
namespace XuGap.MagneticGrid.WilsonPatch
open scoped InnerProductSpace BigOperators ComplexConjugate
set_option maxHeartbeats 1050000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 190000
open Finset Submodule Module Matrix
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config SU2 adjColor liftSpin
  chir polarity signCoeff slack advance spinJ gammaSpin)
open XuGap.ActualU1BlockShiftU01 (blockShift blockShift_mul blockShift_star
  blockShift_unitaryL blockShift_unitaryR)
open XuGap.ActualU1WilsonFrameU01
open XuGap.ActualU1AdjointAlgebraU01
variable {n m k : ℕ} {P Q : Submodule ℂ (Fields n)}


theorem wedge_entry (g : Sites n) (a : Roster (physicalPlus n) m)
    (i j : RootColor n) (w : List (Fields n)) :
    ⟪a.ket,singleMass i (singleMass j (filled w))⟫_ℂ =
      ⟪a.ket,colorPair g i (colorPair g j (filled (w.map (recolor g))))⟫_ℂ := by
  have e := fixed_bra g a (prependPair i (prependPair j w))
  rewrite [plus_load i _,plus_load j w,color_load g i _,color_load g j w] at e
  exact (congrArg (fun z => ⟪a.ket,z⟫_ℂ) (double_mass i j (filled w))).trans e

theorem color_entry (g : Sites n) (a : Roster (physicalPlus n) m)
    (b : Roster P k) (h : P.map (recolor g).toLinearMap = Q) (i j : RootColor n) :
    ⟪a.ket,singleMass i (singleMass j b.ket)⟫_ℂ =
      ⟪a.ket,colorPair g i (colorPair g j (rotated g h b).ket)⟫_ℂ := by
  have e := wedge_entry g a i j (List.ofFn b.v)
  rewrite [List.map_ofFn] at e
  exact e

theorem entry_sums (v : State n) (p q : Fin 3 → Fin 3 → State n)
    (r : (∑ i, ∑ j, p i j) = ∑ i, ∑ j, q i j) :
    (∑ i, ∑ j, ⟪v,p i j⟫_ℂ) = ∑ i, ∑ j, ⟪v,q i j⟫_ℂ := by
  exact (show (∑ i, ∑ j, ⟪v,p i j⟫_ℂ) = ⟪v,∑ i, ∑ j, p i j⟫_ℂ by
    simp only [inner_sum]).trans ((congrArg (fun t => ⟪v,t⟫_ℂ) r).trans
    (by simp only [inner_sum]))

theorem pair_traces (v : State n) (R S T : Fin 3 → Fin 3 → State n)
    (q : ∀ i j, ⟪v,R i j⟫_ℂ = ⟪v,S i j⟫_ℂ)
    (r : (∑ i, ∑ j, S i j) = ∑ i, ∑ j, T i j) :
    (∑ i, ∑ j, ⟪v,R i j⟫_ℂ) = ∑ i, ∑ j, ⟪v,T i j⟫_ℂ :=
  Eq.trans (sum_congr rfl fun i _ => sum_congr rfl fun j _ => q i j) (entry_sums v S T r)

theorem sum_by_site {X : Type} [Fintype X] (f t : X → ℝ)
    (H : (X × Fin 3) → (X × Fin 3) → ℂ) :
    (∑ i, ∑ j, (f i.1:ℂ)*(t j.1:ℂ)*H i j) =
      ∑ x, ∑ y, (f x:ℂ)*(t y:ℂ) * (∑ a, ∑ b, H (x,a) (y,b)) := by
  simp only [Fintype.sum_prod_type,Finset.mul_sum]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]

theorem bare_by_site (a b : State n) (f t : Site n → ℝ) (c : ℝ) :
    barePair a b f t c =
      (c:ℂ)^2 * ∑ x : Site n, ∑ y : Site n, (f x:ℂ)*(t y:ℂ) *
        (∑ d : Fin 3, ∑ e : Fin 3, ⟪a,singleMass (x,d) (singleMass (y,e) b)⟫_ℂ) := by
  exact congrArg (fun r => (c:ℂ)^2*r) (sum_by_site f t
    (fun i j => ⟪a,singleMass i (singleMass j b)⟫_ℂ))

#print axioms XuGap.MagneticGrid.WilsonPatch.wedge_entry
#print axioms XuGap.MagneticGrid.WilsonPatch.color_entry
#print axioms XuGap.MagneticGrid.WilsonPatch.entry_sums
#print axioms XuGap.MagneticGrid.WilsonPatch.pair_traces
#print axioms XuGap.MagneticGrid.WilsonPatch.sum_by_site
#print axioms XuGap.MagneticGrid.WilsonPatch.bare_by_site

end XuGap.MagneticGrid.WilsonPatch
