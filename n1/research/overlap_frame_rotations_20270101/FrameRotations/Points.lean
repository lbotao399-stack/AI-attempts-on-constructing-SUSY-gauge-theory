import FrameRotations.Ordinary
import FixedWords.Theory

/-! The comparison of points from LatticeDag.Split.Agree applies off the diagonals. Adapt AxialCurrent.Ordinary to get the lattice facts for every smooth representative. -/

noncomputable section
open Filter Topology Function GoT LatticeGap LatticeGap.Xi
open LatticeDag LatticeDag.Split LatticeDag.ChargeWitness
namespace FrameRotations

open MagneticVacuum

open LatticeDag.BoundsSplit LatticeDag.Compact GoT.Theory LatticeDag.FieldNodes LatticeDag.NameList
open LatticeDag.Construct LatticeOpen
open LatticeDag.RingSplit.FreeModel (freeM)
open FixedWords

variable {P : Programme} {op : Selection P.R → Moves} {D : BoundsSplit.Notes P.tr}
  {X : Xi.Auxiliary P} {n : Names} {o : Ordered.Fields P}

/-- The change of variables in Agreement.move_inj, spelled out to keep the
same dependencies as the four preceding construction consumers. -/
theorem distinct_image {k : ℕ} (A B : SL2) {x z : Fin k → E4} (d : Injective x)
    (h : ∀ j, euc (z j) = A.1 * euc (x j) * B.1.transpose) : Injective z := by
  have a : IsUnit A.1 := by rw [Matrix.isUnit_iff_isUnit_det,A.2]; exact isUnit_one
  have b : IsUnit B.1.transpose := by
    rw [Matrix.isUnit_iff_isUnit_det,Matrix.det_transpose,B.2]
    exact isUnit_one
  intro i j e
  exact d (LatticeDag.Xi.euc_inj (a.mul_left_cancel (b.mul_right_cancel
    ((h i).symm.trans ((congrArg euc e).trans (h j))))))

theorem all_points (h : StagedOpen P op D X n o) (b : Comparisons P D X o)
    (ren : OneMap.Renorm X D) (choice : Energy.Choice P.tr) (li : ListConditions n)
    (q : Recon.Quarter.QuarterConditions P.R n) :
    ∀ G, Words P op o G → Geometry P op o G := by
  have g := b.basis.grid
  have mesh := Recon.latticeTranslation P.R
  have seam := seamTranslation_of_raw g (LatticeMove.seamTranslation_raw D g) ren.shift.translation
  have box := flux_formula b.basis (Energy.fluxFormula_of_half li.mirror.toMirrorNames h.fluxFormula)
  have rot := wordRotation_of_ordered b.near (h.wordRotation choice box)
  intro G w
  obtain ⟨Z, sw, sm, co₀⟩ := words_of_rotation (opsOf op) ren.fields rot (kernel b.basis seam mesh rot)
  have eq := points_unique w.words (separatedWordsO b.near sw) w.smooth sm
  have co : ∀ s k (A B : SL2), A.1 ∈ Matrix.unitaryGroup (Fin 2) ℂ →
      B.1 ∈ Matrix.unitaryGroup (Fin 2) ℂ → ∀ x x' : Fin k → E4, Injective x →
      (∀ j, euc (x' j) = A.1 * euc (x j) * B.1.transpose) → ∀ V,
      G s k x' (fun j => (opsOf op s).rot (A,B) (V j)) = G s k x V := by
    intro s k A B a u x y d z V
    rw [eq _ _ _ d,eq _ _ _ (distinct_image A B d z)]
    exact co₀ s k A B a u x y d z V
  have lr := h.latticeRotations G w choice box q.maps
  have labels := Recon.Quarter.rotationsOnLabels lr co
  have hθ : ∀ V, D.θ 0 (Symmetry.lpar V) = Symmetry.lpar (D.θ 0 V) := fun V => by
    rw [ren.reflection, ren.reflection, Symmetry.lrefl_lpar]
  have adj := adjoint_ops op G (ren.reflection 0)
  have pt := pointFunctions (Ordered.separatedWords_of_ordered b.near w.words) w.smooth ren.fields labels.full_turn
  have tr := translations_A b.basis mesh pt
  have ro := rotations_fixed b.basis mesh hθ pt adj co labels
  have rp := positivity_fixed b.basis seam mesh adj pt ro
  have bd := board_bound P ⟨opsOf op, G⟩ _ _ b.basis seam adj pt tr rp b.basis.many
  exact ⟨w, ⟨pt, tr, ro, h.derivatives G w, rp, bd⟩, labels, lr⟩

end FrameRotations

#print axioms FrameRotations.distinct_image
#print axioms FrameRotations.all_points
