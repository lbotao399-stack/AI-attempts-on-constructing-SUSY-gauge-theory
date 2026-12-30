import Recon.Stmt.Torus

/-!
# `TorusTranslation` from the statements of `Stmt/Torus.lean`
-/

noncomputable section
namespace Recon.Torus
open LatticeDag LatticeDag.Split LatticeGap LatticeGap.Xi

theorem torusTranslation_of (hE : ExpectMove) (hF : FieldMove) {P : Programme} (X : Auxiliary P) : TorusTranslation X := by
  intro i N hs k V f d q hf hg
  unfold Auxiliary.corr
  conv_rhs => rw [← hE _ (fun μ => d (μ + 1))]
  congr 1
  funext U
  rw [map_list_prod, List.map_map, List.map_ofFn, List.map_ofFn]
  congr 2
  funext j
  exact hF P X i N hs (V j) (f j) d (q j) (hf j) (hg j) U

end Recon.Torus
