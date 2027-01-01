import Paper.Step08
import B7ActualOldRatioOrderedTargetCover432

/-! Exact target Paper.Step08 cover currency, NOT a bare
gluino-side lattice. Seat(H.side j) = Site(More(H.side j)).
The actual physical selected support must be this very S;
if an upstream physical chart uses native side M, require
M=More(H.side j) and the actual support reindex. No inference
of Cost or density equality. Source-only. -/
namespace Paper.Ladder
open YM YM.CF YM.CF.Cube YM.CF.Skye YM.Lattice
open Step17Source.Occupied.Marked
open XuGap.ActualNativeFaceSelectorBall851
noncomputable section
variable {P:Setting}{m:ℕ+}{k:ℕ}(H:Ladder P m k)

theorem actualOldPaperCubesCard432(j:ℕ)(S:Finset (Seat (H.side j))):
    S.card≤H.cubes j S*((H.month.a j).B+(H.month.a j).B+1)^4:=by
  exact actualOldTargetSupportCard432 (M:=More (H.side j)) (H.month.a j).B S

theorem actualOldPaperCubesRadius432(j:ℕ)(S:Finset (Seat (H.side j)))
    (o:Seat (H.side j))(R k0:ℕ)(hR:R≤k0*(H.month.a j).B)
    (hS:∀x∈S,nativeSupDist o x≤R):
    H.cubes j S≤(k0+k0+1)^4:=by
  exact actualOldTargetHaloWitness432 (M:=More (H.side j))
    (H.month.a j).B R (H.month.a j).B_pos k0 hR S o hS

theorem actualOldPaperBudgetMassCubes432(j:ℕ)(S:Finset (Seat (H.side j)))(v:ℝ):
    (H.month.a j).mass S v=Real.exp (H.cubes j S)*v:=by
  unfold YM.RG.BudgetPoint.mass Paper.Ladder.cubes
  rw [(H.month.boot j).2.2.1,one_mul]

theorem actualOldPaperCubesUsesActualScale432(j:ℕ)(S:Finset (Seat (H.side j))):
    H.cubes j S=YM.Lattice.coverNumber (YM.Pressure.radiusB (P.expected j)) S:=by
  unfold Paper.Ladder.cubes
  rw [(H.month.boot j).2.1] <;> rfl

end
end Paper.Ladder
