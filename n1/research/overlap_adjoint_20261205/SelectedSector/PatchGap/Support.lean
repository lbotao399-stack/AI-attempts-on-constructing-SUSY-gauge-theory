import PatchGap.Predictor

/-! All pair and connector reads are included before evaluating the field. The unrooted formulation eliminates preliminary gauge paths from the value. A larger selector can still retain those paths. -/
namespace XuGap.PatchGap
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 PhysicalWindows
open scoped Matrix.Norms.Operator
open NormedSpace
variable {n : ℕ}

open ActualNativeAdditiveAxialCurl851 ActualNativeLocalGapRow851
variable [NeZero n]

open ActualNativeSignedRootedPredictor851 ActualNativeGeneratedFlatGap851
variable {S J : Type} [Fintype S] [Fintype J]
variable {T K I : Type} [Fintype T] [Fintype K] [Fintype I]
variable (p : Predictor n S T J K I) (V : Config n) (z : Coordinate n)

def Predictor.links : Finset (Link n) :=
  allPairReads p.l.site p.l.route ∪ allPairReads p.r.site p.r.route ∪
    Finset.univ.biUnion fun i => (pathReads (p.l.site (p.b.left i)) (p.conn i)).toFinset

def Predictor.crossing (tree : List Step) :=
  crossingReads p.l.site p.r.site p.l.route p.r.route p.b.r p.b.left p.conn tree

theorem Predictor.sub_crossing (tree : List Step) : p.links ⊆ p.crossing tree :=
  Finset.subset_union_left

theorem Fan.support (f : Fan n S J) (x y : S) (j : J) :
    possible (f.list x y j) ⊆ allPairReads f.site f.route := by
  intro e he
  rw [possible,list,letters_reads,List.mem_toFinset] at he
  exact pairRead_mem _ _ _ _ _ _ he

theorem Predictor.left_read (x y : S) (j : J) : possible (p.l.list x y j) ⊆ p.links :=
  (p.l.support x y j).trans (Finset.subset_union_left.trans Finset.subset_union_left)

theorem Predictor.right_read (x y : T) (j : K) : possible (p.r.list x y j) ⊆ p.links :=
  (p.r.support x y j).trans (Finset.subset_union_right.trans Finset.subset_union_left)

theorem Predictor.connector_read (i : I) : possible (p.run i) ⊆ p.links := by
  intro e he
  rw [possible,run,letters_reads] at he
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,he⟩)

theorem Predictor.none (h : z.1 ∉ p.links) : p.diff V z = 0 := by
  have a (x y : S) (j : J) := word_zero V z _ (fun hx => h (p.left_read x y j hx))
  have b (x y : T) (j : K) := word_zero V z _ (fun hx => h (p.right_read x y j hx))
  have d (i : I) := word_zero V z _ (fun hx => h (p.connector_read i hx))
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext x y
    simp [diff,Fan.variation,a]
  · funext x y
    simp [diff,Fan.variation,b]
  exact funext d

theorem Predictor.read_zero (h : z.1 ∉ p.links) (c : Fin 3) : p.read V c z = 0 := by
  rw [read,← Bond.row_apply,p.none V z h,map_zero]

end
end XuGap.PatchGap
#print axioms XuGap.PatchGap.Predictor.links
#print axioms XuGap.PatchGap.Predictor.crossing
#print axioms XuGap.PatchGap.Predictor.sub_crossing
#print axioms XuGap.PatchGap.Fan.support
#print axioms XuGap.PatchGap.Predictor.left_read
#print axioms XuGap.PatchGap.Predictor.right_read
#print axioms XuGap.PatchGap.Predictor.connector_read
#print axioms XuGap.PatchGap.Predictor.none
#print axioms XuGap.PatchGap.Predictor.read_zero
