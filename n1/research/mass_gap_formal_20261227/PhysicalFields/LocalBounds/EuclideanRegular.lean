import LocalBounds.EuclideanInduction
/-! Use only nonnegative powers of the radius before differentiating.
A cutoff derivative is still in this subspace. For a distinct
direction j it is the difference Dⱼ(Cⱼ Dᵢ f) - Dᵢ(Cⱼ Dⱼ f),
where each inner profile carries no negative power of the scale. -/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff ENat
namespace XuGap
open Compose UniformGradient
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

def Compose.euRegular : Submodule ℂ euFamilies :=
  Submodule.span ℂ {h | ∃ k g w, h = euGenerator (k+1) g w}

theorem Compose.eu_regular_generator (k : ℕ) (g : euAnnulus) (w : List euIndex) :
    euGenerator (k+1) g w ∈ euRegular :=
  Submodule.subset_span ⟨k,g,w,rfl⟩

theorem Compose.eu_regular_map (L : Module.End ℂ euFamilies)
    (gen : ∀ k g w, L (euGenerator (k+1) g w) ∈ euRegular)
    {h : euFamilies} (a : h ∈ euRegular) : L h ∈ euRegular := by
  unfold euRegular at a
  induction a using Submodule.span_induction with
  | mem h e =>
    obtain ⟨k,g,w,rfl⟩ := e
    exact gen k g w
  | zero => rw [map_zero]; exact euRegular.zero_mem
  | add _ _ _ _ x y => rw [map_add]; exact euRegular.add_mem x y
  | smul c _ _ x => rw [map_smul]; exact euRegular.smul_mem c x

theorem Compose.eu_regular_diff (i : euIndex) {h : euFamilies} (a : h ∈ euRegular) :
    euTestD i h ∈ euRegular :=
  eu_regular_map _ (fun k g w => eu_regular_generator k g (i::w)) a

theorem Compose.eu_coordinate_gen (j : euIndex) (k : ℕ) (g : euAnnulus) :
    euTestC j (euGenerator k g []) = euGenerator (k+1) (euUnitC j g) [] :=
  Subtype.ext (eu_times_seed j k g.val)

private theorem regular_minus {E : Type} [AddCommGroup E] [Module ℂ E]
    (S : Submodule ℂ E) {x y : E} (hx : x ∈ S) (hy : y ∈ S) : x - y ∈ S :=
  S.sub_mem hx hy

private theorem regular_cancel {E : Type} [AddCommGroup E] [Module ℂ E]
    (S : Submodule ℂ E) {x y : E} (hx : x + y ∈ S) (hy : y ∈ S) : x ∈ S := by
  simpa only [add_sub_cancel_right] using S.sub_mem hx hy

theorem Compose.eu_regular_times (j : euIndex) {h : euFamilies} (a : h ∈ euRegular) :
    euTestC j h ∈ euRegular := by
  refine eu_regular_map _ ?_ a
  intro k g w
  induction w with
  | nil =>
    rw [eu_coordinate_gen]
    exact eu_regular_generator _ _ _
  | cons i w ih =>
    change euTestC j (euTestD i (euGenerator (k+1) g w)) ∈ euRegular
    have hx := eu_regular_diff i ih
    rw [eu_test_commute] at hx
    split at hx
    · exact regular_cancel (E:=↥euFamilies) euRegular hx (eu_regular_generator k g w)
    · simpa only [add_zero] using hx

theorem Compose.eu_cut_difference (i j : euIndex) (ne : i ≠ j) :
    euCutJet i = euTestD j (euTestC j (euCutJet i)) -
      euTestD i (euTestC j (euCutJet j)) := by
  rw [eu_test_commute,eu_test_commute,if_pos rfl,if_neg ne,eu_test_cross j i,add_zero]
  abel

theorem Compose.eu_regular_cut (i : euIndex) : euCutJet i ∈ euRegular := by
  let j : euIndex := (!i.1,i.2)
  have ne : i ≠ j := by
    intro e
    have h : i.1 = !i.1 := congrArg Prod.fst e
    revert h
    cases i.1 <;> decide
  have base (l : euIndex) : euTestC j (euCutJet l) ∈ euRegular := by
    change euTestC j (euGenerator 0 (euUnitCut l) []) ∈ euRegular
    rw [eu_coordinate_gen]
    exact eu_regular_generator _ _ _
  rw [eu_cut_difference i j ne]
  exact regular_minus (E:=↥euFamilies) euRegular
    (eu_regular_diff j (base i)) (eu_regular_diff i (base j))

#print axioms XuGap.Compose.eu_regular_generator
#print axioms XuGap.Compose.eu_regular_map
#print axioms XuGap.Compose.eu_regular_diff
#print axioms XuGap.Compose.eu_coordinate_gen
#print axioms XuGap.Compose.eu_regular_times
#print axioms XuGap.Compose.eu_cut_difference
#print axioms XuGap.Compose.eu_regular_cut
end XuGap
