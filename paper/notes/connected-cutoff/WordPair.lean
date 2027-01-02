import RawTheta
import PlaneIntegral

/-! # Ordered gluino tests on the two halves of the actual link field

Coefficients may depend on the boundary and on the positive edges.
The antilinear reflected coefficient is evaluated on the mirrored links,
while the spin and seam factors belong to the reflected generators.
-/
namespace Paper.Reflection
open Occupied YM.CF YM.CF.Fock YM.CF.Reflect MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder
attribute [local instance] opCStarAlgebra componentOrder
noncomputable section
variable {N : ℕ+} {ι : Type*} (cut : Lattice N) (s : Finset ι)
    (l : ι → List (Component N)) (c : ι → C(GaugeField (N*2), ℂ)) (b : Bool)

def wordPair (U : GaugeField (N*2)) : Grassmann N :=
  chord b • ((∑ i ∈ s, star (c i (mirrorFineLinks U)) •
    ((l i).map (reflectedGluino cut)).prod) * (∑ i ∈ s, c i U • word (l i)))

theorem wordPair_continuous :
    Continuous fun U => rawSource (physicalJ N) (physicalJ_skew N) (wordPair cut s l c b U) := by
  simp only [wordPair,map_smul,map_mul,map_sum]
  have hn : Continuous fun U => ∑ i ∈ s, star (c i (mirrorFineLinks U)) •
      rawSource (physicalJ N) (physicalJ_skew N) ((l i).map (reflectedGluino cut)).prod :=
    continuous_finsetSum _ fun i _ =>
      ((c i).continuous.comp (mirrorFineLinks_continuous N)).star.smul continuous_const
  have hp : Continuous fun U => ∑ i ∈ s, c i U •
      rawSource (physicalJ N) (physicalJ_skew N) (word (l i)) :=
    continuous_finsetSum _ fun i _ => (c i).continuous.smul continuous_const
  exact (continuous_const (y := chord b)).smul (hn.mul hp)

def wordCoefficient (G : GaugeField (N*2)) (i : ι) : C(GaugeField (N*2), ℂ) :=
  ⟨fun X => c i (splice G X X),
    (c i).continuous.comp ((splice_continuous G).comp (continuous_id.prodMk continuous_id))⟩

def wordBox (G : GaugeField (N*2)) : CBox (GaugeField (N*2)) (Component N) :=
  raw_combination_box s l (wordCoefficient c G)

theorem wordBox_hut (hs : ∀ i ∈ s, ∀ p ∈ l i, p ∈ timeSide N)
    (hb : ∀ i ∈ s, decide ((l i).length % 2 = 1) = b)
    (G : GaugeField (N*2)) : Hut (timeSide N) b (wordBox s l c G) :=
  raw_combination_hut s l (wordCoefficient c G) b hs hb

theorem wordCoefficient_local
    (hl : ∀ i ∈ s, ∀ U V : GaugeField (N*2),
      (∀ e ∈ boundaryEdges N ∪ positiveEdges N, U e = V e) → c i U = c i V) :
    ∀ i ∈ s, ∀ G X Y, c i (splice G X Y) = c i (splice G X X) := by
  intro i hi G X Y
  apply hl i hi
  intro e he
  rcases Finset.mem_union.mp he with h|h
  · rw [splice_boundary _ _ _ h,splice_boundary _ _ _ h]
  · rw [splice_positive _ _ _ h,splice_positive _ _ _ h]

theorem wordCoefficient_local_iff :
    (∀ i ∈ s, ∀ G X Y, c i (splice G X Y) = c i (splice G X X)) ↔
      ∀ i ∈ s, ∀ U V : GaugeField (N*2),
        (∀ e ∈ boundaryEdges N ∪ positiveEdges N, U e = V e) → c i U = c i V := by
  refine ⟨?_,wordCoefficient_local s c⟩
  intro hl i hi U V hUV
  have h (W : GaugeField (N*2))
      (hW : ∀ e ∈ boundaryEdges N ∪ positiveEdges N, U e = W e) :
      c i W = c i (splice U U U) := by
    have he : splice U U (mirrorFineLinks W) = W := by
      funext e
      have ha : e ∈ boundaryEdges N ∪ positiveEdges N ∪ negativeEdges N := by
        rw [(edge_partition N).1]
        exact Finset.mem_univ _
      rw [Finset.mem_union,Finset.mem_union] at ha
      rcases ha with (hb|hp)|hn
      · rw [splice_boundary _ _ _ hb]
        exact hW e (Finset.mem_union_left _ hb)
      · rw [splice_positive _ _ _ hp]
        exact hW e (Finset.mem_union_right _ hp)
      · rw [splice_negative _ _ _ hn,mirrorFineLinks_twice]
    have ht := hl i hi U U (mirrorFineLinks W)
    rwa [he] at ht
  exact (h U fun _ _ => rfl).trans (h V hUV).symm

theorem wordPair_splice
    (hl : ∀ i ∈ s, ∀ G X Y, c i (splice G X Y) = c i (splice G X X))
    (G X Y : GaugeField (N*2)) :
    rawSource (physicalJ N) (physicalJ_skew N) (wordPair cut s l c b (splice G X Y)) =
      chord b • (theta (reflectionUnit cut) (wordBox s l c G Y) * wordBox s l c G X) := by
  have hn : (∑ i ∈ s, star (c i (splice G Y X)) • ((l i).map (reflectedGluino cut)).prod) =
      ∑ i ∈ s, star (wordCoefficient c G i Y) • ((l i).map (reflectedGluino cut)).prod := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hl i hi]
    rfl
  have hp : (∑ i ∈ s, c i (splice G X Y) • word (l i)) =
      ∑ i ∈ s, wordCoefficient c G i X • word (l i) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hl i hi]
    rfl
  rw [wordPair,splice_mirror,hn,hp]
  exact raw_combination_tile cut s l (wordCoefficient c G) b X Y

theorem thermal_word_pair_nonneg (β : ℝ) {w : SU2 → ℝ} (hw : IsCutoff w) (hN : Even N.val)
    (hs : ∀ i ∈ s, ∀ p ∈ l i, p ∈ timeSide N)
    (hb : ∀ i ∈ s, decide ((l i).length % 2 = 1) = b)
    (hl : ∀ i ∈ s, ∀ G X Y, c i (splice G X Y) = c i (splice G X X))
    (u : ℝ) (hu : 0 ≤ u) (k : ℕ)
    (hcross : ∀ G : GaugeField (N*2), ∃ C : CSeat (GaugeField (N*2)) (Component N),
      Faced (reflectionUnit cut) (timeSide N) C ∧ ∀ X Y,
        let P := cutM (timeSide N)
        let Q := cutM (timeSide N)ᶜ
        let H := hermitianWilson cut (fermionLinks (splice G X Y))
        C (X,Y) = dg (Q*H*P) + dg (star (Q*H*P))) :
    0 ≤ ∫ U, (reflectedWeight β w cut u k U : ℂ) *
      thermalReading cut U u (wordPair cut s l c b U) ∂gaugeMeasure (N*2) :=
  thermal_paired_nonneg cut β hw hN (wordPair cut s l c b) (wordPair_continuous cut s l c b)
    (wordBox s l c) (wordBox_hut s l c b hs hb) (wordPair_splice cut s l c b hl) u hu k hcross

end
end Paper.Reflection
