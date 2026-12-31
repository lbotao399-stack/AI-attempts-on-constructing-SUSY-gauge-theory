import SeaMeasured.Native

/-! Count both orders in a periodic cube, including wrap, with no small-radius restriction. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaMeasured

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
open SeaTranslations
open SeaFilter
open SeaWidths SeaGeometry
open SeaZero
open SeaRatio
open SeaMoment
open SeaLocal
open SeaIsotropy
open SeaChiral
variable {n : ℕ} [NeZero n] {ι : Type*} (I : Finset ι) (e : ι → Route n) (b : ℕ)
def offsets (n b : ℕ) [NeZero n] : Finset (Site n) :=
  Finset.univ.image fun u : Fin 4 → Fin (2*b+1) =>
    makeSite fun i => ((u i).val : Fin n) - (b : Fin n)

def neighbours (j k : ι) : Prop :=
  (e k).tip - (e j).tip ∈ offsets n b ∧ (e j).tip - (e k).tip ∈ offsets n b

theorem cube_count (n b : ℕ) [NeZero n] : (offsets n b).card ≤ (2*b+1)^4 := by
  unfold offsets
  apply Finset.card_image_le.trans
  simp [Fintype.card_fun]

def UniqueTips : Prop :=
  ∀ j ∈ I, ∀ k ∈ I, (e j).root = (e k).root → (e j).tip = (e k).tip → j = k

theorem geometry (h : UniqueTips I e) :
    SeaMeasured.Geometry I (fun j => (e j).root) (neighbours e b)
      ((2*(b:ℝ)+1)^4) ((n:ℝ)^4) := by
  refine ⟨fun _ _ _ _ q => And.symm q,?_,?_⟩
  · intro i _
    let S := I.filter fun j => (e i).root = (e j).root ∧ neighbours e b i j
    have p : S.card ≤ (offsets n b).card := by
      refine Finset.card_le_card_of_injOn (fun j => (e j).tip - (e i).tip)
        (fun j hj => (Finset.mem_filter.mp hj).2.2.1) ?_
      intro j aj k ak g
      obtain ⟨sj,rj,_⟩ := Finset.mem_filter.mp aj
      obtain ⟨sk,rk,_⟩ := Finset.mem_filter.mp ak
      exact h j sj k sk (rj.symm.trans rk) (sub_left_inj.mp g)
    have m : (S.card:ℝ) ≤ (2*(b:ℝ)+1)^4 := by exact_mod_cast p.trans (cube_count n b)
    convert m using 3
    ext j
    simp [S]
  · intro i _
    let S := I.filter fun j => (e i).root = (e j).root
    have p : S.card ≤ (Finset.univ : Finset (Site n)).card := by
      refine Finset.card_le_card_of_injOn (fun j => (e j).tip) (fun _ _ => Finset.mem_univ _) ?_
      intro j aj k ak g
      obtain ⟨sj,rj⟩ := Finset.mem_filter.mp aj
      obtain ⟨sk,rk⟩ := Finset.mem_filter.mp ak
      exact h j sj k sk (rj.symm.trans rk) g
    have v : (Finset.univ : Finset (Site n)).card = n^4 := by simp [Site];ring
    rw [v] at p
    have m : (S.card:ℝ) ≤ (n:ℝ)^4 := by exact_mod_cast p
    convert m using 3
    ext j
    simp [S]

#print axioms XuGap.SeaMeasured.offsets
#print axioms XuGap.SeaMeasured.neighbours
#print axioms XuGap.SeaMeasured.cube_count
#print axioms XuGap.SeaMeasured.UniqueTips
#print axioms XuGap.SeaMeasured.geometry

end XuGap.SeaMeasured
