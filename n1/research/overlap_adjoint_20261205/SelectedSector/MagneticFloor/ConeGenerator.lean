import SelectedSector.ConeHeat
import SelectedSector.ConeTest

/-! Complete one square on the two interiors in the product
algebra. Products of channel operators need not commute. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] {s : Set B}

theorem cone_square (L R : B) {t : ℝ} (ht : 0 < t) :
    t⁻¹ • ((1 + t • L) * (1 + t • R)) =
      t⁻¹ • (1:B) + (L + R + t • (L*R)) := by
  rw [add_mul,one_mul,mul_add,mul_one,smul_mul_assoc,mul_smul_comm,
    smul_add,smul_add,smul_add,inv_smul_smul₀ ht.ne',inv_smul_smul₀ ht.ne',
    inv_smul_smul₀ ht.ne']
  abel

variable [CompleteSpace B]

theorem cone_generator (one : (1:B) ∈ s) (mul : ∀ a ∈ s, ∀ b ∈ s, a*b ∈ s)
    {L R : B} (pair : ∀ t > (0:ℝ), (1 + t • L) * (1 + t • R) ∈ s)
    {C : B × B} (cross : C ∈ coneWords (conePair s)) {u : ℝ} (hu : 0 ≤ u) :
    NormedSpace.exp ℝ (u • ((L+R,L+R) + C)) ∈ closure (coneWords (conePair s)) := by
  apply cone_corrected (cone_pair_one one) (cone_pair_mul mul) (q := (L*R,L*R)) _ hu
  intro t ht
  let a := (1 + t • L) * (1 + t • R)
  have ha : (a,a) ∈ conePair s := ⟨pair _ ht,Or.inl rfl⟩
  have he : t⁻¹ • (a,a) + C = t⁻¹ • (1 : B × B) + ((L+R,L+R) + C + t • (L*R,L*R)) := by
    have hs : t⁻¹ • (a,a) = t⁻¹ • (1:B × B) + ((L+R,L+R) + t • (L*R,L*R)) :=
      congrArg (fun z : B => (z,z)) (cone_square L R ht)
    rw [hs]
    abel
  rw [← he]
  exact cone_add (cone_smul (inv_pos.mpr ht).le (cone_atom ha)) cross

theorem pair_evolution (one : (1:B) ∈ s) (mul : ∀ a ∈ s, ∀ b ∈ s, a*b ∈ s)
    {L R : B} (pair : ∀ t > (0:ℝ), (1 + t • L) * (1 + t • R) ∈ s)
    {C : B × B} (cross : C ∈ coneWords (conePair s)) {u : ℝ} (hu : 0 ≤ u)
    (F G : B →L[ℝ] ℂ) (test : ∀ z ∈ s, ‖G z‖ ≤ (F z).re) :
    ‖G (NormedSpace.exp ℝ (u • (L+R+C.2)))‖ ≤
      (F (NormedSpace.exp ℝ (u • (L+R+C.1)))).re := by
  have he := cone_pair_test F G test (cone_generator one mul pair cross hu)
  let z := u • ((L+R,L+R)+C)
  change ‖G (RingHom.snd B B (NormedSpace.exp ℝ z))‖ ≤
    (F (RingHom.fst B B (NormedSpace.exp ℝ z))).re at he
  rw [NormedSpace.map_exp ℝ (RingHom.snd B B) continuous_snd,
    NormedSpace.map_exp ℝ (RingHom.fst B B) continuous_fst] at he
  exact he

#print axioms XuGap.SelectedSector.cone_square
#print axioms XuGap.SelectedSector.cone_generator
#print axioms XuGap.SelectedSector.pair_evolution
end XuGap.SelectedSector
