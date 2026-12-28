import LocalBounds.RightBrackets
/-! In a finite field orbit the dotted Cartan action multiplies a
word by its total dotted column weight. This permits weight selection
while preserving a specified affine constraint on the original field. -/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace ComplexConjugate Matrix MatrixGroups
namespace XuGap
open Compose UniformGradient
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {z : Z} {t : ℝ}

variable {V : Type} [AddCommGroup V] [Module ℂ V]
    {A : SL2 →* (V ≃ₗ[ℂ] V)} {x y : V} {r : SL2} {P Q : ℂ → SL2} {X Y : Mat2}

def Compose.columnDegree (i : entryIndex) : ℂ :=
  if i.1 then if i.2.1 = 0 then 1 else -1 else 0

def Compose.wordDegree (w : List entryIndex) : ℂ := (w.map columnDegree).sum

theorem Compose.column_jet (g : SL2) (i : entryIndex) :
    ∃ a, complexJet (fun u => slotEntry (g * curveH u) i) a
      (columnDegree i * slotEntry g i) := by
  rcases i with ⟨b,j,k⟩
  have d := jet_add (jet_const_mul ((g:Mat2) k 0) (curve_h_tangent.2 0 j))
    (jet_const_mul ((g:Mat2) k 1) (curve_h_tangent.2 1 j))
  cases b
  · refine ⟨(g:Mat2) k 0 * conj (tangentH 0 j) + (g:Mat2) k 1 * conj (tangentH 1 j),?_⟩
    simpa [slotEntry,columnDegree,Matrix.mul_apply,Fin.sum_univ_two] using d
  · fin_cases j <;>
      exact ⟨0,by simpa [slotEntry,columnDegree,Matrix.mul_apply,Fin.sum_univ_two,
        tangentH] using jet_star d⟩

theorem Compose.weight_jet (g : SL2) (w : List entryIndex) :
    ∃ a, complexJet (fun u => entryProduct (g * curveH u) w) a
      (wordDegree w * entryProduct g w) := by
  induction w with
  | nil => exact ⟨0,by simpa [entryProduct,wordDegree] using jet_const 1⟩
  | cons i w ih =>
    obtain ⟨a,da⟩ := column_jet g i
    obtain ⟨b,db⟩ := ih
    have d := jet_mul da db
    rw [curve_h_tangent.1,mul_one] at d
    refine ⟨a * entryProduct g w + slotEntry g i * b,?_⟩
    change complexJet (fun u => slotEntry (g * curveH u) i * entryProduct (g * curveH u) w) _
      ((columnDegree i + wordDegree w) * (slotEntry g i * entryProduct g w))
    convert d using 1
    ring

variable (poly : tensorOrbits A) {n : ℕ} {w : Fin n → List entryIndex} {a : Fin n → V}

theorem Compose.orbit_weight (e : ∀ g, A g x = ∑ i, entryProduct g (w i) • a i)
    (g : SL2) : A g (rightH poly x) =
      ∑ i, entryProduct g (w i) • (wordDegree (w i) • a i) := by
  have d := change_map (generator_change poly curve_h_tangent x) (A g).toLinearMap
  simp only [LinearEquiv.coe_coe,← LinearEquiv.mul_apply,← map_mul] at d
  simp only [e] at d
  have h := change_sum Finset.univ (fun i u => entryProduct (g * curveH u) (w i) • a i)
    (fun i => (wordDegree (w i) * entryProduct g (w i)) • a i)
    (fun i => change_vector (weight_jet g (w i)).choose_spec _)
  refine (change_unique d h).trans (Finset.sum_congr rfl fun i _ => ?_)
  dsimp only
  rw [mul_comm,mul_smul]

theorem Compose.select_weight (m : ℂ) (good : V → Prop)
    (keep : ∀ y c, good y → c ≠ m → good ((m-c)⁻¹ • (rightH poly y - c • y)))
    (hx : good x) : ∃ y, good y ∧ rightH poly y = m • y := by
  classical
  obtain ⟨n,w,a,eq⟩ := poly x
  suffices aux : ∀ s : Finset (Fin n), ∀ x : V, good x → ∀ a : Fin n → V,
      (∀ g, A g x = ∑ i, entryProduct g (w i) • a i) →
      (∀ i, i ∉ s → wordDegree (w i) ≠ m → a i = 0) →
      ∃ y, good y ∧ rightH poly y = m • y by
    exact aux Finset.univ x hx a eq (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro x h a e z
    refine ⟨x,h,(A 1).injective ?_⟩
    rw [orbit_weight poly e,map_smul,e,Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h' : wordDegree (w i) = m
    · rw [h',smul_comm]
    · simp [z i (by simp) h']
  | @insert i s _ ih =>
    intro x h a e z
    by_cases hi : wordDegree (w i) = m
    · apply ih x h a e
      intro j hj hj'
      have ne : j ≠ i := by rintro rfl; exact hj' hi
      exact z _ (by simp [ne,hj]) hj'
    let c := wordDegree (w i)
    refine ih _ (keep x c h hi) (fun j => (m-c)⁻¹ • ((wordDegree (w j) - c) • a j)) ?_ ?_
    · intro g
      rw [map_smul,map_sub,orbit_weight poly e,map_smul,e,Finset.smul_sum,
        ← Finset.sum_sub_distrib,Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      module
    · intro j hj hj'
      by_cases ji : j = i
      · simp [ji,c]
      simp [z j (by simp [ji,hj]) hj']

#print axioms XuGap.Compose.column_jet
#print axioms XuGap.Compose.weight_jet
#print axioms XuGap.Compose.orbit_weight
#print axioms XuGap.Compose.select_weight
end XuGap
