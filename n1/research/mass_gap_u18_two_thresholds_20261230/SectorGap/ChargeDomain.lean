import SectorGap.RealCharges

/-!
# The common domain is the finite first energy moment

Bounded first moments of the cut vectors characterize membership in
all four adjoint domains, including the converse implication. On that
domain the finite moments converge and the four graph norms determine
the limit. The same projections work for all four components.
-/

noncomputable section
open Filter XuGap
open scoped InnerProductSpace LinearPMap Topology

namespace SectorGap.Charges

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S : JointSpectrum H} {L ι : Type} [Group L] [TopologicalSpace L]
  (X : ContinuumSector S L ι)

def phase (b : Bool) : ℂ := if b then Complex.I else 1

def normSum (y : Fin 2 → Bool → H) : ℝ :=
  ∑ i, (‖y i false‖ ^ 2 + ‖y i true‖ ^ 2)

/-- Simultaneous evaluation on the four maximal self-adjoint domains. -/
def Graph (x : H) (y : Fin 2 → Bool → H) : Prop :=
  ∀ i b, ∃ h : x ∈ (op X.fields.susy i (phase b))†.domain,
    (op X.fields.susy i (phase b))† ⟨x,h⟩ = y i b

def cutVector (n : ℕ) (x : H) : S.resolution.smooth :=
  X.energy.core (Nat.cast_nonneg n) x

def cutEnergy (n : ℕ) (x : H) : ℝ :=
  (⟪cutVector X n x,X.fields.susy.P 0 (cutVector X n x)⟫_ℂ).re

def cutValues (n : ℕ) (x : H) (i : Fin 2) (b : Bool) : H :=
  axis X.fields.susy i (phase b) (cutVector X n x)

theorem cut_cost (n : ℕ) (x : H) :
    normSum (cutValues X n x) = 8 * cutEnergy X n x :=
  cost X.fields.susy (cutVector X n x)

theorem restrict {x : H} {y : Fin 2 → Bool → H} (a : Graph X x y)
    (n : ℕ) (i : Fin 2) (b : Bool) :
    cutValues X n x i b = S.cut n (y i b) := by
  obtain ⟨hx,e⟩ := a i b
  have k := Essential.project X.fields.susy.dense (symmetric X.fields.susy i (phase b))
    (S.cut n) (S.cut_band n).hermitian (S.cut_band n).idem
    (X.energy.domain n (Nat.cast_nonneg _)) (preserve X i (phase b) n (Nat.cast_nonneg _))
    ⟨x,hx⟩
  rw [e] at k
  exact k

/-- The simultaneous graph core, including convergence of the energy
form at every vector in the common domain. -/
theorem limit {x : H} {y : Fin 2 → Bool → H} (a : Graph X x y) :
    Tendsto (fun n => (cutVector X n x : H)) atTop (𝓝 x) ∧
    (∀ i b, Tendsto (fun n => cutValues X n x i b) atTop (𝓝 (y i b))) ∧
    Tendsto (fun n => 8 * cutEnergy X n x) atTop (𝓝 (normSum y)) := by
  have k (i : Fin 2) (b : Bool) :
      Tendsto (fun n => cutValues X n x i b) atTop (𝓝 (y i b)) :=
    (S.cut_tendsto _).congr (fun n => (restrict X a n i b).symm)
  refine ⟨S.cut_tendsto x,k,?_⟩
  simp_rw [← cut_cost]
  exact tendsto_finset_sum Finset.univ fun i _ =>
    ((k i false).norm.pow 2).add ((k i true).norm.pow 2)

theorem bounded {x : H} {y : Fin 2 → Bool → H} (a : Graph X x y)
    (n : ℕ) : 8 * cutEnergy X n x ≤ normSum y := by
  have k (i : Fin 2) (b : Bool) : ‖cutValues X n x i b‖^2 ≤ ‖y i b‖^2 := by
    rw [restrict X a]
    exact pow_le_pow_left₀ (norm_nonneg _) (X.energy.core_contract (Nat.cast_nonneg n) _) 2
  rw [← cut_cost]
  exact Finset.sum_le_sum fun i _ => add_le_add (k i false) (k i true)

private theorem one_le (y : Fin 2 → Bool → H) (i : Fin 2) (b : Bool) :
    ‖y i b‖^2 ≤ normSum y := by
  have a : ‖y i b‖^2 ≤ ‖y i false‖^2 + ‖y i true‖^2 := by
    cases b
    · exact le_add_of_nonneg_right (sq_nonneg _)
    · exact le_add_of_nonneg_left (sq_nonneg _)
  exact a.trans (Finset.single_le_sum
    (f := fun j => ‖y j false‖^2 + ‖y j true‖^2)
    (fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ i))

theorem domain (x : H) :
    (∃ y, Graph X x y) ↔ ∃ B : ℝ, ∀ n, cutEnergy X n x ≤ B := by
  constructor
  · rintro ⟨y,a⟩
    exact ⟨normSum y / 8,fun n => by linarith [bounded X a n]⟩
  rintro ⟨B,h⟩
  have k (i : Fin 2) (b : Bool) : x ∈ (op X.fields.susy i (phase b))†.domain := by
    refine Essential.domain_of_bound (symmetric _ _ _) (fun n => cutVector X n x)
      (S.cut_tendsto x) (Real.sqrt (8 * B)) (fun n => ?_)
    apply Real.le_sqrt_of_sq_le
    refine (one_le (cutValues X n x) i b).trans ?_
    rw [cut_cost]
    exact mul_le_mul_of_nonneg_left (h n) (by norm_num)
  exact ⟨fun i b => (op X.fields.susy i (phase b))† ⟨x,k i b⟩,fun i b => ⟨k i b,rfl⟩⟩

/-- On the core the maximal graphs agree with the original actions. -/
theorem core (v : S.resolution.smooth) :
    Graph X v (fun i b => (axis X.fields.susy i (phase b) v : H)) := by
  intro i b
  have a := (essential X i (phase b)).2.1
  exact ⟨a.1 v.property,(LinearPMap.apply_comp_inclusion a v).symm⟩

end SectorGap.Charges

#print axioms SectorGap.Charges.limit
#print axioms SectorGap.Charges.domain
#print axioms SectorGap.Charges.core
