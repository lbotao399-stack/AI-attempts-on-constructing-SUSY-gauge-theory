import XuGap.CoreSymmetry

/-!
# Extracting one parity from a finite field expansion
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap


variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H}
variable [CompleteSpace H] (G : Grading D)

def Grading.project (p : Bool) : Module.End ℂ (Module.End ℂ D) where
  toFun a := (2:ℂ)⁻¹ • (a + if p then -(G.core*a*G.core) else G.core*a*G.core)
  map_add' a b := by
    rw [mul_add,add_mul]
    cases p <;> simp only [if_true,Bool.false_eq_true,if_false,neg_add,smul_add] <;> abel
  map_smul' c a := by
    rw [mul_smul_comm,smul_mul_assoc,RingHom.id_apply]
    cases p <;> simp only [if_true,Bool.false_eq_true,if_false,← smul_neg,← smul_add] <;>
      rw [smul_comm]

theorem Grading.decompose {a : Module.End ℂ D} {q : Bool}
    (h : G.core*a*G.core = if q then -a else a) (p : Bool) :
    G.project p a = if p = q then a else 0 := by
  change (2:ℂ)⁻¹ • (a + if p then -(G.core*a*G.core) else G.core*a*G.core) = _
  rw [h]
  cases p <;> cases q <;> simp [← two_smul ℂ,inv_smul_smul₀]

theorem CoreField.grade_twice {A : CoreField D} {p : Bool}
    (h : A.Homogeneous G p) : G.core*A.act*G.core = if p then -A.act else A.act := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change G.sign (A.act (G.core x)) = _
  rw [h]
  cases p <;> simp [Grading.output,G.involution]

variable {ι : Type} {R : UnitResolution H} {F : ContinuumFields R ι}
    {O W : Set Momentum} {p q : Bool}


theorem LocalPolynomial.many {α : Type} (s : Finset α) (f : α → Module.End ℂ R.smooth)
    (hf : ∀ i ∈ s, LocalPolynomial F O p (f i)) :
    LocalPolynomial F O p (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero _
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact .add (hf a (Finset.mem_insert_self _ _)) (ih fun i hi =>
      hf i (Finset.mem_insert_of_mem hi))

theorem LocalPolynomial.project_sum (p : Bool) (c : ι →₀ ℂ) (u : SpaceTest)
    (hc : HasCompactSupport ⇑u) (hs : tsupport u ⊆ O) :
    LocalPolynomial F O p (F.grade.project p
      (c.sum (fun j d => d • (F.smear j u).act))) := by
  rw [Finsupp.sum,map_sum]
  apply LocalPolynomial.many
  intro j _
  rw [map_smul,F.grade.decompose (CoreField.grade_twice _ (F.odd_even j u)) p]
  apply LocalPolynomial.scale
  split
  · subst p
    exact .basic _ _ hc hs
  exact .zero _

#print axioms XuGap.Grading.decompose
#print axioms XuGap.CoreField.grade_twice
#print axioms XuGap.LocalPolynomial.many
#print axioms XuGap.LocalPolynomial.project_sum

end XuGap
