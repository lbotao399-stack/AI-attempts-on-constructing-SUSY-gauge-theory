import FdGapClaim

/-!
# Actual ordinary letters, nonempty supports and chronological separation
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue InsertionEstimate WordEstimate ChiralValues
open scoped NNReal
open WordShift OsReflection GapWords
namespace FieldReconstruction
variable {T : Theory} {L : Type} {R : Alphabet L} {U : L → Prop} {h : List L → ℂ}
variable {n : ℕ} {X : Set (Fin n → E4)} {b : Word R} {f : Fin n → Test}
variable {E : Word R → T.U.smooth} {B : T.U.BorelCalculus} {C : ℝ≥0 → Word R → Word R}
variable {J : T.L →ₗ[ℂ] SchwartzMap (Fin 3 → ℝ) ℂ →ₗ[ℂ] Word R → Word R → ℂ} {A : MatrixForm T} {F : OperatorField T}

theorem ordinary_support {q : Test} (h : (∫ x, q x) = 1) : (tsupport q).Nonempty := by
  by_contra nh
  have e : ∀ x, q x = 0 := by
    intro x
    by_contra hx
    exact nh ⟨x,subset_tsupport q hx⟩
  simp [e] at h

theorem replacement : ReplacesClaim := by
  intro L R n U X f w a t r
  obtain ⟨l,k,p⟩ := r
  unfold separated
  rw [k]
  constructor
  · intro b hb
    obtain ⟨i,rfl⟩ := (List.mem_ofFn' l b).mp hb
    rw [(p i).2]
    exact ⟨(p i).1,ordinary_support (a.1 i).2.2⟩
  apply List.pairwise_ofFn.mpr
  intro i j hij
  unfold earlier
  rw [(p i).2,(p j).2]
  exact t.2 i j hij.ne

theorem word_positivity {l : Fin n → L} (e : b.val = List.ofFn l)
    {g : (Fin n → E4) → ℂ} (a : ∀ x, g x ≠ 0 → ∀ i, x i ∈ R.foot (l i))
    (x : Fin n → E4) (hx : g x ≠ 0) (i : Fin n) : 0 < x i 0 := by
  have j : l i ∈ b.val := by rw [e]; exact (List.mem_ofFn' l _).mpr ⟨i,rfl⟩
  exact (b.property.2 (l i) j).2 _ (a x hx i)

theorem cone_letters : ConeLettersClaim := by
  intro L R h U b k
  obtain ⟨n,l,g,X,H,M,e,r,c,y,t,j,o,d⟩ := k
  refine ⟨n,g,X,H,M,c,y,t,word_positivity (b := b) e r,j,o,?_⟩
  intro f a p
  obtain ⟨w,z,m,q⟩ := d f a p
  exact ⟨w,replacement U X f w a p z,m,q⟩

#print axioms FieldReconstruction.ordinary_support
#print axioms FieldReconstruction.replacement
#print axioms FieldReconstruction.word_positivity
#print axioms FieldReconstruction.cone_letters
end FieldReconstruction
