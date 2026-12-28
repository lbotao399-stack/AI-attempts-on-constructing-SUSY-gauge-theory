import XuGap.LeftSpinor

/-!
# Taking the finite part of one tensor expansion before choosing the direction
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}

variable [MeasurableSpace Λ] {B : SpinKinematics Z.action}
    {R : SpinSlots 1 5 →ₗ[ℂ] V} (A : SpinMultiplet C B R)
    {u : WeylPair} (hu : spinRay u 0 = 1)

variable {I : Type} {P : Separated I V}

/-- The local terms of the Euclidean angular mean, in a common finite expansion.
The remainder need only vanish against each fixed separated probe. -/
structure MeanExpansion (A : SpinMultiplet C B R) (P : Separated I V) where
  n : ℕ
  c : Fin n → ℝ → ℂ
  fields : Fin n → WeylPair →ₗ[ℂ] WeylPair →ₗ[ℂ] WeylPair →ₗ[ℂ] V
  tensor : ∀ j, A.firstTensor (fields j)
  test : WeylPair → Fin 2 → I → ℝ → ℂ
  rem : ∀ y i p, Tendsto (fun t => test y i p t -
    ∑ j, c j t • P.eval p (fields j (spinUnit i) y y)) atTop (𝓝 0)

variable {A} (D : MeanExpansion A P) (L : FinitePart)

def MeanExpansion.word (y : WeylPair) (i : Fin 2) : AngularWord P Unit where
  n := D.n
  c := D.c
  field _ j := D.fields j (spinUnit i) y y
  test _ := D.test y i
  rem _ := D.rem y i

def MeanExpansion.mean : WeylPair →ₗ[ℂ] WeylPair →ₗ[ℂ] WeylPair →ₗ[ℂ] V :=
  ∑ j, L.value (D.c j) • D.fields j

theorem MeanExpansion.covariant : A.firstTensor (D.mean L) := by
  intro g x y z
  simp only [mean,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,D.tensor _ g x y z]

theorem MeanExpansion.read (y : WeylPair) (i : Fin 2) :
    (D.word y i).part L () = D.mean L (spinUnit i) y y := by
  simp only [AngularWord.part,word,mean,LinearMap.sum_apply,LinearMap.smul_apply]

theorem MeanExpansion.contract (x y : WeylPair) :
    meanComponent L (D.word y) x = D.mean L x y y := by
  rw [meanComponent,Fin.sum_univ_two,D.read,D.read]
  conv_rhs => rw [← spinUnit_expansion x]
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply]

theorem MeanExpansion.odd (x y : WeylPair) :
    A.act B.central (meanComponent L (D.word y) x) = -meanComponent L (D.word y) x := by
  rw [D.contract,D.covariant L,B.central_matrix]
  simp [dottedMap]

theorem MeanExpansion.boost (t : ℝ) :
    A.act (B.labBoost hu t) (meanComponent L (D.word (conj u)) u) =
      (Real.exp (t*(3/2)) : ℂ) • meanComponent L (D.word (conj u)) u := by
  rw [D.contract,D.covariant L,B.lab_first hu,(B.lab_dotted hu t).1]
  simp only [map_smul,LinearMap.smul_apply,smul_smul,← Complex.ofReal_mul,← Real.exp_add]
  congr 4
  ring

#print axioms XuGap.MeanExpansion.covariant
#print axioms XuGap.MeanExpansion.read
#print axioms XuGap.MeanExpansion.contract
#print axioms XuGap.MeanExpansion.odd
#print axioms XuGap.MeanExpansion.boost

end XuGap
