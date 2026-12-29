import Mathlib.Data.Complex.Module
import Mathlib.LinearAlgebra.ExteriorAlgebra.OfAlternating
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.Data.Matrix.Mul

/-! Canonical centered exterior source transfer in the literal dual-exterior coordinates
of OriginalMeasure.Occupied.SourceExterior. No Pfaffian division or chosen low rank.
An actual coarse row is pulled to the finer source by the same signed wave-adjusted
matrix S. This Core imports no rebuilt U02 closure. -/
noncomputable section
open scoped BigOperators
namespace XuGap.OriginalCanonicalRGSource851
abbrev Test (I : Type) := I → ℂ
abbrev Bra (I : Type) := ExteriorAlgebra ℂ (Test I)
abbrev Ket (I : Type) := Module.Dual ℂ (Bra I)
variable {I J K : Type}

def pullRows [Fintype J] (S : Matrix J I ℂ) : Test J →ₗ[ℂ] Test I where
  toFun f := fun i => ∑ j, f j * S j i
  map_add' f g := by
    funext i
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c f := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    rfl

def canonical (P : Test J →ₗ[ℂ] Test I) (F : Ket I) : Ket J :=
  F.comp (ExteriorAlgebra.map P).toLinearMap

theorem canonical_empty (P : Test J →ₗ[ℂ] Test I) (F : Ket I) :
    canonical P F 1 = F 1 := by simp [canonical]

theorem canonical_blade (P : Test J →ₗ[ℂ] Test I) (F : Ket I) {d : ℕ}
    (f : Fin d → Test J) :
    canonical P F (ExteriorAlgebra.ιMulti ℂ d f) =
      F (ExteriorAlgebra.ιMulti ℂ d (P ∘ f)) := by
  change F (ExteriorAlgebra.map P (ExteriorAlgebra.ιMulti ℂ d f)) = _
  rw [ExteriorAlgebra.map_apply_ιMulti]

theorem canonical_comp (P : Test J →ₗ[ℂ] Test I) (Q : Test K →ₗ[ℂ] Test J)
    (F : Ket I) : canonical Q (canonical P F) = canonical (P.comp Q) F := by
  apply LinearMap.ext
  intro a
  change F (ExteriorAlgebra.map P (ExteriorAlgebra.map Q a)) =
    F (ExteriorAlgebra.map (P.comp Q) a)
  rw [← ExteriorAlgebra.map_comp_map Q P]
  rfl

theorem canonical_smul (c : ℂ) (P : Test J →ₗ[ℂ] Test I) (F : Ket I) :
    canonical P (c • F) = c • canonical P F := by rfl

theorem pullRows_apply [Fintype J] (S : Matrix J I ℂ) (f : Test J) (i : I) :
    pullRows S f i = ∑ j, f j * S j i := rfl

theorem pullRows_mul [Fintype J] [Fintype K] (S : Matrix J I ℂ) (T : Matrix K J ℂ) :
    (pullRows S).comp (pullRows T) = pullRows (T * S) := by
  apply LinearMap.ext
  intro f
  funext i
  simp only [LinearMap.comp_apply, pullRows_apply,Matrix.mul_apply,Finset.sum_mul,
    Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

theorem canonical_composed_rows [Fintype J] [Fintype K]
    (S : Matrix J I ℂ) (T : Matrix K J ℂ) (F : Ket I) :
    canonical (pullRows T) (canonical (pullRows S) F) =
      canonical (pullRows (T * S)) F := by
  rw [canonical_comp,pullRows_mul]

/-- Original right contraction against the literal bilinear source covector.
Under a rectangular row pullback, its covector must be pulled too; there is no
independent replacement by the canonical coarse contact. -/
def right (ℓ : Module.Dual ℂ (Test I)) (a : Bra I) : Bra I :=
  CliffordAlgebra.contractRight (Q := (0 : QuadraticForm ℂ (Test I))) a ℓ

theorem right_natural (P : Test J →ₗ[ℂ] Test I) (ℓ : Module.Dual ℂ (Test I))
    (a : Bra J) :
    right ℓ (ExteriorAlgebra.map P a) =
      ExteriorAlgebra.map P (right (ℓ.comp P) a) := by
  induction a using CliffordAlgebra.right_induction with
  | algebraMap c =>
    simp [right,AlgHom.commutes]
  | add a b ha hb =>
    simp only [right,map_add,LinearMap.add_apply] at ha hb ⊢
    rw [ha,hb]
  | mul_ι u a ih =>
    change right ℓ (ExteriorAlgebra.map P (a * ExteriorAlgebra.ι ℂ u)) =
      ExteriorAlgebra.map P (right (ℓ.comp P) (a * ExteriorAlgebra.ι ℂ u))
    rw [map_mul,ExteriorAlgebra.map_apply_ι]
    change CliffordAlgebra.contractRight (ExteriorAlgebra.map P a *
      CliffordAlgebra.ι (0 : QuadraticForm ℂ (Test I)) (P u)) ℓ = _
    unfold right at ih ⊢
    rw [CliffordAlgebra.contractRight_mul_ι,CliffordAlgebra.contractRight_mul_ι,
      map_sub,map_smul,map_mul,ih,ExteriorAlgebra.map_apply_ι]
    rfl

def oneContact (t : ℂ) (ℓ m : Module.Dual ℂ (Test I)) (a : Bra I) : Bra I :=
  a - t • right ℓ (right m a)

theorem oneContact_natural (P : Test J →ₗ[ℂ] Test I) (t : ℂ)
    (ℓ m : Module.Dual ℂ (Test I)) (a : Bra J) :
    oneContact t ℓ m (ExteriorAlgebra.map P a) =
      ExteriorAlgebra.map P (oneContact t (ℓ.comp P) (m.comp P) a) := by
  unfold oneContact
  rw [right_natural P m,right_natural P ℓ,map_sub,map_smul]

structure ContactPair (I : Type) where
  t : ℂ
  left : Module.Dual ℂ (Test I)
  right : Module.Dual ℂ (Test I)

def ContactPair.pull (p : ContactPair I) (P : Test J →ₗ[ℂ] Test I) : ContactPair J :=
  ⟨p.t,p.left.comp P,p.right.comp P⟩

def contactWord : List (ContactPair I) → Bra I → Bra I
  | [],a => a
  | p::ps,a => oneContact p.t p.left p.right (contactWord ps a)

theorem contactWord_natural (P : Test J →ₗ[ℂ] Test I) (ps : List (ContactPair I))
    (a : Bra J) : contactWord ps (ExteriorAlgebra.map P a) =
      ExteriorAlgebra.map P (contactWord (ps.map fun p=>p.pull P) a) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [contactWord,List.map_cons,ContactPair.pull]
    rw [ih,oneContact_natural]
    rfl

theorem contactWord_empty (ps : List (ContactPair I)) : contactWord ps 1 = 1 := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [contactWord,ih,oneContact,right]

/-- Direct finite raw-contact transported reading, with the same scalar weight
and the original complete ordered list of physical pair contractions. -/
theorem weighted_contact_read (P : Test J →ₗ[ℂ] Test I) (ps : List (ContactPair I))
    (F : Ket I) (c : ℂ) (a : Bra J) :
    (c • F) (contactWord ps (ExteriorAlgebra.map P a)) =
      canonical P (c • F) (contactWord (ps.map fun p=>p.pull P) a) := by
  rw [contactWord_natural]
  rfl

end XuGap.OriginalCanonicalRGSource851
end
#print axioms XuGap.OriginalCanonicalRGSource851.canonical_empty
#print axioms XuGap.OriginalCanonicalRGSource851.canonical_blade
#print axioms XuGap.OriginalCanonicalRGSource851.canonical_composed_rows
#print axioms XuGap.OriginalCanonicalRGSource851.canonical_smul
#print axioms XuGap.OriginalCanonicalRGSource851.right_natural
#print axioms XuGap.OriginalCanonicalRGSource851.contactWord_natural
#print axioms XuGap.OriginalCanonicalRGSource851.contactWord_empty
#print axioms XuGap.OriginalCanonicalRGSource851.weighted_contact_read
