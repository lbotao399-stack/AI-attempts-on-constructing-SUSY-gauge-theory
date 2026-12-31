import LatticeCharacter.Curve
import LatticeGap.Sectors

/-! Local finiteness and the polynomial rotation law give polynomial vector orbits on one complex line. -/

noncomputable section

open Filter Topology Set Function
open GoT GoT.WardLib LatticeGap
open scoped ComplexConjugate Matrix
namespace LatticeCharacter

def powerLine (k : ℕ) (z : ℂ) : ℂ := z ^ k

def Entries (A : ℂ → SL2) : Prop :=
  ∀ i j : Fin 2, (fun z => (A z).1 i j) ∈ Submodule.span ℂ (Set.range powerLine)

theorem affine_mem (a b : ℂ) :
    (fun z : ℂ => a + z * b) ∈ Submodule.span ℂ (Set.range powerLine) := by
  let W := Submodule.span ℂ (Set.range powerLine)
  have m (k) : powerLine k ∈ W := Submodule.subset_span ⟨k,rfl⟩
  have e : (fun z : ℂ => a + z * b) = a • powerLine 0 + b • powerLine 1 := by
    funext z
    simp [powerLine,mul_comm]
  rw [e]
  exact W.add_mem (W.smul_mem _ (m _)) (W.smul_mem _ (m _))

theorem orbit {T : Theory} (d : LabelSpaces T) (r : LabelRotations T)
    {A B : ℂ → SL2} (a : Entries A) (b : Entries B) (V : T.L) :
    Curve (fun z => T.rot (A z,B z) V) := by
  obtain ⟨k,hk⟩ := d.dim_top V
  letI := d.dim_finite k
  let f (z : ℂ) := T.rot (A z,B z) V
  let g (i : Bool × Fin 2 × Fin 2) (z : ℂ) :=
    if i.1 then (A z).1 i.2.1 i.2.2 else (B z).1 i.2.1 i.2.2
  have hg (i) : g i ∈ Submodule.span ℂ (Set.range powerLine) := by
    rcases i with ⟨_ | _,i,j⟩
    · exact b i j
    · exact a i j
  have poly (ℓ : T.L →ₗ[ℂ] ℂ) :
      (fun z => ℓ (f z)) ∈ Submodule.span ℂ (Set.range powerLine) := by
    obtain ⟨p,hp⟩ := r.rot_poly V ℓ
    have e : (fun z => ℓ (f z)) = (fun z => p.eval fun i => g i z) := funext fun z => hp _ _
    rw [e]
    exact Sl2.poly_span powerLine (by funext; exact pow_zero _)
      (fun i j => funext fun z => (pow_add z i j).symm) g hg p
  obtain ⟨s,X,_,e⟩ := Sl2.vec_expand (F := f) (fun z => r.rot_dim (A z,B z) k V hk) powerLine poly
  change Curve f
  rw [funext e]
  exact Curve.expansion s X

end LatticeCharacter

#print axioms LatticeCharacter.affine_mem
#print axioms LatticeCharacter.orbit
