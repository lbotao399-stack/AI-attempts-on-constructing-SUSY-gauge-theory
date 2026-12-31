import SectorGap.Intertwiner
import SectorGap.Scalar

/-!
# Opposite condensates separate the field representations

The scalar reading alone obstructs a nonzero bounded weak intertwiner.
The same argument applies to unrelated probability spaces once the
physical labels, their involution and their vacuum readings are matched.
-/

noncomputable section
open scoped InnerProductSpace ComplexConjugate
open GoT GoT.Theory LatticeGap MeasureTheory LocalCommutant
open ContinuousLinearMap (adjoint adjoint_inner_left adjoint_adjoint)

namespace SectorGap.Intertwiner

variable {T S : Theory} {L : Type} {r : L → T.L} {s : L → S.L}

theorem separate (h : SYM T) (g : SYM S) (σ : L → L)
    (tr : ∀ V, T.star (r V) = r (σ V)) (ts : ∀ V, S.star (s V) = s (σ V))
    (or₁ : Function.Surjective r) (or₂ : Function.Surjective s)
    (V : L) (f : Test) (hc : HasCompactSupport f)
    (ne : ⟪(T.Ω : T.H), (T.field (r V) f T.Ω : T.H)⟫_ℂ ≠
      ⟪(S.Ω : S.H), (S.field (s V) f S.Ω : S.H)⟫_ℂ)
    (B : T.H →L[ℂ] S.H) (b : Weak T S r s B) : B = 0 := by
  obtain ⟨c,e⟩ := b.vacuum h g or₁
  obtain ⟨d,k⟩ := (b.reverse g σ tr ts).vacuum g h or₂
  rw [adjoint_adjoint] at k
  have dc : conj c = d := by
    have a := adjoint_inner_left B (T.Ω : T.H) (S.Ω : S.H)
    rw [← e, ← k, inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K,
      inner_self_eq_norm_sq_to_K, h.vacuum_norm, g.vacuum_norm] at a
    simpa using a
  have a := b V f (cj f) hc (cj_apply f) T.Ω (omega_mem T) S.Ω (omega_mem S)
  rw [← adjoint_inner_left B, ← e, ← k, inner_smul_left, inner_smul_right, dc,
    ← g.field_star (s V) f (cj f) (cj_apply f)] at a
  have z : d = 0 := by
    by_contra nd
    exact ne (mul_left_cancel₀ nd a)
  exact b.zero h g or₁ (by rw [← k,z,zero_smul])

end SectorGap.Intertwiner

namespace SectorGap

/-- All bounded weak intertwiners between distinct readings vanish.
No translation covariance of those operators is imposed. -/
def SeparatedRepresentations (v : Vacua) (A : Set v.Λ) (u : v.Λ → ℂ) : Prop :=
  ∀ a ∈ A, ∀ d ∈ A, u a ≠ u d → ∀ B : (v.T a).H →L[ℂ] (v.T d).H,
    Intertwiner.Weak (v.T a) (v.T d) (v.read a) (v.read d) B → B = 0

theorem different_sectors {v : Vacua} {σ : Label → Label} {A : Set v.Λ} {z : v.Λ → ℂ}
    {V : Label} {b : ℂ}
    (law : ∀ a ∈ A, InSector v σ a ∧ SYM (v.T a) ∧ Value (v.T a) (z a) ∧
      v.read a V = b • (v.T a).φ) :
    SeparatedRepresentations v A (fun a => b * z a) := by
  obtain ⟨f,hf⟩ := exists_shrinks 0
  have u (a) (p : a ∈ A) :
      ⟪((v.T a).Ω : (v.T a).H),
        ((v.T a).field (v.read a V) (f 0) (v.T a).Ω : (v.T a).H)⟫_ℂ = b * z a := by
    obtain ⟨_,_,value,read⟩ := law a p
    rw [read,map_smul,LinearMap.smul_apply,LinearMap.smul_apply,Submodule.coe_smul,
      inner_smul_right,value (f 0),(hf 0).2.1,mul_one]
  intro a ha d hd ne
  obtain ⟨i,h,_⟩ := law a ha
  obtain ⟨j,g,_⟩ := law d hd
  exact Intertwiner.separate (r := v.read a) (s := v.read d) h g σ
    i.star j.star i.onto j.onto V (f 0) (LatticeGap.Zero.shr_supp hf 0)
    (by rw [u a ha,u d hd]; exact ne)

end SectorGap
#print axioms SectorGap.Intertwiner.separate
#print axioms SectorGap.different_sectors
