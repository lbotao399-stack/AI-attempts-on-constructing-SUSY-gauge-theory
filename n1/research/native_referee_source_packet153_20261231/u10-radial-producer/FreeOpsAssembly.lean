import RadialRawInverse

/-! Construct actual free Ops on Label from the concrete Raw producers.
The source laws below are exactly the remaining algebraic proofs
identified in the radial automorphism/frame note; no mysterious
reference object or field operator is accepted as an input. -/
noncomputable section
open LatticeGap LatticeDag LatticeDag.FieldNodes GoT
namespace LinearJets.RadialGaussian

open LinearJets.RadialRaw

structure RawProducerLaws : Prop where
  expand_bijective : Function.Bijective expandL
  expand_ideal : ∀ P, P ∈ classicalZero ↔ expandL P ∈ ordinaryZero
  expand_dim : ∀ n P, P ∈ polyDim n → expandL P ∈ polyDim n
  expand_onto_dim : ∀ n Q, Q ∈ polyDim n →
    ∃ P ∈ polyDim n, expandL P = Q
  derivative_ideal : ∀ μ Q, Q ∈ ordinaryZero → derivativeRaw μ Q ∈ ordinaryZero
  derivative_dim : ∀ μ n Q, Q ∈ polyDim n → derivativeRaw μ Q ∈ polyDim (n+2)
  rotate_ideal : ∀ A B P, P ∈ classicalZero → rotateRaw A B P ∈ classicalZero
  rotate_dim : ∀ A B n P, P ∈ polyDim n → rotateRaw A B P ∈ polyDim n
  rotate_one : rotateRaw 1 1 = AlgHom.id ℂ Raw
  rotate_comp : ∀ A B C D,
    (rotateRaw A B).comp (rotateRaw C D) = rotateRaw (A*C) (B*D)
  rotate_poly : ∀ (P : Raw) (l : Raw →ₗ[ℂ] ℂ),
    ∃ p : MvPolynomial (Bool × Fin 2 × Fin 2) ℂ,
      ∀ A B : SL2, l (rotateRaw A B P) =
        p.eval fun i => if i.1 then A.1 i.2.1 i.2.2 else B.1 i.2.1 i.2.2

def expandEquiv (L : RawProducerLaws) : Raw ≃ₗ[ℂ] Raw :=
  LinearEquiv.ofBijective expandL L.expand_bijective

def freeDerRaw (L : RawProducerLaws) (μ : Fin 4) : Module.End ℂ Raw :=
  (expandEquiv L).symm.toLinearMap.comp ((derivativeRaw μ).comp expandL)

theorem expand_der (L : RawProducerLaws) (μ : Fin 4) (P : Raw) :
    expandL (freeDerRaw L μ P) = derivativeRaw μ (expandL P) :=
  (expandEquiv L).apply_symm_apply _

theorem free_der_ideal (L : RawProducerLaws) (μ : Fin 4) {P : Raw}
    (h : P ∈ classicalZero) : freeDerRaw L μ P ∈ classicalZero := by
  apply (L.expand_ideal _).mpr
  rw [expand_der]
  exact L.derivative_ideal _ _ ((L.expand_ideal _).mp h)

theorem free_der_dim (L : RawProducerLaws) (μ : Fin 4) {n : ℕ} {P : Raw}
    (h : P ∈ polyDim n) : freeDerRaw L μ P ∈ polyDim (n+2) := by
  obtain ⟨Q,hQ,e⟩ := L.expand_onto_dim (n+2) _ (L.derivative_dim μ n _ (L.expand_dim n _ h))
  have t : freeDerRaw L μ P = Q := L.expand_bijective.1 (by rw [expand_der,e])
  rwa [t]

def cDer (L : RawProducerLaws) (μ : Fin 4) : Classical →ₗ[ℂ] Classical :=
  classicalZero.mapQ classicalZero (freeDerRaw L μ) fun _ h => free_der_ideal L μ h

theorem cDer_dim (L : RawProducerLaws) (μ : Fin 4) {n : ℕ} {x : Classical}
    (h : x ∈ labelsUpTo n) : cDer L μ x ∈ labelsUpTo (n+2) := by
  obtain ⟨P,hP,rfl⟩ := h
  exact ⟨freeDerRaw L μ P,free_der_dim L μ hP,rfl⟩

theorem cDer_labels (L : RawProducerLaws) (μ : Fin 4) {x : Classical}
    (h : x ∈ labels) : cDer L μ x ∈ labels := by
  have e : labels ≤ labels.comap (cDer L μ) :=
    iSup_le fun n _ hx => Submodule.mem_iSup_of_mem (n+2) (cDer_dim L μ hx)
  exact e h

def lDer (L : RawProducerLaws) (μ : Fin 4) : Module.End ℂ Label :=
  ((cDer L μ).comp labels.subtype).codRestrict labels fun V => cDer_labels L μ V.2

def cRot (L : RawProducerLaws) (A B : SL2) : Classical →ₗ[ℂ] Classical :=
  classicalZero.mapQ classicalZero (rotateRaw A B).toLinearMap fun _ h => L.rotate_ideal A B _ h

theorem cRot_dim (L : RawProducerLaws) (A B : SL2) {n : ℕ} {x : Classical}
    (h : x ∈ labelsUpTo n) : cRot L A B x ∈ labelsUpTo n := by
  obtain ⟨P,hP,rfl⟩ := h
  exact ⟨rotateRaw A B P,L.rotate_dim A B n _ hP,rfl⟩

theorem cRot_labels (L : RawProducerLaws) (A B : SL2) {x : Classical}
    (h : x ∈ labels) : cRot L A B x ∈ labels := by
  have e : labels ≤ labels.comap (cRot L A B) :=
    iSup_le fun n _ hx => Submodule.mem_iSup_of_mem n (cRot_dim L A B hx)
  exact e h

def lRot (L : RawProducerLaws) (A B : SL2) : Module.End ℂ Label :=
  ((cRot L A B).comp labels.subtype).codRestrict labels fun V => cRot_labels L A B V.2

theorem lRot_mk (L : RawProducerLaws) (A B : SL2) (V : Label) (P : Raw)
    (h : V.1 = classicalZero.mkQ P) :
    (lRot L A B V).1 = classicalZero.mkQ (rotateRaw A B P) := by
  change cRot L A B V.1 = _
  rw [h]
  rfl

def labelRotGroup (L : RawProducerLaws) : SL2 × SL2 →* Module.End ℂ Label where
  toFun g := lRot L g.1 g.2
  map_one' := by
    ext V
    obtain ⟨P,hP⟩ := LatticeDag.Symmetry.exists_raw V
    apply Subtype.ext
    change (lRot L 1 1 V).1 = V.1
    rw [lRot_mk L _ _ _ _ hP,L.rotate_one,AlgHom.id_apply,hP]
  map_mul' := by
    intro g h
    ext V
    obtain ⟨P,hP⟩ := LatticeDag.Symmetry.exists_raw V
    apply Subtype.ext
    change (lRot L (g.1*h.1) (g.2*h.2) V).1 =
      (lRot L g.1 g.2 (lRot L h.1 h.2 V)).1
    rw [lRot_mk L _ _ _ _ hP,lRot_mk L _ _ _ _ (lRot_mk L _ _ _ _ hP)]
    rw [← L.rotate_comp]
    rfl

theorem label_rot_poly (L : RawProducerLaws) (V : Label) (l : Label →ₗ[ℂ] ℂ) :
    ∃ p : MvPolynomial (Bool × Fin 2 × Fin 2) ℂ,
      ∀ A B : SL2, l (lRot L A B V) =
        p.eval fun i => if i.1 then A.1 i.2.1 i.2.2 else B.1 i.2.1 i.2.2 := by
  obtain ⟨P,hP⟩ := LatticeDag.Symmetry.exists_raw V
  obtain ⟨l',hl⟩ := l.exists_extend
  obtain ⟨p,hp⟩ := L.rotate_poly P (l'.comp classicalZero.mkQ)
  refine ⟨p,fun A B => ?_⟩
  have t := DFunLike.congr_fun hl (lRot L A B V)
  change l' (lRot L A B V).1 = l (lRot L A B V) at t
  rw [← t,lRot_mk L _ _ _ _ hP]
  exact hp A B

/-- Actual Ops assembly. Native E4 coordinate μ corresponds to old
lattice coordinate μ−1 modulo 4. -/
def freeOps (L : RawProducerLaws) : Ops where
  star := starLabel
  rot := labelRotGroup L
  der μ := lDer L (μ-1)
  star_dim _ _ h := star_dim h
  der_dim μ _ _ h := cDer_dim L (μ-1) h
  rot_dim g _ _ h := cRot_dim L g.1 g.2 h
  rot_poly := label_rot_poly L

#print axioms LinearJets.RadialGaussian.free_der_ideal
#print axioms LinearJets.RadialGaussian.free_der_dim
#print axioms LinearJets.RadialGaussian.labelRotGroup
#print axioms LinearJets.RadialGaussian.label_rot_poly
#print axioms LinearJets.RadialGaussian.freeOps
end LinearJets.RadialGaussian
