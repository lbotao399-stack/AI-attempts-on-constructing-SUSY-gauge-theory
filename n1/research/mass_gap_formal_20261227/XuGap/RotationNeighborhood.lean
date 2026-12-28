import XuGap.RotationClosed

/-!
# A rotation near the identity has a lift near the identity
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal SchwartzMap Pointwise
namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {L : Type} [Group L] [TopologicalSpace L] {S : JointSpectrum H}
    {A : LorentzAction S L} {E j : ℝ} {R : Spatial ≃ₗᵢ[ℝ] Spatial} {g : L}

theorem LorentzAction.rotation_difference (A : LorentzAction S L)
    {T : rotations} {a : ℝ × ℝ} {g h : L}
    (hg : A.momentum g = spatialTurn (rotationEquiv T))
    (hh : A.momentum h = spatialTurn (rotationEquiv (turnAfter T a))) :
    A.momentum (g⁻¹*h) = spatialTurn (capTurn a.1 a.2).symm := by
  funext p
  have k : A.momentum h p = A.momentum g (spatialTurn (capTurn a.1 a.2).symm p) := by
    rw [hh,hg]
    rfl
  rw [A.productMomentum,k,A.inverse_momentum]

variable [IsTopologicalGroup L] [SigmaCompactSpace L] (A : LorentzAction S L)

theorem LorentzAction.rotation_interior (hc : ∀ p, Continuous fun g => A.momentum g p)
    {V : Set L} (hv : V ∈ 𝓝 (1:L)) (hcl : IsClosed V) :
    ∃ g : L, (interior (A.rotationSet (g • V))).Nonempty := by
  classical
  letI : CompleteSpace rotations := rotations_closed.completeSpace_coe
  letI : Nonempty rotations := ⟨asRotation (capTurn 0 0) (capTurn_det 0 0)⟩
  obtain ⟨s,hc',hs⟩ : ∃ s : Set L, s.Countable ∧ ⋃ g ∈ s, g • V = univ :=
    countable_cover_nhds_of_sigmaCompact fun _ => by simpa
  letI : Countable s := hc'.to_subtype
  let K : ℕ → Set L := compactCovering L
  let F : ℕ × s → Set rotations := fun p => A.rotationSet (K p.1 ∩ (p.2:L) • V)
  obtain ⟨⟨n,g⟩,ht⟩ : ∃ i, (interior (F i)).Nonempty := by
    apply nonempty_interior_of_iUnion_of_closed
    · exact fun i => A.rotationSet_closed hc
        ((isCompact_compactCovering L i.1).inter_right (hcl.smul (i.2:L)))
    apply eq_univ_iff_forall.mpr
    intro T
    obtain ⟨g,hg⟩ := A.rotation _ (rotationEquiv_det T)
    obtain ⟨n,hn⟩ := exists_mem_compactCovering g
    obtain ⟨u,hu,hm⟩ := exists_set_mem_of_union_eq_top s _ hs g
    exact mem_iUnion.mpr ⟨(n,⟨u,hu⟩),g,⟨hn,hm⟩,hg⟩
  refine ⟨g.val,ht.mono (interior_mono ?_)⟩
  rintro T ⟨z,hz,hT⟩
  exact ⟨z,hz.2,hT⟩

theorem LorentzAction.small_rotation (hc : ∀ p, Continuous fun g => A.momentum g p)
    {U : Set L} (hu : U ∈ 𝓝 (1:L)) :
    ∀ᶠ a : ℝ × ℝ in 𝓝 (0,0), ∃ g ∈ U,
      A.momentum g = spatialTurn (capTurn a.1 a.2).symm := by
  obtain ⟨V,hv,hcl,hs,hm⟩ := exists_closed_nhds_one_inv_eq_mul_subset hu
  obtain ⟨z,T,hT⟩ := A.rotation_interior hc hv hcl
  obtain ⟨g,hg,hg'⟩ := (show T ∈ A.rotationSet (z • V) from interior_subset hT)
  have ht : A.rotationSet (z • V) ∈ 𝓝 (turnAfter T (0,0)) := by
    rw [turnAfter_zero]
    exact mem_interior_iff_mem_nhds.mp hT
  filter_upwards [(turnAfter_cont T).eventually ht] with a ha
  obtain ⟨l,hl,hl'⟩ := (show turnAfter T a ∈ A.rotationSet (z • V) from ha)
  refine ⟨g⁻¹*l,hm ?_,A.rotation_difference hg' hl'⟩
  obtain ⟨x,hx,rfl⟩ := hg
  obtain ⟨y,hy,rfl⟩ := hl
  change (z*x)⁻¹ * (z*y) ∈ V*V
  rw [mul_inv_rev,mul_assoc,inv_mul_cancel_left]
  exact Set.mul_mem_mul (hs ▸ inv_mem_inv.mpr hx) hy

#print axioms XuGap.LorentzAction.rotation_difference
#print axioms XuGap.LorentzAction.rotation_interior
#print axioms XuGap.LorentzAction.small_rotation

end XuGap
