import XuGap.OriginalU10ValidLinearRead851
namespace XuGap.NativeSchwartz
noncomputable section
open Set
open scoped InnerProductSpace ComplexConjugate
variable {W H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 (G:OriginalU10ValidWordChart851 W) (read:OriginalU10ValidIndex851 G→H)
 (hDense:Dense (↑(Submodule.span ℂ (Set.range read)):Set H))
include hDense in
/-- Actual original raw valid word spectators determine the same physical
vector, using their dense linear span. No new independent word fibre. -/
theorem originalU10ValidWeak_ext851 (x y:H)
    (h:∀ L:OriginalU10ValidIndex851 G,⟪read L,x⟫_ℂ=⟪read L,y⟫_ℂ):x=y:=by
  have hd : ∀ z∈Submodule.span ℂ (Set.range read),⟪z,x⟫_ℂ=⟪z,y⟫_ℂ:=by
    intro z hz
    refine Submodule.span_induction (p:=fun z _=>⟪z,x⟫_ℂ=⟪z,y⟫_ℂ) ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨L,rfl⟩;exact h L
    · simp
    · intro a b ha hb h1 h2
      rw [inner_add_left,inner_add_left,h1,h2]
    · intro c a ha h1
      rw [inner_smul_left,inner_smul_left,h1]
  have hc : IsClosed {z:H | ⟪z,x⟫_ℂ=⟪z,y⟫_ℂ}:=
    isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)
  have hAll : (Set.univ:Set H)⊆{z:H | ⟪z,x⟫_ℂ=⟪z,y⟫_ℂ}:=by
    rw [←hDense.closure_eq]
    exact closure_minimal hd hc
  apply ext_inner_left ℂ
  intro z
  exact hAll (Set.mem_univ z)
include hDense in
/-- Weak physical slab read on the same literal valid raw word basis
forces the vector prepend read used by exact raw linear extension. -/
theorem originalU10ValidPrependVector851 (K:OriginalU10ValidIndex851 G→OriginalU10ValidIndex851 G)
    (O:H→L[ℂ]H)
    (h:∀ L J:OriginalU10ValidIndex851 G,⟪read L,O (read J)⟫_ℂ=⟪read L,read (K J)⟫_ℂ):
    ∀ J,O (read J)=read (K J):=fun J=>originalU10ValidWeak_ext851 G read hDense _ _ (fun L=>h L J)
#print axioms originalU10ValidWeak_ext851
#print axioms originalU10ValidPrependVector851
end
end XuGap.NativeSchwartz
