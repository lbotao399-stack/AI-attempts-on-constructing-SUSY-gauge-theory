import ActualFirstRawHardLinearRead432
import ActualFirstLocalCanonicalGradient432

/-! Literal injective local cover rectangle on the actual physical
fine torus. The scalar potential is defined by a true canonical
lift, extended arbitrarily (zero) outside that rectangle. Exact
physical endpoints and unit step displacement are used. This is
not a global gradient projection or replacement of toron modes. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativePathEdit948
variable {K:ℕ+}

/-- Physical cover translation, retaining signed integer coordinates
before its authorized reduction to the actual periodic lattice. -/
def actualPhysicalCoverPoint432 (root:Paper.Lattice K)(d:LiftVector):Paper.Lattice K:=
  fun μ=>root μ+(d μ:ZMod K.val)

abbrev ActualPhysicalCoverRectLift432 (R:ℕ):Type:=
  {d:LiftVector // ∀μ,|d μ|≤(R:ℤ)}

/-- Exact injectivity of the bounded actual cover rectangle; true
physical side larger than twice the coordinate radius is essential. -/
theorem actualPhysicalCoverRect_injective432 (root:Paper.Lattice K)(R:ℕ)
    (hside:2*R<K.val):
    Function.Injective (fun d:ActualPhysicalCoverRectLift432 R=>
      actualPhysicalCoverPoint432 root d.val):=by
  intro a b h
  apply Subtype.ext
  funext μ
  have hh:(a.val μ:ZMod K.val)=(b.val μ:ZMod K.val):=
    add_left_cancel (congrFun h μ)
  have hdiv:(K.val:ℤ)∣a.val μ-b.val μ:=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hh
  have ha:=abs_le.mp (a.property μ)
  have hb:=abs_le.mp (b.property μ)
  have hsideZ:(2:ℤ)*(R:ℤ)<K.val:=by exact_mod_cast hside
  have hz:a.val μ-b.val μ=0:=by
    by_cases hp:0≤a.val μ-b.val μ
    · exact Int.eq_zero_of_dvd_of_nonneg_of_lt hp (by omega) hdiv
    · have hn:0≤-(a.val μ-b.val μ):=by omega
      have ht:-(a.val μ-b.val μ)<(K.val:ℤ):=by omega
      have hzero:=Int.eq_zero_of_dvd_of_nonneg_of_lt hn ht (dvd_neg.mpr hdiv)
      omega
  exact sub_eq_zero.mp hz

/-- Every actual path signed coordinate net has magnitude bounded
by its own literal retained length. This bounds all swap prefixes
in the physical rectangle, including repeated visits. -/
theorem actualSignedNet_abs_le_length432 (p:List Step)(μ:Fin 4):
    |signedNet p μ|≤(p.length:ℤ):=by
  unfold signedNet
  have hp:(p.count (.inl μ):ℤ)≤p.length:=by exact_mod_cast List.count_le_length
  have hn:(p.count (.inr μ):ℤ)≤p.length:=by exact_mod_cast List.count_le_length
  rw [abs_le]
  constructor <;> omega

/-- One true signed step on the actual physical torus is addition
of its original signed unit lift. -/
theorem actualPhysicalCoverPoint_step432 (root:Paper.Lattice K)(d:LiftVector)(s:Step):
    actualPhysicalCoverPoint432 root (fun μ=>d μ+actualSignedStepLift432 s μ)=
      actualOccupiedPaperEnd (actualPhysicalCoverPoint432 root d) s:=by
  funext μ
  rcases s with i|i <;> by_cases h:μ=i <;>
    simp [actualPhysicalCoverPoint432,actualOccupiedPaperEnd,actualSignedStepLift432,
      Paper.unitStep,Pi.single_apply,Int.cast_add,Pi.add_apply,Pi.sub_apply,h] <;> ring

/-- Exact actual signed route endpoint equals its full signed net
reduced into the real torus, not an inferred shortest representative. -/
theorem actualPhysicalRouteEndCover432 (root:Paper.Lattice K)(p:List Step):
    actualOccupiedPaperRouteEnd root p=
      actualPhysicalCoverPoint432 root (signedNet p):=by
  induction p generalizing root with
  | nil=>funext μ; simp [actualOccupiedPaperRouteEnd,actualPhysicalCoverPoint432,signedNet]
  | cons s p ih=>
    have hs:∀μ,signedNet [s] μ=actualSignedStepLift432 s μ:=by
      intro μ
      rw [←actualCanonicalRouteUnitStep432 s,canonicalRoute_net]
    have hnet:∀μ,signedNet (s::p) μ=actualSignedStepLift432 s μ+signedNet p μ:=by
      intro μ
      have h:=signedNet_append [s] p μ
      rw [hs] at h
      exact h
    rw [actualOccupiedPaperRouteEnd,ih]
    have hroot:actualOccupiedPaperEnd root s=
        actualPhysicalCoverPoint432 root (actualSignedStepLift432 s):=by
      have h:=actualPhysicalCoverPoint_step432 root 0 s
      simpa [actualPhysicalCoverPoint432] using h.symm
    rw [hroot]
    funext μ
    simp [actualPhysicalCoverPoint432,hnet,Int.cast_add] <;> ring

theorem actualPhysicalCanonicalEndCover432 (root:Paper.Lattice K)(d:LiftVector):
    actualOccupiedPaperRouteEnd root (canonicalRoute d)=actualPhysicalCoverPoint432 root d:=by
  rw [actualPhysicalRouteEndCover432]
  congr 1
  funext μ
  exact canonicalRoute_net d μ

/-- The actual local scalar on the true physical torus, defined by
its unique bounded cover lift where present. Outside values are
irrelevant because the original finite predictor reads must lie
inside; they are assigned zero simply to apply gradient covariance. -/
def actualPhysicalCoverPotential432 (A:ActualPhysicalFlatPotential432 K)
    (root:Paper.Lattice K)(R:ℕ)(x:Paper.Lattice K)(c:Fin 3):ℝ:=
  if h:∃d:ActualPhysicalCoverRectLift432 R,actualPhysicalCoverPoint432 root d.val=x then
    actualPhysicalLinearPathRead432 A c root (canonicalRoute (Classical.choose h).val)
  else 0

theorem actualPhysicalCoverPotential_at432 (A:ActualPhysicalFlatPotential432 K)
    (root:Paper.Lattice K)(R:ℕ)(hside:2*R<K.val)(d:ActualPhysicalCoverRectLift432 R)(c:Fin 3):
    actualPhysicalCoverPotential432 A root R (actualPhysicalCoverPoint432 root d.val) c=
      actualPhysicalLinearPathRead432 A c root (canonicalRoute d.val):=by
  let h:∃u:ActualPhysicalCoverRectLift432 R,
      actualPhysicalCoverPoint432 root u.val=actualPhysicalCoverPoint432 root d.val:=⟨d,rfl⟩
  unfold actualPhysicalCoverPotential432
  rw [dif_pos h]
  have hu:=actualPhysicalCoverRect_injective432 root R hside (Classical.choose_spec h)
  rw [hu]

/-- Exact local gradient at a stored positive edge whose two actual
endpoints have certified lifts in the same bounded rectangle. -/
theorem actualPhysicalCoverGradient_at432 (A:ActualPhysicalFlatPotential432 K)
    (root:Paper.Lattice K)(R:ℕ)(hside:2*R<K.val)(d d':ActualPhysicalCoverRectLift432 R)
    (i:Fin 4)(c:Fin 3)
    (hd':d'.val=fun μ=>d.val μ+actualSignedStepLift432 (.inl i) μ):
    actualPhysicalGradient432 (actualPhysicalCoverPotential432 A root R)
      ((actualPhysicalCoverPoint432 root d.val,i),c)=
    actualPhysicalLinearPathRead432 A c root (canonicalRoute d'.val)-
      actualPhysicalLinearPathRead432 A c root (canonicalRoute d.val):=by
  have he:actualPhysicalCoverPoint432 root d'.val=
      actualPhysicalCoverPoint432 root d.val+Paper.unitStep i:=by
    rw [hd',actualPhysicalCoverPoint_step432]
    rfl
  unfold actualPhysicalGradient432
  rw [←he,actualPhysicalCoverPotential_at432 A root R hside d' c,
    actualPhysicalCoverPotential_at432 A root R hside d c]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualPhysicalCoverRect_injective432
#print axioms Step17Source.Occupied.Marked.actualPhysicalCanonicalEndCover432
#print axioms Step17Source.Occupied.Marked.actualPhysicalCoverPotential_at432
#print axioms Step17Source.Occupied.Marked.actualPhysicalCoverGradient_at432
