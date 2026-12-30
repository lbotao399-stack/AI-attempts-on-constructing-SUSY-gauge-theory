import SignedRows.RouteRadius

/-! Connected covers of actual stored walks by the native torus balls. One additional center pays for a whole segment of the radius in fine steps. -/
namespace XuGap.SignedRows
noncomputable section
open scoped BigOperators
open GroupedPaths ActualFiniteSU2OverlapU01 ActualNativeSignedRootedPredictor851
  ActualNativePathEdit948 ActualNativeCanonicalLiftPath851 ActualNativeGroupedPathPrice851
  ActualCanonicalCovariantProduct851 ActualStoredFaceSelectorPrice851
open ActualNativeFaceSelectorBall851 hiding Site
variable {m : ℕ} [NeZero m]

def covered (b : ℕ) (centers : List (Site m)) (x : Site m) :=
  ∃ y ∈ centers, anchor x ∈ actualSiteBall b (anchor y)

structure walkCover (b : ℕ) (x : Site m) (p : List Step) (centers : List (Site m)) : Prop where
  size : centers.length * b ≤ p.length
  chain : (x::centers).IsChain (fun u v => nativeSupDist (anchor u) (anchor v) ≤ b)
  finish : covered b (x::centers) (endSigned x p)
  links : ∀ l ∈ actualRouteReads x p, covered b (x::centers) l.1 ∧
    covered b (x::centers) (advance l.1 l.2)

omit [NeZero m] in
theorem covered.cons {b : ℕ} {xs : List (Site m)} {x : Site m}
    (c : covered b xs x) (y : Site m) : covered b (y::xs) x := by
  obtain ⟨z,hz,h⟩ := c
  exact ⟨z,List.mem_cons_of_mem _ hz,h⟩

theorem short_cover {b : ℕ} (x : Site m) (p : List Step) (h : p.length ≤ b) :
    walkCover b x p [] := by
  refine ⟨by simp,List.isChain_singleton _,⟨x,by simp,distInBall _ _ _
    ((route_radius x p).trans h)⟩,?_⟩
  intro l hl
  have e := link_radius x p l hl
  exact ⟨⟨x,by simp,distInBall _ _ _ (e.1.trans h)⟩,⟨x,by simp,distInBall _ _ _ (e.2.trans h)⟩⟩

theorem append_cover {b : ℕ} {x : Site m} {p q : List Step} {xs : List (Site m)}
    (h : p.length = b) (c : walkCover b (endSigned x p) q xs) :
    walkCover b x (p++q) (endSigned x p::xs) := by
  constructor
  · rw [List.length_cons,List.length_append,add_mul,one_mul,h,add_comm]
    exact Nat.add_le_add_left c.size _
  · exact List.isChain_cons_cons.mpr ⟨(route_radius x p).trans h.le,c.chain⟩
  · rw [endSigned_append]
    exact c.finish.cons x
  · intro l hl
    rw [routeReads_append] at hl
    rcases List.mem_append.mp hl with a|a
    · have e := link_radius x p l a
      exact ⟨⟨x,by simp,distInBall _ _ _ (e.1.trans h.le)⟩,
        ⟨x,by simp,distInBall _ _ _ (e.2.trans h.le)⟩⟩
    exact ⟨(c.links l a).1.cons x,(c.links l a).2.cons x⟩

theorem cover_walk (b : ℕ) (hb : 0 < b) (x : Site m) (p : List Step) :
    ∃ xs, walkCover b x p xs := by
  by_cases e : p.length ≤ b
  · exact ⟨[], short_cover x p e⟩
  have k : (p.take b).length = b := by rw [List.length_take,min_eq_left (le_of_not_ge e)]
  obtain ⟨xs,h⟩ := cover_walk b hb (endSigned x (p.take b)) (p.drop b)
  exact ⟨_, by simpa only [List.take_append_drop] using append_cover k h⟩
termination_by p.length
decreasing_by rw [List.length_drop]; omega

end
end XuGap.SignedRows
#print axioms XuGap.SignedRows.covered
#print axioms XuGap.SignedRows.walkCover
#print axioms XuGap.SignedRows.covered.cons
#print axioms XuGap.SignedRows.short_cover
#print axioms XuGap.SignedRows.append_cover
#print axioms XuGap.SignedRows.cover_walk
