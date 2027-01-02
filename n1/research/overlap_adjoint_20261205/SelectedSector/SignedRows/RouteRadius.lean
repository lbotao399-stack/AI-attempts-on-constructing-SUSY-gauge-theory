import SignedRows.RoutePosition

/-! Every stored positive link on a walk has its anchor and both endpoints within the charged length of the walk. This includes a backward first step. -/
namespace XuGap.SignedRows
noncomputable section
open scoped BigOperators
open GroupedPaths ActualFiniteSU2OverlapU01 ActualNativeSignedRootedPredictor851
  ActualNativePathEdit948 ActualNativeCanonicalLiftPath851 ActualNativeGroupedPathPrice851
  ActualCanonicalCovariantProduct851 ActualStoredFaceSelectorPrice851
open ActualNativeFaceSelectorBall851 hiding Site
variable {m : ℕ} [NeZero m]

local instance : BEq Step := instBEqOfDecidableEq

theorem route_radius (x : Site m) (p : List Step) :
    nativeSupDist (anchor x) (anchor (endSigned x p)) ≤ p.length := by
  classical
  refine Nat.find_min' (existsRadius _ _) ⟨signedNet p, route_site x p, ?_⟩
  intro i
  unfold signedNet
  rw [abs_sub_le_iff]
  exact ⟨(sub_le_self _ (Int.natCast_nonneg _)).trans (Int.ofNat_le.mpr List.count_le_length),
    (sub_le_self _ (Int.natCast_nonneg _)).trans (Int.ofNat_le.mpr List.count_le_length)⟩

theorem link_prefix (x : Site m) (p : List Step) (l : Link m)
    (hl : l ∈ actualRouteReads x p) :
    ∃ q r : List Step, q.length ≤ p.length ∧ r.length ≤ p.length ∧
      endSigned x q = l.1 ∧ endSigned x r = advance l.1 l.2 := by
  induction p generalizing x with
  | nil => simp [actualRouteReads] at hl
  | cons s p ih =>
    rw [actualRouteReads,List.mem_cons] at hl
    rcases hl with rfl|t
    · cases s with
      | inl j => exact ⟨[],[Sum.inl j],by simp,by simp,rfl,rfl⟩
      | inr j => exact ⟨[Sum.inr j],[],by simp,by simp,rfl,(advance_retreat _ _).symm⟩
    obtain ⟨q,r,u,v,a,b⟩ := ih (stepEnd x s) t
    exact ⟨s::q,s::r,Nat.succ_le_succ u,Nat.succ_le_succ v,a,b⟩

theorem link_radius (x : Site m) (p : List Step) (l : Link m)
    (hl : l ∈ actualRouteReads x p) :
    nativeSupDist (anchor x) (anchor l.1) ≤ p.length ∧
    nativeSupDist (anchor x) (anchor (advance l.1 l.2)) ≤ p.length := by
  obtain ⟨q,r,u,v,a,b⟩ := link_prefix x p l hl
  exact ⟨by rw [← a]; exact (route_radius _ _).trans u,
    by rw [← b]; exact (route_radius _ _).trans v⟩

end
end XuGap.SignedRows
#print axioms XuGap.SignedRows.route_radius
#print axioms XuGap.SignedRows.link_prefix
#print axioms XuGap.SignedRows.link_radius
