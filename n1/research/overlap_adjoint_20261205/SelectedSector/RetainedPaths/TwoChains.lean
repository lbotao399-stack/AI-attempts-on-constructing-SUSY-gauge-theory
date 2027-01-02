import SignedRows.LongPrice
import SignedRows.ClassSupport

/-! The two chains start at one physical site. Count that common ball only once, including for zero terms and stationary paths. -/
namespace XuGap.RetainedPaths
noncomputable section
open scoped BigOperators
open SignedRows
open GroupedPaths ActualFiniteSU2OverlapU01 ActualNativeSignedRootedPredictor851
  ActualNativePathEdit948 ActualNativeCanonicalLiftPath851 ActualNativeGroupedPathPrice851
  ActualCanonicalCovariantProduct851 ActualStoredFaceSelectorPrice851
open ActualNativeFaceSelectorBall851 hiding Site
variable {m : ℕ} [NeZero m] {Ω : Type} {α χ : ℝ} {b : ℕ}
  {U : Ω → Config m} {x y : Site m}

structure chains (m : ℕ) [NeZero m] where
  left : List (Site m)
  right : List (Site m)

def stay : chains m := ⟨[],[]⟩

def chains.size (z : chains m) := 1+z.left.length+z.right.length

def chains.hits (z : chains m) (b : ℕ) (x y : Site m) :=
  covered b (x::z.left) y ∨ covered b (x::z.right) y

def chains.joins (z : chains m) (b : ℕ) (x : Site m) :=
  (x::z.left).IsChain (fun u v => nativeSupDist (anchor u) (anchor v) ≤ b) ∧
  (x::z.right).IsChain (fun u v => nativeSupDist (anchor u) (anchor v) ≤ b)

def chains.same (z : chains m) (b : ℕ) (x : Site m) (U : Ω → Config m) (u v : Ω) :=
  ∀ l : Link m, z.hits b x l.1 → U u l = U v l

theorem chains.root (z : chains m) (b : ℕ) (x : Site m) : z.hits b x x :=
  Or.inl ⟨x,List.mem_cons_self ..,distInBall b _ _
    ((route_radius x []).trans (Nat.zero_le _))⟩

theorem stay_joins (b : ℕ) (x : Site m) : stay.joins b x :=
  ⟨List.isChain_singleton _, List.isChain_singleton _⟩

theorem stay_hits {k : ℕ} (ha : 0 ≤ α) (hk : (k:ℝ)+1 ≤ α*b)
    (r : Fin (k+1)) (h : inLayer α x r.val y) : stay.hits b x y := by
  have l : (r.val:ℝ) ≤ k := by exact_mod_cast Nat.le_of_lt_succ r.isLt
  have d : nativeSupDist (anchor x) (anchor y) ≤ b := by
    by_contra! hv
    have t := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hv.le : (b:ℝ) ≤ _) ha
    unfold inLayer at h
    linarith only [l,h,hk,t]
  exact Or.inl ⟨x,List.mem_cons_self ..,distInBall b _ _ d⟩

theorem single_path {A : Entry Ω α} (z : routed U x y A) (ha : 0 ≤ α)
    (hb : 0 < b) (hc : 0 ≤ χ) (h : 8*χ ≤ α*b) (p : A.Path) :
    ∃ D : chains m, D.joins b x ∧
      χ*D.size + α*A.length p/4 ≤ 2*χ + α*A.length p/2 ∧
      (∀ u v, D.same b x U u v → A.value u p = A.value v p) ∧
      (∀ u, A.value u p ≠ 0 → D.hits b x y) := by
  rcases z.cover b hb p with e|⟨l,r,⟨l0,r0,h0,_,s⟩,pl,pr⟩
  · refine ⟨stay,stay_joins b x,?_,fun u v _ => (e u).trans (e v).symm,
      fun u hu => (hu (e u)).elim⟩
    simp only [stay,chains.size,List.length_nil,Nat.add_zero,Nat.cast_one,mul_one]
    linarith only [mul_nonneg ha (A.len p),hc]
  · refine ⟨⟨l,r⟩,⟨l0,r0⟩,?_,s,fun _ _ => Or.inl h0⟩
    simp only [chains.size,Nat.cast_add,Nat.cast_one]
    linarith only [cover_charge hb hc h l r pl pr,hc]

end
end XuGap.RetainedPaths
#print axioms XuGap.RetainedPaths.chains
#print axioms XuGap.RetainedPaths.stay
#print axioms XuGap.RetainedPaths.chains.size
#print axioms XuGap.RetainedPaths.chains.hits
#print axioms XuGap.RetainedPaths.chains.joins
#print axioms XuGap.RetainedPaths.chains.same
#print axioms XuGap.RetainedPaths.chains.root
#print axioms XuGap.RetainedPaths.stay_joins
#print axioms XuGap.RetainedPaths.stay_hits
#print axioms XuGap.RetainedPaths.single_path
