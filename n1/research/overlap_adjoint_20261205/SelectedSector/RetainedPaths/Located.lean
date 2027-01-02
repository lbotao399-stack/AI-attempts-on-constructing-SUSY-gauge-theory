import RetainedPaths.TwoChains
import RetainedPaths.CoverPrice

/-! One pair of chains reads an entire labelled row and contains every possible nonzero target at that label. The same chains work at every field. -/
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
variable {Y : Type} {n k : ℕ} {X : Fin n → Site m} {Z : Y → Site m}
    {A : Paths Ω α (Fin n) Y} {C : Paths Ω α (Fin n) (Fin n)}
    {i : Fin n}

def remainder (A : Paths Ω α (Fin n) Y) (C : Paths Ω α (Fin n) (Fin n))
    (k : ℕ) : label A C k i → ℝ :=
  Sum.elim (fun r => (r.val:ℝ)/4) (Sum.elim
    (fun p => α*(A.get i p.1).length p.2.val/4)
    (fun p => α*(C.get i p.1).length p.2.val/4))

variable [DecidableEq Y]

structure located (U : Ω → Config m) (X : Fin n → Site m) (Z : Y → Site m)
    (b : ℕ) (χ : ℝ) (l : label A C k i) (D : chains m) : Prop where
  joined : D.joins b (X i)
  paid : Real.exp (χ*D.size + remainder A C k l) ≤ fee A C k χ l
  opened : ∀ u v, D.same b (X i) U u v → ∀ y,
    openRead A C k u i y l = openRead A C k v i y l
  paired : ∀ u v, D.same b (X i) U u v → ∀ j (t : label A C k j),
    pairRead A C k u i j l t = pairRead A C k v i j l t
  target : ∀ u y, openRead A C k u i y l ≠ 0 → D.hits b (X i) (Z y)
  partner : ∀ u j t, pairRead A C k u i j l t ≠ 0 → D.hits b (X i) (X j)

theorem short_located (ha : 0 ≤ α) (hk : (k:ℝ)+1 ≤ α*b)
    (o : routes U X Z A) (p : routes U X X C) (r : Fin (k+1)) :
    located U X Z b χ (i := i) (A := A) (C := C) (k := k) (.inl r) stay := by
  refine ⟨stay_joins _ _,?_,?_,?_,?_,?_⟩
  · simp [fee,stay,chains.size,remainder]
  · exact fun u v e y => (o i y).layer_local ha r.val u v
      (fun l t => e l (stay_hits ha hk r t))
  · intro u v e j t
    simp only [pairRead, Sum.elim_inl]
    split
    · exact (p i j).layer_local ha _ u v (fun l d => e l (stay_hits ha hk r d))
    · rfl
  · exact fun u y h => stay_hits ha hk r ((o i y).layer_end ha _ u h)
  · intro u j t h
    simp only [pairRead, Sum.elim_inl] at h
    split at h
    · exact stay_hits ha hk r ((p i j).layer_end ha _ u h)
    · exact (h rfl).elim

theorem locate (ha : 0 ≤ α) (hb : 0 < b) (hc : 0 ≤ χ) (h : 8*χ ≤ α*b)
    (hk : (k:ℝ)+1 ≤ α*b) (o : routes U X Z A) (p : routes U X X C)
    (l : label A C k i) : ∃ D, located U X Z b χ l D := by
  rcases l with r|(r|r)
  · exact ⟨stay,short_located ha hk o p r⟩
  · obtain ⟨D,d,j,v,t⟩ := single_path (o i r.1) ha hb hc h r.2.val
    refine ⟨D,d,Real.exp_le_exp.mpr j,?_,fun _ _ _ _ _ => rfl,?_,?_⟩
    · intro u w he y
      simp only [openRead,Sum.elim_inr,Sum.elim_inl,v u w he]
    · intro u y e
      simp only [openRead,Sum.elim_inr,Sum.elim_inl] at e
      split at e
      · rename_i eq
        rw [eq]
        exact t u e
      · exact (e rfl).elim
    · exact fun _ _ _ e => (e rfl).elim
  · obtain ⟨D,d,j,v,t⟩ := single_path (p i r.1) ha hb hc h r.2.val
    refine ⟨D,d,Real.exp_le_exp.mpr j,fun _ _ _ _ => rfl,?_,fun _ _ e => (e rfl).elim,?_⟩
    · intro u w he j a
      simp only [pairRead,Sum.elim_inr,v u w he]
    · intro u j a e
      simp only [pairRead,Sum.elim_inr] at e
      split at e
      · rename_i eq
        rw [eq.1]
        exact t u e
      · exact (e rfl).elim

end
end XuGap.RetainedPaths
#print axioms XuGap.RetainedPaths.remainder
#print axioms XuGap.RetainedPaths.located
#print axioms XuGap.RetainedPaths.short_located
#print axioms XuGap.RetainedPaths.locate
