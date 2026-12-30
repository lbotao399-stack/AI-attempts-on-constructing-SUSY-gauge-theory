import PhysicalKeys.Separated

/-! Locality of the full signed exterior state. Restrict the two arrays to actual occurrences before applying the ordered recursion. -/
namespace XuGap.PhysicalKeys
noncomputable section
open scoped BigOperators
open SignedRows RetainedPaths
open GroupedPaths
variable {Ω Y : Type} {N n : ℕ} {α : ℝ}
    (A : Paths Ω α (Fin N) Y) (C : Paths Ω α (Fin N) (Fin N)) (k : ℕ)
    (key : Fin n ↪ Fin N)
open OccupiedCover ActualFiniteSU2OverlapU01 ActualStoredFaceSelectorPrice851
open ActualNativeFaceSelectorBall851 hiding Site
variable {m a : ℕ} [NeZero m]
    {U : Ω → Config m} {X : Fin N → Site m} {Z : Y → Site m}
    {D : letter A C k → chains m}
variable [LinearOrder Y]
    {v w : Finset (ActualNativeFaceSelectorBall851.Site m)}
    {p r : List (letter A C k)} (g : assigned A C k U X Z a D)
    (hp : contained A C k X a D p v) (hr : contained A C k X a D r w)
    (sep : Disjoint v w)
open ActualWickOrderedRecords851 ActualWickLiteralPathExpansion851 ActualExteriorCoefficientRead851
  ActualWickLetterWeight851 ActualWickTablePolynomial851

theorem state_congr {S V : Type} [AddCommGroup V] [Module ℂ V] (u u' : S → V)
    (c c' : S → S → ℂ) (l : List S) (o : ∀ i ∈ l, u i = u' i)
    (b : ∀ i ∈ l, ∀ j ∈ l, c i j = c' i j) :
    recordsValue u c (actualWickRecords l) = recordsValue u' c' (actualWickRecords l) := by
  let f : {i // i ∈ l} → S := Subtype.val
  have e : l.attach.map f = l := by simp [f]
  have eq : u ∘ f = u' ∘ f := funext fun i => o i.val i.property
  have d : (fun i j => c (f i) (f j)) = fun i j => c' (f i) (f j) :=
    funext fun i => funext fun j => b _ i.property _ j.property
  calc
    _ = recordsValue u c (actualWickRecords (l.attach.map f)) := by rw [e]
    _ = recordsValue u' c' (actualWickRecords (l.attach.map f)) := by
      rw [reindex_state,reindex_state,eq,d]
    _ = _ := by rw [e]

variable [Fintype Y]

include g hp in
theorem local_state (h : ℝ) (x y : Ω)
    (same : ∀ l : Link m, anchor l.1 ∈ v → U x l = U y l) :
    state A C k h x p = state A C k h y p := by
  have ok (t : letter A C k) (ht : t ∈ p) : (D t).same a (X t.1) U x y :=
    fun l hl => same l (hp t ht (read_inside hl))
  apply state_congr
  · intro i hi
    simp only [opening,actualOpenKernel,(g.localReads i).opened x y (ok i hi)]
  · intro i hi j _
    rw [contraction,contraction,(g.localReads i).paired x y (ok i hi)]

include g hp hr sep in
theorem local_factors (h : ℝ) (x y z : Ω)
    (left : ∀ l : Link m, anchor l.1 ∈ v → U x l = U y l)
    (right : ∀ l : Link m, anchor l.1 ∈ w → U x l = U z l) :
    state A C k h x (p ++ r) = state A C k h y p * state A C k h z r := by
  rw [factor A C k g hp hr sep,local_state A C k g hp h x y left,
    local_state A C k g hr h x z right]

end
end XuGap.PhysicalKeys
#print axioms XuGap.PhysicalKeys.state_congr
#print axioms XuGap.PhysicalKeys.local_state
#print axioms XuGap.PhysicalKeys.local_factors
