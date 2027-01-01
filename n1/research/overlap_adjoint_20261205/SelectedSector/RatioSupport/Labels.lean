import RatioSupport.Jumps

/-! Every endpoint and every internal coordinate contributes its own halo. Support is a set, whereas the coefficient still uses a list. -/
namespace XuGap.RatioSupport
noncomputable section
open scoped BigOperators

open OccupiedCover ActualNativeFaceSelectorBall851
variable {m : ℕ} [NeZero m] {x y z : Site m} {r H : ℕ}
variable {G : Type} (cell : G → Site m)
open Step17Source.Occupied.Marked ActualPhysicalWindowResidual851 ActualRatioEndpointEnvelope851
open Matrix
open WindowJets (Geometry Bounds decay)
variable {I Γ : Type} {σ α τ u a b M B L D K : ℝ} {A : Matrix G G ℝ}
variable (loc : I ↪ G) (p : RatioLabel G I → ℝ)

def start : RatioLabel G I → I
  | .linear i => i
  | .quadratic i _ _ _ => i

def rest (loc : I ↪ G) : RatioLabel G I → List G
  | .linear _ => []
  | .quadratic _ j k l => k :: (l ++ [loc j])

omit [NeZero m] in
theorem decompose (q : RatioLabel G I) :
    ratioFullReads loc q = loc (start q) :: rest loc q := by
  cases q <;> rfl

def support (cell : G → Site m) (H r : ℕ) (loc : I ↪ G) (q : RatioLabel G I) :=
  reads cell H r (ratioFullReads loc q)

theorem at_read {q : RatioLabel G I} {i : G} (hi : i ∈ ratioFullReads loc q)
    (h : nativeSupDist (cell i) y ≤ H*r) : y ∈ support cell H r loc q := by
  exact mem_region.mpr ⟨cell i,List.mem_toFinset.mpr (List.mem_map.mpr ⟨i,hi,rfl⟩),h⟩

def marked (cell : G → Site m) (u σ : ℝ) (loc : I ↪ G)
    (p : RatioLabel G I → ℝ) (q : RatioLabel G I) :=
  walk cell u σ (loc (start q)) (rest loc q) * p q

theorem marked_nn (hp : ∀ q, 0 ≤ p q) (q : RatioLabel G I) :
    0 ≤ marked cell u σ loc p q := mul_nonneg (Real.exp_nonneg _) (hp _)

theorem line (h : ∀ i, p (.linear i) ≤ L) (i : I) :
    marked cell u σ loc p (.linear i) ≤ Real.exp u * L := by
  rw [marked,start,rest,first]
  exact mul_le_mul_of_nonneg_left (h _) (Real.exp_nonneg _)

end
end XuGap.RatioSupport
#print axioms XuGap.RatioSupport.start
#print axioms XuGap.RatioSupport.rest
#print axioms XuGap.RatioSupport.decompose
#print axioms XuGap.RatioSupport.support
#print axioms XuGap.RatioSupport.at_read
#print axioms XuGap.RatioSupport.marked
#print axioms XuGap.RatioSupport.marked_nn
#print axioms XuGap.RatioSupport.line
