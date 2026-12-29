import XuGap.Sprint27Readings
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# A smooth four-box column on each gauge bond

Use physical slots throughout. Each draw is an independent centered box
offset, and the paths run to their sum on the cover. The wave acts on the
one-particle map at every step. The prescribed compatible links, root
choices and wave fits are inputs of the auxiliary history.
-/
noncomputable section
namespace XuGap.Sprint27
open ExteriorAlgebra MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
  (Site Slot Config SU2 slotCount slotOrder spinSeam adjColor linkMeasure)
open XuGap.MagneticGrid
  (Chain neighbor retreat endSite seam pathProduct Micro)
open XuGap.ActualMagneticSignedPaths (Step)
open XuGap.ActualNativeAxisOrder (orderWord AxisOrder)
open XuGap.ActualNativeOrderAverage (avgOrders)
open XuGap.ActualNativeHaarWeights (Index)
variable {n m k l r s : ℕ}

inductive SpinMode
  | physicalA
  | magneticP

def orderedProduct [NeZero n] (U : Config n) : List Step → Site n → SU2
  | [], _ => 1
  | t :: ts, x => XuGap.MagneticGrid.carry U x t * orderedProduct U ts (neighbor x t)

theorem periodic_product [NeZero n] (U : Config n) (ts : List Step) (x : Site n) :
    orderedProduct (seam U) ts x = pathProduct U ts x := by
  induction ts generalizing x with
  | nil => rfl
  | cons t ts ih => rw [orderedProduct, pathProduct, ih]

def apSign [NeZero n] : List Step → Site n → ℂ
  | [], _ => 1
  | t :: ts, x => spinSeam (if t.2 then x else retreat x t.1) t.1 *
      apSign ts (neighbor x t)

def signedEntry [NeZero n] (mode : SpinMode) (U : Config n) (x : Site n) (ts : List Step)
    (i j : Fin 3) : ℂ :=
  match mode with
  | .physicalA => apSign ts x * (adjColor (orderedProduct U ts x) i j : ℂ)
  | .magneticP => (adjColor (orderedProduct (seam U) ts x) i j : ℂ)

theorem periodic_entry [NeZero n] (U : Config n) (x : Site n) (ts : List Step) (i j : Fin 3) :
    signedEntry .magneticP U x ts i j = (adjColor (pathProduct U ts x) i j : ℂ) := by
  rw [signedEntry, periodic_product]

/-- Four independent four-dimensional box draws, including multiplicities. -/
abbrev Draw (L : ℕ) := Fin 4 → Fin 4 → Fin L

def offset {L : ℕ} (d : Draw L) : Index :=
  fun μ => ∑ b : Fin 4, (((d b μ).val : ℤ) - (((L-1)/2 : ℕ) : ℤ))

theorem draw_count (L : ℕ) : Fintype.card (Draw L) = L^16 := by
  simp only [Draw, Fintype.card_fun, Fintype.card_fin, ← pow_mul]

structure Block (n m : ℕ) where
  depth : ℕ
  positive : 0 < depth
  size : n = 3^depth * m
  nonzero : NeZero n
  links : Config n
  origin : Site m → Site n
  wave : ℝ

def Block.L (b : Block n m) := 3 ^ b.depth

/-- No shortest-lift replacement. For every draw and every permutation
use its complete word, including every winding sign. -/
def Block.entry (b : Block n m) (mode : SpinMode) (i : Slot m) (j : Slot n) : ℂ :=
  letI := b.nonzero
  let x := b.origin i.1
  if i.2.1 = j.2.1 then
    (((b.L:ℝ)^2 / Real.sqrt b.L : ℝ) : ℂ) *
      ((b.L:ℂ)^16)⁻¹ * ∑ d : Draw b.L, avgOrders fun σ : AxisOrder =>
        let ts := orderWord (offset d) σ
        if endSite ts x = j.1 then signedEntry mode b.links x ts i.2.2 j.2.2 else 0
  else 0

def Block.matrix (b : Block n m) (mode : SpinMode) :
    Matrix (Fin (slotCount m)) (Fin (slotCount n)) ℂ :=
  fun i j => b.entry mode ((slotOrder m).symm i) ((slotOrder n).symm j)

def Block.weighted (b : Block n m) (mode : SpinMode) : Fine n →ₗ[ℂ] Fine m :=
  (Real.exp (b.wave / 2) : ℂ) • (b.matrix mode).mulVecLin

theorem block_column (b : Block n m) (mode : SpinMode) (i : Slot m) (j : Slot n) :
    b.weighted mode (basisLetter (slotOrder n j)) (slotOrder m i) =
      (Real.exp (b.wave / 2) : ℂ) * b.entry mode i j := by
  simp [Block.weighted, Matrix.mulVecLin_apply, basisLetter, Matrix.mulVec,
    dotProduct_single, Block.matrix]

/-- Data indexed by the very chain used for gauge integration. -/
def Blocks (z : Chain n m) : Type :=
  Chain.rec (motive := fun _ _ => Type) Unit
    (fun {i j} _ _ prev => prev × Block i j) z

def composite (mode : SpinMode) (z : Chain n m) : Blocks z → (Fine n →ₗ[ℂ] Fine m) :=
  Chain.rec (motive := fun j t => Blocks t → (Fine n →ₗ[ℂ] Fine j))
    (fun _ => LinearMap.id)
    (fun _ _ prev b => (b.2.weighted mode).comp (prev b.1)) z

def sequential (mode : SpinMode) (z : Chain n m) : Blocks z → Grass (Fine n) → Grass (Fine m) :=
  Chain.rec (motive := fun j t => Blocks t → Grass (Fine n) → Grass (Fine j))
    (fun _ => id)
    (fun _ _ prev b p => map (b.2.weighted mode) (prev b.1 p)) z

theorem composite_correct (mode : SpinMode) (z : Chain n m) (b : Blocks z) (p : Grass (Fine n)) :
    sequential mode z b p = map (composite mode z b) p := by
  induction z with
  | stay =>
    change p = map (LinearMap.id : Fine n →ₗ[ℂ] Fine n) p
    rw [map_id, AlgHom.id_apply]
  | @step i j t w ih =>
    change map (b.2.weighted mode) (sequential mode t b.1 p) = _
    rw [ih, ← AlgHom.comp_apply, map_comp_map]
    rfl

theorem composite_reset {T : Type} [AddCommGroup T] [Module ℂ T]
    (mode : SpinMode) (z : Chain n m) (b : Blocks z) (J : List (Module.Dual ℂ T))
    (p : Grass (T × Fine n)) :
    extract J (reset (microContact n) (composite mode z b) p) =
      sequential mode z b (contact (inverseList (microContact n)) * extract J p) := by
  rw [move_tags, composite_correct]

variable {α : Type} [MeasurableSpace α]

structure History (z : Chain n m) (α : Type) [MeasurableSpace α] where
  law : Path z → Measure α
  prob : ∀ h, IsProbabilityMeasure (law h)
  data : Path z → α → Blocks z

def History.aux {z : Chain n m} (a : History z α) (mode : SpinMode) :
    Aux z α (Fine n) (Fine m) :=
  ⟨a.law,a.prob,fun h u => composite mode z (a.data h u)⟩

/-- The two different clocks act in sequence. The ternary measurement uses
its own tree and ordinary shared births. Only the second clock uses four boxes. -/
theorem tree_then_four [NeZero n] {z : Chain n k} (H : History z α)
    (b : Boxes n m r) (c : Boxes n l s) (a β mass : ℝ) (f : Slot m → ℂ) (g : Slot l → ℂ)
    (hf : Measurable (twoDensity β mass a r s (treeRows a b c f g)))
    (hi : Integrable (twoDensity β mass a r s (treeRows a b c f g)) (linkMeasure n)) :
    (∫ Y, twoHeld (H.aux .physicalA) β mass a r s (treeRows a b c f g) Y ∂linkMeasure k) =
      ∫ U, twoDensity β mass a r s (treeRows a b c f g) U ∂linkMeasure n :=
  tree_integral _ b c a β mass f g hf hi

theorem magnetic_four {S : MagneticScales} (b : Micro S) {z : Chain b.side S.n}
    (H : History z α) (K : ℕ) :
    magneticHeld b (H.aux .magneticP) (vacTable b) = XuGap.MagneticGrid.atTerminal z b.vac ∧
    magneticHeld b (H.aux .magneticP) (pairTable b K) =
      XuGap.MagneticGrid.atTerminal z (b.pair K) :=
  ⟨vac_held _, pair_held _ _⟩

end XuGap.Sprint27
end

#print axioms XuGap.Sprint27.periodic_product
#print axioms XuGap.Sprint27.periodic_entry
#print axioms XuGap.Sprint27.draw_count
#print axioms XuGap.Sprint27.block_column
#print axioms XuGap.Sprint27.composite_correct
#print axioms XuGap.Sprint27.composite_reset
#print axioms XuGap.Sprint27.tree_then_four
#print axioms XuGap.Sprint27.magnetic_four
