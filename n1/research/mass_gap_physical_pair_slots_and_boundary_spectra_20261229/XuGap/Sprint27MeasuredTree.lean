import XuGap.Sprint27TwoTimes

/-!
# Ternary measured rows, with the original roots and ordered gauge links

The fundamental links act from the forward site back to the current site.
Products are written in path order starting at the root. The tree uses
directions 0,1,2,3, without averaging over paths. No auxiliary column is
used to construct these measured rows.
-/
noncomputable section
namespace XuGap.Sprint27
open MeasureTheory
open XuGap.MagneticGrid (Chain)
open XuGap.ActualFiniteSU2OverlapU01 (Config Site Slot SU2 advance adjColor linkMeasure)
variable {n m j l r s : ℕ}

def parent (h : n = 3*m) (x : Fin n) : Fin m := ⟨x.val / 3, by omega⟩

def base (h : n = 3*m) (x : Fin m) : Fin n := ⟨3*x.val, by omega⟩

theorem parent_base (h : n = 3*m) (x : Fin m) : parent h (base h x) = x := by
  apply Fin.ext
  change 3 * x.val / 3 = x.val
  omega

theorem tree_endpoint (h : n = 3*m) (x : Fin n) :
    (base h (parent h x)).val + x.val % 3 = x.val := by
  change 3 * (x.val / 3) + x.val % 3 = x.val
  omega

theorem tree_no_seam (h : n = 3*m) (x : Fin n) (t : ℕ) (ht : t < x.val % 3) :
    (base h (parent h x)).val + t + 1 < n := by
  have e := tree_endpoint h x
  omega

def root (h : n = 3*m) (y : Site m) : Site n :=
  (base h y.1, base h y.2.1, base h y.2.2.1, base h y.2.2.2)

def cell (h : n = 3*m) (x : Site n) : Site m :=
  (parent h x.1, parent h x.2.1, parent h x.2.2.1, parent h x.2.2.2)

theorem cell_root (h : n = 3*m) (y : Site m) : cell h (root h y) = y := by
  simp [cell, root, parent_base]

def leg [NeZero n] (U : Config n) (μ : Fin 4) : ℕ → Site n → SU2
  | 0, _ => 1
  | t+1, x => U (x,μ) * leg U μ t (advance x μ)

/-- Literal triple links, including the winding gauge links. -/
def triple [NeZero n] (h : n = 3*m) (U : Config n) : Config m :=
  fun e => leg U e.2 3 (root h e.1)

theorem triple_product [NeZero n] (h : n = 3*m) (U : Config n) (x : Site m) (μ : Fin 4) :
    triple h U (x,μ) = U (root h x,μ) * (U (advance (root h x) μ,μ) *
      U (advance (advance (root h x) μ) μ,μ)) := by
  simp [triple, leg]

def tree [NeZero n] (h : n = 3*m) (U : Config n) (x : Site n) : SU2 :=
  let y := root h (cell h x)
  leg U 0 (x.1.val % 3) y *
  leg U 1 (x.2.1.val % 3) (x.1,y.2) *
  leg U 2 (x.2.2.1.val % 3) (x.1,x.2.1,y.2.2) *
  leg U 3 (x.2.2.2.val % 3) (x.1,x.2.1,x.2.2.1,y.2.2.2)

theorem tree_at_root [NeZero n] (h : n = 3*m) (U : Config n) (x : Site m) :
    tree h U (root h x) = 1 := by
  have e (y : Fin m) : (base h y).val % 3 = 0 := by
    change (3*y.val) % 3 = 0
    omega
  simp [tree, root, e, leg]

/-- Qᵀ on a row. At a fine slot only its own cell contributes. Color is
summed in the real adjoint, while the spin index is passed through. -/
def pullRow [NeZero n] (h : n = 3*m) (U : Config n) (f : Slot m → ℂ) (i : Slot n) : ℂ :=
  (1/9:ℂ) * ∑ b : Fin 3, (adjColor (tree h U i.1) b i.2.2 : ℂ) *
    f (cell h i.1,i.2.1,b)

/-- A measured depth and the actual successively divisible sides. -/
inductive Boxes : ℕ → ℕ → ℕ → Type
  | done (n : ℕ) : Boxes n n 0
  | more {n m l r : ℕ} [NeZero n] (size : n = 3*m) (rest : Boxes m l r) : Boxes n l (r+1)

theorem boxes_size (b : Boxes n m r) : n = 3^r * m := by
  induction b with
  | done => simp
  | @more n m l r _ h _ ih =>
    rw [h, pow_succ', mul_assoc, ← ih]

def pull : {n m r : ℕ} → Boxes n m r → Config n → (Slot m → ℂ) → Slot n → ℂ
  | _, _, _, .done _, _, f => f
  | _, _, _, @Boxes.more n m l r hn h b, U, f => @pullRow n m hn h U (pull b (@triple n m hn h U) f)

/-- v_h=(a h)^2 Q_hᵀ f_h with h=3^r. -/
def retained (a : ℝ) (b : Boxes n m r) (U : Config n) (f : Slot m → ℂ) (i : Slot n) : ℂ :=
  (((a * 3^r)^2 : ℝ) : ℂ) * pull b U f i

def treeRows (a : ℝ) (b : Boxes n m r) (c : Boxes n l s)
    (f : Slot m → ℂ) (g : Slot l → ℂ) (U : Config n) : Fin 2 → Slot n → ℂ :=
  ![retained a b U f,retained a c U g]

variable [NeZero n] {W α : Type} [AddCommGroup W] [Module ℂ W] [MeasurableSpace α]
  {z : Chain n j}

/-- Even if the two tags are born at different widths, the returned
ordinary contact includes every shared birth. B is independent of Q. -/
theorem tree_return (b : Boxes n m r) (c : Boxes n l s) (a mass : ℝ)
    (f : Slot m → ℂ) (g : Slot l → ℂ) (U : Config n) (B : Fine n →ₗ[ℂ] W) :
    let v := treeRows a b c f g U
    coeff [] (extract (labels Finset.univ)
      (reset (microContact n) B (noisy U mass (signal a v) (birthList a r s v)))) =
      twoRead U mass a r s v := by
  exact two_return _ _ _ _ _ _ _

theorem tree_integral (aux : Aux z α (Fine n) W) (b : Boxes n m r) (c : Boxes n l s)
    (a β mass : ℝ) (f : Slot m → ℂ) (g : Slot l → ℂ)
    (hf : Measurable (twoDensity β mass a r s (treeRows a b c f g)))
    (hi : Integrable (twoDensity β mass a r s (treeRows a b c f g)) (linkMeasure n)) :
    (∫ Y, twoHeld aux β mass a r s (treeRows a b c f g) Y ∂linkMeasure j) =
      ∫ U, twoDensity β mass a r s (treeRows a b c f g) U ∂linkMeasure n :=
  (integrate_two aux β mass a r s _ hf hi).2

end XuGap.Sprint27
end

#print axioms XuGap.Sprint27.parent_base
#print axioms XuGap.Sprint27.tree_endpoint
#print axioms XuGap.Sprint27.tree_no_seam
#print axioms XuGap.Sprint27.cell_root
#print axioms XuGap.Sprint27.triple_product
#print axioms XuGap.Sprint27.tree_at_root
#print axioms XuGap.Sprint27.boxes_size
#print axioms XuGap.Sprint27.tree_return
#print axioms XuGap.Sprint27.tree_integral
