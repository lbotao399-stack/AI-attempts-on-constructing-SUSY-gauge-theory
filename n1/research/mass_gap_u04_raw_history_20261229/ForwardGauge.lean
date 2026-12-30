import XuGap.ForwardColour
import XuGap.ForwardFrames
import XuGap.ForwardStencil

/-!
# Gauge covariance of a selected path sum on the same record

Endpoints in the two rosters can refer to different anchor maps
in the link array. The finite route choice can depend on the record.
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualU1AdjointAlgebraU01
namespace XuGap.Forward

variable {Ω I L : Type} [Fintype L] {m n k : ℕ}
    (U : Ω → Config k) (p : Site m → Site n → L → I → Route k)
    (s : Ω → Site m → Site n → L → I)
    (w : Ω → Site m → Site n → L → ℝ) (z : ℝ)

theorem path_block (ω : Ω) (x : Site m) (y : Site n) :
    siteBlock (pathSum U p s w z ω) x y = (Real.exp (z/2) : ℂ) •
      ∑ e, (w ω x y e : ℂ) • colour (p x y e (s ω x y e)) (U ω) := by
  ext a b
  simp [siteBlock,pathSum,Matrix.sum_apply,colour_apply]

variable [NeZero k]

theorem path_frame (a : Site m → Site k) (b : Site n → Site k)
    (g : Site k → SU2) (ω ω' : Ω) (hU : U ω' = rotate g (U ω))
    (hp : ∀ x y e, Walk (a x) (b y) (p x y e (s ω x y e)))
    (hs : ∀ x y e, p x y e (s ω' x y e) = p x y e (s ω x y e))
    (hw : ∀ x y e, w ω' x y e = w ω x y e) :
    spinBlind (pathSum U p s w z ω') * changeFrame (g ∘ b) =
      changeFrame (g ∘ a) * spinBlind (pathSum U p s w z ω) := by
  apply full_frame
  intro x y
  rw [path_block,path_block,Matrix.smul_mul,Matrix.mul_smul,Matrix.sum_mul,Matrix.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  rw [Matrix.smul_mul,Matrix.mul_smul,hw,hs,hU]
  exact congrArg (fun M : Mat3 => (w ω x y e : ℂ) • M) ((hp x y e).intertwines g (U ω))

theorem chain_frame {a : ℕ} {A A' : Block a m} {B B' : Block m n}
    {f : Site a → SU2} {g : Site m → SU2} {h : Site n → SU2}
    (ha : A' * changeFrame g = changeFrame f * A) (hb : B' * changeFrame h = changeFrame g * B) :
    (A' * B') * changeFrame h = changeFrame f * (A * B) := by
  rw [Matrix.mul_assoc,hb,← Matrix.mul_assoc,ha,Matrix.mul_assoc]

#print axioms XuGap.Forward.path_block
#print axioms XuGap.Forward.path_frame
#print axioms XuGap.Forward.chain_frame

end XuGap.Forward
