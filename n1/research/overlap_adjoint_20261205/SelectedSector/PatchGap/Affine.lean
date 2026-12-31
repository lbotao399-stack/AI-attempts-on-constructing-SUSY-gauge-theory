import PatchGap.Labels

/-! The two-component fine row and the separate noise row of (10.15). Both the affine offset and its derivative carry the channel amplitude. -/
namespace XuGap.PatchGap
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 PhysicalWindows
open scoped Matrix.Norms.Operator
open NormedSpace
variable {n : ℕ}

open ActualNativeAdditiveAxialCurl851 ActualNativeLocalGapRow851
variable [NeZero n]

open Sprint19
variable {H : Type} {m : ℕ}

structure Data (H : Type) (n m : ℕ) where
  channel : H → ℝ
  fine : H → ℝ
  noise : H → ℝ
  k : H → Plaquette n → Fin 3 → ℝ
  d : H → Plaquette n → Fin 3 → Coordinate n → ℝ
  ell : H → Plaquette n → Fin 3 → Plaquette n → Fin 3 → ℝ
  v : H → Plaquette n → Fin 2 → Fin 3 → ℝ
  bond : H → Link m → Fin 3 → ℝ
  Q : H → Link m → Fin 3 → Coordinate n → ℝ
  z : H → Link m → Fin 3 → ℝ

variable (P : Data H n m)

def coeff (j : Label H n m) (x : Coordinate n) : ℝ :=
  P.channel j.1 * match j.2 with
    | .inl (p,b,c) => if b = 0 then P.fine j.1 * P.d j.1 p c x
      else ∑ q, ∑ i, P.ell j.1 p c q i * P.d j.1 q i x
    | .inr (e,c) => -(P.noise j.1 * P.Q j.1 e c x)

def constant (j : Label H n m) : ℝ :=
  P.channel j.1 * match j.2 with
    | .inl (p,b,c) => (if b = 0 then P.fine j.1 * P.k j.1 p c
      else ∑ q, ∑ i, P.ell j.1 p c q i * P.k j.1 q i) - P.v j.1 p b c
    | .inr (e,c) => P.noise j.1 * P.bond j.1 e c - P.z j.1 e c

def rows : Rows (Coordinate n) (Label H n m) := ⟨coeff P,constant P⟩

def directFactor (h : H) := P.channel h * P.fine h
def noiseFactor (h : H) := -(P.channel h * P.noise h)

omit [NeZero n] in
theorem direct_entry (h : H) (p : Plaquette n) (c : Fin 3) (x : Coordinate n) :
    (rows P).L (direct m h p c) x = directFactor P h * P.d h p c x := by
  change P.channel h * (P.fine h * P.d h p c x) = _
  exact (mul_assoc _ _ _).symm

omit [NeZero n] in
theorem noise_entry (h : H) (e : Link m) (c : Fin 3) (x : Coordinate n) :
    (rows P).L (noise n h e c) x = noiseFactor P h * P.Q h e c x := by
  change P.channel h * -(P.noise h * P.Q h e c x) = _
  rw [noiseFactor,mul_neg,neg_mul,mul_assoc]

end
end XuGap.PatchGap
#print axioms XuGap.PatchGap.Data
#print axioms XuGap.PatchGap.coeff
#print axioms XuGap.PatchGap.constant
#print axioms XuGap.PatchGap.rows
#print axioms XuGap.PatchGap.directFactor
#print axioms XuGap.PatchGap.noiseFactor
#print axioms XuGap.PatchGap.direct_entry
#print axioms XuGap.PatchGap.noise_entry
