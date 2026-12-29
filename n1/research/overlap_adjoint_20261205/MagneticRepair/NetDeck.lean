import NetPass

/-!
# The cocycle of the actual P transition at arbitrary positive and negative windings
-/
noncomputable section
open scoped Matrix Matrix.L2OpNorm
open Finset
namespace XuGap.MagneticGrid
namespace FixedNet
open XuGap.ActualFiniteSU2OverlapU01 (SU2 fundamental gaugeHaar)
open XuGap.ActualU1GaugeAdmissionU01 (fund_mul fund_norm_one)
open XuGap.NativePTransitions947
open XuGap.NativePSU2947
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4000

variable {V : Type} {O W : V → V → SU2} {z : V → ZMod 2}
open scoped Classical
variable {C : ℕ}
open XuGap.NativePTransitionCocycle947

def deck (k : Shift) : SU2 := special (gamma k) (gamma_SU k)

theorem sign_power (p : ℤ) : unitaryLink (sign (p:ZMod 2)) = centralMinus ^ p := by
  have h : p = 2*(p/2)+p%2 := by omega
  have a : ((2:ℤ):ZMod 2) = 0 := by decide
  have b : centralMinus ^ (2:ℤ) = 1 := centralMinus_sq
  rw [h,Int.cast_add,Int.cast_mul,a,zero_mul,zero_add,zpow_add,zpow_mul,b,one_zpow,one_mul]
  have q : p%2 = 0 ∨ p%2=1 := by omega
  rcases q with q|q
  · rw [q,Int.cast_zero,sign_zero,link_one,zpow_zero]
  rw [q,Int.cast_one,sign_one_link,zpow_one]

theorem deck_product (l k : Shift) :
    deck l * deck k = sign ((l 0*k 1:ℤ):ZMod 2) * deck (k+l) := by
  apply link_inj
  rw [unitary_product,unitary_product,sign_power]
  unfold deck
  rw [special_unit,special_unit,special_unit,gamma_cocycle,add_comm l k]

theorem right_change (g : SU2) (l k : Shift) :
    g * (deck (k+l))⁻¹ = sign ((l 0*k 1:ℤ):ZMod 2) * (g*(deck k)⁻¹) * (deck l)⁻¹ := by
  let a := ((l 0*k 1:ℤ):ZMod 2)
  have e : deck (k+l) = sign a * (deck l * deck k) := by
    rw [deck_product,←mul_assoc,sign_self,one_mul]
  rw [e,mul_inv_rev,mul_inv_rev,sign_inv,←mul_assoc g,←sign_central,mul_assoc]
  group
  rfl

def lifted (g : V → SU2) (k : V → Shift) := fun x => g x * (deck (k x))⁻¹

def conjugated (l : Shift) (A : V → V → SU2) := gauge (fun _ => deck l) A

def parity (l : Shift) (k : V → Shift) (x : V) := ((l 0*k x 1:ℤ):ZMod 2)

def translated (k : V → Shift) (l : Shift) : V → Shift := fun x => k x + l

theorem gauge_shift (g : V → SU2) (k : V → Shift) (l : Shift) (A : V → V → SU2) :
    gauge (lifted g (translated k l)) (conjugated l A) =
    change (parity l k) (gauge (lifted g k) A) := by
  funext x y
  simp only [change,gauge,conjugated,lifted,translated,parity,right_change]
  group

theorem ungauge_shift (g : V → SU2) (k : V → Shift) (l : Shift) (A : V → V → SU2) :
    gauge (lifted g (translated k l))⁻¹ (change (parity l k) A) =
    conjugated l (gauge (lifted g k)⁻¹ A) := by
  funext x y
  simp only [change,gauge,conjugated,Pi.inv_apply,lifted,translated,parity,right_change]
  group

def aligned (B : Piece V) (k : V → Shift) :=
  (∃ c : ℤ, ∀ x, k (B.embed x) 1 = c) ∨
    ∃ i : Fin B.d, ∃ f : Fin (B.w i+1) → ℤ, ∀ x, k (B.embed x) 1 = f (x i)

theorem aligned.compatible {B : Piece V} {k : V → Shift} (e : aligned B k) (l : Shift) :
    B.compatible (parity l k) := by
  unfold Piece.compatible
  rcases e with ⟨c,p⟩|⟨i,f,p⟩
  · simp only [Function.comp_def,parity,p]
    exact parallel.constant _ _
  simp only [Function.comp_def,parity,p]
  exact parallel.axis_value i (fun a => ((l 0*f a:ℤ):ZMod 2))

def restored (C : ℕ) (L : List (Piece V)) (g : V → SU2) (A : V → V → SU2) :=
  gauge g⁻¹ (perform C (gauge g A) (gauge g A) L)

theorem deck_repair (c : 0 < C) (L : List (Piece V)) (g : V → SU2) (A : V → V → SU2)
    (k : V → Shift) (l : Shift) (position : ∀ B ∈ L, aligned B k)
    (ok : eligible C (gauge (lifted g k) A) (gauge (lifted g k) A) L) :
    let g' := lifted g (translated k l)
    let A' := conjugated l A
    eligible C (gauge g' A') (gauge g' A') L ∧
    restored C L g' A' = conjugated l (restored C L (lifted g k) A) := by
  obtain ⟨p,q⟩ := perform_change (z:=parity l k) c (fun B h => (position B h).compatible l) ok
  dsimp only [restored]
  rw [gauge_shift,q,ungauge_shift]
  exact ⟨p,rfl⟩

end FixedNet
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.FixedNet.sign_power
#print axioms XuGap.MagneticGrid.FixedNet.deck_product
#print axioms XuGap.MagneticGrid.FixedNet.right_change
#print axioms XuGap.MagneticGrid.FixedNet.gauge_shift
#print axioms XuGap.MagneticGrid.FixedNet.ungauge_shift
#print axioms XuGap.MagneticGrid.FixedNet.aligned.compatible
#print axioms XuGap.MagneticGrid.FixedNet.deck_repair
