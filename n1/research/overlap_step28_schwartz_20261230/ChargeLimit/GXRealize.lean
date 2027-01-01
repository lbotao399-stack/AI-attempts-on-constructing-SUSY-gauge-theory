import ChargeLimit.GXBlock
import ChargeLimit.GXPeriod

/-! Identify actual operator derivatives with the four blocks, tracking the backward transfer on the reversed permutation. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.FiniteDet

open Matrix
open Annulus (axis)
open Infrared (z)
variable {I J K M : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype M] [DecidableEq M]
  {σ τ : Equiv.Perm M} {p : M → Space} {u v w : Space} {h l : ℝ} {i j : Fin 4}
variable {P : Jet I J} {Q : Jet J K}
  {f : ℝ → ℝ → Mat (M × I) (M × J)} {g : ℝ → ℝ → Mat (M × J) (M × K)}

def flat (P : Jet I J) (p : M → Space) (h : ℝ) :=
  slot (Equiv.refl M) (fun k => P.base 1 h (p k))

def move (P : Jet I J) (p : M → Space) (σ : Equiv.Perm M) (h : ℝ) (w : Space) :=
  slot σ (fun k => P.hop 1 h (p k) w)

def pair (P : Jet I J) (p : M → Space) (h : ℝ) (w : Space) :=
  slot (Equiv.refl M) (fun k => P.both 1 h (p k) w)

def Realizes [DecidableEq J] (f : ℝ → ℝ → Mat (M × I) (M × J)) (P : Jet I J)
    (p : M → Space) (σ : Equiv.Perm M) (h : ℝ) (w : Space) :=
  Data2 f (flat P p h) (move P p σ.symm h (-w)) (move P p σ h w) (pair P p h w)

def Routes (p : M → Space) (σ : Equiv.Perm M) (w : Space) :=
  ∀ k, z 1 (p (σ k)) = z 1 (p k + w)

omit [Fintype M] [DecidableEq M] in
lemma Routes.rev (he : Routes p σ w) : Routes p σ.symm (-w) := by
  intro k
  have ha := shifted (he (σ.symm k)) (-w)
  rw [Equiv.apply_symm_apply,add_neg_cancel_right] at ha
  exact ha.symm

lemma Realizes.add [DecidableEq J] {g : ℝ → ℝ → Mat (M × I) (M × J)} {R : Jet I J}
    (hf : Realizes f P p σ h w) (hg : Realizes g R p σ h w) :
    Realizes (fun x y => f x y + g x y) (P.add R) p σ h w := by
  have hh := Data2.add hf hg
  simp only [flat,move,pair,slot_add] at hh
  exact hh

lemma Realizes.mass [DecidableEq J] (hf : Realizes f P p σ h w) :
    Realizes (fun x y => (h:ℂ)^2 • f x y) P.mass p σ h w := by
  let L := ((h:ℂ)^2) • ContinuousLinearMap.id ℝ (Mat (M × I) (M × J))
  have hh := Data2.map hf L
  have he (τ : Equiv.Perm M) (X : M → Mat I J) :
      L (slot τ X) = slot τ (fun k => (h:ℂ)^2 • X k) := by
    ext a b
    simp [L,slot,mul_ite]
  simp only [flat,move,pair,he] at hh
  exact hh

lemma realizes_unit (I : Type) [Fintype I] [DecidableEq I] (p : M → Space)
    (σ : Equiv.Perm M) (h : ℝ) (w : Space) :
    Realizes (fun _ _ => 1) (Jet.unit I) p σ h w := by
  simp only [Realizes,Jet.unit,flat,move,pair,slot_zero,slot_one]
  exact Data2.const _

end ChargeLimit.VectorLoop.FiniteDet
