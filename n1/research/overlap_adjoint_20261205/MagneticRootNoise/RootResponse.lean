import RootVariance
import RootGreen

/-!
# The optimal root correction and the exact unexplained part of the variance
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module Submodule
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
variable {n m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {u v : Fields n}

open Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Link advance colorBasis)
open XuGap.ActualU1AdjointAlgebraU01 (colorCoeff colorCoeff_formula)
open Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 (coord)
variable [NeZero n] {f g : Site n → ℝ} {x : Site n}
variable {ι τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype τ]
variable {D : Matrix τ ι ℝ} {M : Matrix τ τ ℝ}
variable {Q : Matrix (Link n × Fin 3) ι ℝ} {C : Matrix ι ι ℝ}
variable {T : Matrix (Fin 3) ι ℝ} {j : Fin 3} {α : ℝ}

def rootTest (D : Matrix τ ι ℝ) (Q : Matrix (Link n × Fin 3) ι ℝ)
    (T : Matrix (Fin 3) ι ℝ) (x : Site n) (j : Fin 3) : Prop :=
  ∀ g : Site n → ℝ, ∃ R : Matrix ι (Fin 3) ℝ,
    D * R = 0 ∧ Q * R = rootBonds g ∧ T * R = (g x - rootMean g) • rootAdjoint j

omit [DecidableEq ι] [Fintype τ] in
theorem rootTest.remove (s : rootTest D Q T x j) (h : rootGreen x f)
    (g : Site n → ℝ) :
    ∃ R : Matrix ι (Fin 3) ℝ, D * R = 0 ∧ Q * R = rootBonds g ∧
      rootCorrected T (rootAdjoint j) (rootBonds f) Q * R = 0 := by
  obtain ⟨R,d,p,t⟩ := s g
  refine ⟨R,d,p,?_⟩
  have v : (rootBonds f)ᴴ * rootBonds g = (g x - rootMean g) • (1 : Matrix (Fin 3) (Fin 3) ℝ) :=
    (rootBonds.inner f g).trans (by rw [←h.2 g]; rfl)
  rw [rootCorrected,Matrix.sub_mul,t,Matrix.mul_assoc,p,Matrix.mul_assoc,v,
    Matrix.mul_smul,Matrix.mul_one,sub_self]

theorem rootTest.identity (s : rootTest D Q T x j)
    (p : C.PosSemidef) (a : 0 < α) (b : C * rootHessian D M Q α = 1)
    (g : Site n → ℝ) :
    rootVariance T C = rootVariance (rootCorrected T (rootAdjoint j) (rootBonds g) Q) C +
      (2*(g x - rootMean g) - rootEnergy g g)/α * 8 := by
  obtain ⟨R,d,q,t⟩ := s g
  have l := rootHessian.response b a (rootHessian.gradient M d q)
  rw [rootScore.variance p l q t (rootBonds.inner g g),rootAdjoint.trace]
  rfl

theorem rootTest.optimal (s : rootTest D Q T x j)
    (p : C.PosSemidef) (a : 0 < α) (b : C * rootHessian D M Q α = 1)
    (h : rootGreen x f) (g : Site n → ℝ) :
    rootVariance (rootCorrected T (rootAdjoint j) (rootBonds g) Q) C =
      rootVariance (rootCorrected T (rootAdjoint j) (rootBonds f) Q) C +
        rootEnergy (f-g) (f-g)/α * 8 := by
  have u := s.identity p a b g
  rw [h.gain] at u
  have v := s.identity p a b f
  rw [h.energy,rootMean,h.1,mul_zero] at v
  rw [div_eq_mul_inv] at u v ⊢
  linarith only [u,v]

theorem rootTest.exact (s : rootTest D Q T x j)
    (p : C.PosSemidef) (a : 0 < α) (b : C * rootHessian D M Q α = 1)
    (h : rootGreen x f) :
    rootVariance T C = rootVariance (rootCorrected T (rootAdjoint j) (rootBonds f) Q) C +
      8*f x/α := by
  rw [s.identity p a b f,h.energy,rootMean,h.1,mul_zero]
  ring

theorem rootTest.lower (s : rootTest D Q T x j)
    (p : C.PosSemidef) (a : 0 < α) (b : C * rootHessian D M Q α = 1)
    (hn : 1 < n) :
    (1 - ((n:ℝ)^4)⁻¹)^2 / α ≤ rootVariance T C := by
  obtain ⟨f,h,_⟩ := rootGreen.unique x
  rw [s.exact p a b h]
  exact (div_le_div_of_nonneg_right (h.lower hn) a.le).trans
    (le_add_of_nonneg_left (rootVariance.nonneg p _))

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.rootTest.remove
#print axioms XuGap.MagneticGrid.Centered.rootTest.identity
#print axioms XuGap.MagneticGrid.Centered.rootTest.optimal
#print axioms XuGap.MagneticGrid.Centered.rootTest.exact
#print axioms XuGap.MagneticGrid.Centered.rootTest.lower

/-!
# Rooted pure gradients and the sampled path in the four centered boxes
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module Submodule
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
variable {n m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {u v : Fields n}

open Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Link advance colorBasis)
open XuGap.ActualU1AdjointAlgebraU01 (colorCoeff colorCoeff_formula)
open Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 (coord)
variable [NeZero n] {f g : Site n → ℝ} {x : Site n}
open XuGap.ActualMagneticSignedPaths (Step)
def rootWalk (a : Link n → ℝ) : List Step → Site n → ℝ
  | [], _ => 0
  | s :: p, y =>
      (if s.2 then a (y,s.1) else -a (retreat y s.1,s.1)) +
        rootWalk a p (neighbor y s)

theorem rootWalk.edge (f : Site n → ℝ) (x : Site n) (p : List Step) :
    rootWalk (rootEdge f) p x = f x - f (endSite p x) := by
  induction p generalizing x with
  | nil => simp [rootWalk,endSite]
  | cons s p ih =>
    rw [rootWalk,ih,endSite]
    rcases s with ⟨i,b⟩
    cases b <;> simp only [Bool.false_eq_true,↓reduceIte,neighbor,rootEdge,headSite,back_forward] <;> ring

variable [NeZero m]
def rootLift (P : Site n × Site m ≃ Site (n*m)) (f : Site n → ℝ) (x : Site (n*m)) :=
  f (P.symm x).1

omit [NeZero n] [NeZero m] in
theorem rootLift.sum (P : Site n × Site m ≃ Site (n*m)) (f : Site n → ℝ) :
    ∑ z, rootLift P f z = (m:ℝ)^4 * ∑ y, f y := by
  rw [← Equiv.sum_comp P,Fintype.sum_prod_type,Finset.sum_comm]
  simp only [rootLift,Equiv.symm_apply_apply,sum_const,card_univ,nsmul_eq_mul,
    show Fintype.card (Site m) = m^4 by simp [Site]; ring,Nat.cast_pow]

omit [NeZero m] in
theorem rootLift.center (P : Site n × Site m ≃ Site (n*m)) (f : Site n → ℝ) :
    (∑ z, rootLift P (fun y => f y - rootMean f) z) = 0 := by
  have p : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  rw [rootLift.sum,Finset.sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,
    show Fintype.card (Site n) = n^4 by simp [Site]; ring,Nat.cast_pow,rootMean]
  field_simp

theorem rootLift.walk (P : Site n × Site m ≃ Site (n*m))
    (o : Site m) (s : ∀ y, P (y,o) = baseSite m y) (x : Site n) (r : Site m)
    (q : Placement m) (f : Site n → ℝ) :
    -rootWalk (rootEdge (rootLift P f)) (route q r) (baseSite m x) =
      rootLift P f (placed n m q (x,r)) - f x := by
  rw [rootWalk.edge,placed_end,neg_sub,←s]
  simp [rootLift]

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.rootWalk.edge
#print axioms XuGap.MagneticGrid.Centered.rootLift.sum
#print axioms XuGap.MagneticGrid.Centered.rootLift.center
#print axioms XuGap.MagneticGrid.Centered.rootLift.walk

/-!
# Telescoping of the adjoint gradient along the actual sampled paths
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module Submodule
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
variable {n m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {u v : Fields n}

open Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Link advance colorBasis)
open XuGap.ActualU1AdjointAlgebraU01 (colorCoeff colorCoeff_formula)
open Filter Topology
inductive RootPath : (n : ℕ) → Site n → Type where
  | leaf {n : ℕ} (x : Site n) : RootPath n x
  | copy {n m : ℕ} [NeZero n] [NeZero m] (x : Site n)
      (P : Site n × Site m ≃ Site (n*m)) (o : Site m)
      (s : ∀ y, P (y,o) = baseSite m y) (r : Site m) (q : Placement m)
      (rest : RootPath (n*m) (placed n m q (x,r))) : RootPath n x

def RootPath.read {n : ℕ} {x : Site n} (path : RootPath n x) (f : Site n → ℝ) : ℝ :=
  match path with
  | .leaf x => if (∑ z, f z) = 0 then f x else 0
  | @RootPath.copy n m hn hm x P _ _ r q rest =>
      letI : NeZero n := hn
      letI : NeZero m := hm
      rest.read (rootLift P f) + rootWalk (rootEdge (rootLift P f)) (route q r) (baseSite m x)

theorem RootPath.constant {x : Site n} (path : RootPath n x) (f : Site n → ℝ)
    (zero : (∑ z, f z) = 0) : path.read f = f x := by
  induction path with
  | leaf => rw [RootPath.read,if_pos zero]
  | copy x P o s r q rest ih =>
    rw [RootPath.read,ih (rootLift P f) (by rw [rootLift.sum,zero,mul_zero])]
    linarith only [rootLift.walk P o s x r q f]

theorem RootPath.center [NeZero n] {x : Site n} (path : RootPath n x) (g : Site n → ℝ) :
    path.read (fun y => g y - rootMean g) = g x - rootMean g := by
  apply path.constant
  have p : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  rw [Finset.sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,
    show Fintype.card (Site n) = n^4 by simp [Site]; ring,Nat.cast_pow,rootMean]
  field_simp

variable [NeZero n] {x : Site n}

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.RootPath.constant
#print axioms XuGap.MagneticGrid.Centered.RootPath.center

/-!
# The measured Weyl block at arbitrary finite side and in the auxiliary period limit
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module Submodule
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
variable {n m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {u v : Fields n}

open Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Link advance colorBasis)
open XuGap.ActualU1AdjointAlgebraU01 (colorCoeff colorCoeff_formula)
open Filter Topology

def rootSample (n : ℕ) (α v : ℝ) : Prop :=
  ∃ (_hn : NeZero n) (ι τ : Type) (_i : Fintype ι) (_d : DecidableEq ι) (_t : Fintype τ)
    (D : Matrix τ ι ℝ) (M : Matrix τ τ ℝ) (Q : Matrix (Link n × Fin 3) ι ℝ)
    (C : Matrix ι ι ℝ) (T : Matrix (Fin 3) ι ℝ)
    (x : Site n) (j : Fin 3) (path : RootPath n x),
    C.PosSemidef ∧ C * rootHessian D M Q α = 1 ∧
    (∀ g : Site n → ℝ, ∃ R : Matrix ι (Fin 3) ℝ,
      D * R = 0 ∧ Q * R = rootBonds g ∧
      T * R = path.read (fun z => g z - rootMean g) • rootAdjoint j) ∧
    rootVariance T C ≤ v

variable {α v : ℝ}
theorem rootSample.bound (s : rootSample n α v) (p : 0 < α) (a : 1 < n) :
    (1-((n:ℝ)^4)⁻¹)^2/α ≤ v := by
  obtain ⟨hn,ι,τ,i,d,t,D,M,Q,C,T,x,j,path,h,u,g,w⟩ := s
  have r : rootTest D Q T x j := by
    intro f
    obtain ⟨R,y,q,k⟩ := g f
    rw [RootPath.center] at k
    exact ⟨R,y,q,k⟩
  exact (r.lower h p u a).trans w

def rootAverage (n : ℕ) (α v : ℝ) : Prop :=
  ∃ (ι : Type) (_i : Fintype ι) (q w : ι → ℝ),
    (∀ i, 0 ≤ q i) ∧ (∑ i, q i) = 1 ∧
      (∀ i, rootSample n α (w i)) ∧ ∑ i, q i * w i = v

theorem rootAverage.bound (s : rootAverage n α v) (p : 0 < α) (a : 1 < n) :
    (1-((n:ℝ)^4)⁻¹)^2/α ≤ v := by
  obtain ⟨ι,i,q,w,h,z,r,rfl⟩ := s
  have e := sum_le_sum (s:=univ) fun j _ => mul_le_mul_of_nonneg_left
    ((r j).bound p a) (h j)
  rwa [← Finset.sum_mul,z,one_mul] at e

def rootCover (α v : ℝ) :=
  ∃ (n : ℕ → ℕ) (w : ℕ → ℝ), Tendsto n atTop atTop ∧
    Tendsto w atTop (𝓝 v) ∧ ∀ᶠ k in atTop, rootAverage (n k) α (w k)

theorem rootCover.bound (s : rootCover α v) (p : 0 < α) : 1/α ≤ v := by
  obtain ⟨n,w,u,t,e⟩ := s
  have h := ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp u).inv_tendsto_atTop
  have k : Tendsto (fun i => (1-((n i:ℝ)^4)⁻¹)^2 / α) atTop (𝓝 (1/α)) := by
    simpa [inv_pow,Function.comp_def] using
      (((tendsto_const_nhds (x:=(1:ℝ))).sub (h.pow 4)).pow 2).div_const α
  apply le_of_tendsto_of_tendsto k t
  filter_upwards [u.eventually (eventually_gt_atTop 1),e] with i g a
  exact a.bound p g

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.rootSample.bound
#print axioms XuGap.MagneticGrid.Centered.rootAverage.bound
#print axioms XuGap.MagneticGrid.Centered.rootCover.bound
