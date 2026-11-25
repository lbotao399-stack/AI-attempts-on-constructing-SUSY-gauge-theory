-- SPDX-License-Identifier: Apache-2.0
import OctoberBareFreezers
import OctoberVertexCharges

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery.Stationary
open YM YM.Bloch YM.Lattice YM.Wilson YM.RG YM.Precision YM.Exterior YM.Stationary YM.Laurent

/-- Separate operator-norm budgets for zero, one, and two external-field insertions. -/
structure VertexOrders {ι α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (F : Film ι α β) (σ T S D : ℝ) : Prop where
  covered : Play F σ
  base {p : Momentum} : p ∈ strip σ → serial (Slab.basic α) (Slab.basic β) p p (F.tab p) T
  spot (i) {p q} : Avenue σ p q → serial (Slab.basic α) (Slab.basic β) (q+p) q (F.spot i p q) S
  arch (i j) {p q r} : Boulevard σ p q r →
    serial (Slab.basic α) (Slab.basic β) (r+(p+q)) r (F.arch i j p q r) D

namespace VertexOrders
variable {ι α β γ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] {σ A B C D E Z u : ℝ} {F F' : Film ι α β}
lemma same (h : Charges (Slab.basic _) (Slab.basic _) F σ A) : VertexOrders F σ A A A :=
  ⟨h.covered,h.base,h.detail,h.stamp⟩
lemma mono (h : VertexOrders F σ A B C) (a : A ≤ D) (b : B ≤ E) (c : C ≤ Z) :
    VertexOrders F σ D E Z := ⟨h.covered,fun w => (h.base w).mono a,
    fun i _ _ w => (h.spot i w).mono b, fun i j _ _ _ w => (h.arch i j w).mono c⟩
lemma plus (h : VertexOrders F σ A B C) (g : VertexOrders F' σ D E Z) :
    VertexOrders (F.plus F') σ (A+D) (B+E) (C+Z) := ⟨h.covered.plus g.covered,
    fun w => (h.base w).plus (g.base w), fun i _ _ w => (h.spot i w).plus (g.spot i w),
    fun i j _ _ _ w => (h.arch i j w).plus (g.arch i j w)⟩
lemma weight (h : VertexOrders F σ A B C) (c : ℂ) :
    VertexOrders (F.weight c) σ (‖c‖*A) (‖c‖*B) (‖c‖*C) :=
  ⟨h.covered.weight c,fun w => (h.base w).costs c,fun i _ _ w => (h.spot i w).costs c,
    fun i j _ _ _ w => (h.arch i j w).costs c⟩
lemma pay {K : Film ι β γ} (h : VertexOrders F σ A B C) (g : VertexOrders K σ D E Z) :
    VertexOrders (F.pay K) σ (A*D) (B*D+A*E) (C*D+B*E+B*E+A*Z) := by
  refine ⟨h.covered.pay g.covered,fun w => (h.base w).bond (g.base w), fun i p q w => ?_,
    fun i j p q r w => ?_⟩
  · exact ((h.spot i w).bond (g.base w.basic)).plus ((h.base w.added).bond (g.spot i w))
  have h1 := (h.spot j w.roads).bond (g.spot i w.oneWay)
  have h2 := (h.spot i w.proceed).bond (g.spot j w.second)
  rw [add_assoc] at h1
  rw [add_right_comm,add_assoc] at h2
  exact ((((h.arch i j w).bond (g.base w.oneWay.basic)).plus h1).plus h2).plus
    ((h.base w.total).bond (g.arch i j w))
lemma back {J : Film ι α α} (h : VertexOrders J σ A B C)
    (f : Freezer (Slab.basic _) (Slab.basic _) J.tab σ D) :
    VertexOrders J.back σ D (D*B*D) ((D*B*D*B+D*B*D*B+D*C)*D) := by
  have he : ∀ p ∈ strip σ, serial (Slab.basic _) (Slab.basic _) p p (J.coupon p) D := f.price
  have oner i {p q : Momentum} (w : Avenue σ p q) :
      serial (Slab.basic _) (Slab.basic _) (q+p) q (J.vSpot i p q) (D*B*D) :=
    (((he _ w.added).bond (h.spot i w)).bond (he _ w.basic)).neg
  refine ⟨h.covered.back f.period,fun w => f.price _ w,fun i p q w => oner i w, fun i j p q r w => ?_⟩
  have h1 := (oner j w.roads).bond (h.spot i w.oneWay)
  have h2 := (oner i w.proceed).bond (h.spot j w.second)
  rw [add_assoc] at h1
  rw [add_right_comm,add_assoc] at h2
  exact (((h1.plus h2).plus ((he _ w.total).bond (h.arch i j w))).bond (he _ w.oneWay.basic)).neg

lemma figure {J : Film ι α α} (h : VertexOrders J σ A B C)
    (f : Freezer (Slab.basic _) (Slab.basic _) J.tab σ D) (hs : 0 < σ) (i j) :
    Firm (σ/2) ((Fintype.card α:ℝ)*(D*C+D*B*D*B)) (starTrack (J.figure i j)) := by
  have he : ∀ p ∈ strip σ, serial (Slab.basic _) (Slab.basic _) p p (J.coupon p) D := f.price
  refine highlights (h.covered.estate hs f.period i j) (by positivity) fun p hx q hz => ?_
  have frame {p q r : Momentum} (w : Boulevard σ p q r) :
      serial (Slab.basic _) (Slab.basic _) (r+(p+q)) r (J.framePay i j p q r) (D*C+D*B*D*B) := by
    have one := h.spot i w.proceed
    rw [add_right_comm,add_assoc] at one
    exact ((he _ w.total).bond (h.arch i j w)).sub
      ((((he _ w.total).bond one).bond (he _ w.second.added)).bond (h.spot j w.second))
  have H := frame (duo _ _ hs hx hz)
  rw [neg_add_cancel,add_zero] at H
  exact H.paid

lemma homogeneous_pay {K : Film ι β γ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hu : 0 ≤ u)
    (h : VertexOrders F σ A (A*u) (A*u^2)) (g : VertexOrders K σ B (B*u) (B*u^2)) :
    VertexOrders (F.pay K) σ (4*A*B) (4*A*B*u) (4*A*B*u^2) := by
  apply (h.pay g).mono
  · nlinarith only [mul_nonneg hA hB]
  · nlinarith only [mul_nonneg (mul_nonneg hA hB) hu]
  · apply le_of_eq
    ring

lemma homogeneous_add (h : VertexOrders F σ A (A*u) (A*u^2)) (g : VertexOrders F' σ B (B*u) (B*u^2)) :
    VertexOrders (F.plus F') σ (A+B) ((A+B)*u) ((A+B)*u^2) := by
  simpa only [add_mul] using h.plus g

lemma homogeneous_of_same (hA : 0 ≤ A) (hu : 1 ≤ u)
    (h : Charges (Slab.basic _) (Slab.basic _) F σ A) : VertexOrders F σ A (A*u) (A*u^2) :=
  (same h).mono le_rfl (le_mul_of_one_le_right hA hu)
    (le_mul_of_one_le_right hA (one_le_pow₀ hu))

lemma homogeneous_chore {κ : Type} (p : List κ) {J : κ → Film ι α β} (k : κ → ℝ)
    (h : ∀ i ∈ p, VertexOrders (J i) σ (k i) (k i*u) (k i*u^2)) :
    VertexOrders (chore p J) σ (p.map k).sum ((p.map k).sum*u) ((p.map k).sum*u^2) := by
  induction p with
  | nil =>
    simp only [List.map_nil,List.sum_nil,zero_mul]
    exact same (Charges.current (Poster.web _) le_rfl (fun _ _ => serial.flat))
  | cons i p ih =>
    exact (h i List.mem_cons_self).homogeneous_add (ih fun j hj => h j (List.mem_cons_of_mem i hj))

end VertexOrders
end OctoberRecovery.Stationary
#print axioms OctoberRecovery.Stationary.VertexOrders.back
#print axioms OctoberRecovery.Stationary.VertexOrders.figure
#print axioms OctoberRecovery.Stationary.VertexOrders.homogeneous_chore
