import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.FinCases
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fintype.Option
import Mathlib.Analysis.Real.Sqrt
noncomputable section
namespace ActualHardTwoPlane432

/-- Coarse period n=2P, fine period 2n. Literal author's fineSite
normal coordinate 2x+1, and fine reflecting planes at 0,n. -/
def fineSite (n x : ℕ) : ℕ := (2*x+1) % (2*n)
def step (n x : ℕ) : ℕ := (x+1) % (2*n)
def low (n x : ℕ) : Prop := 0<x ∧ x<n
def high (n x : ℕ) : Prop := n<x ∧ x<2*n
def plane (n x : ℕ) : Prop := x=0 ∨ x=n

theorem site_low {P x : ℕ} (hP : 0<P) (hx : x<P) :
    low (2*P) (fineSite (2*P) x) := by
  unfold fineSite low
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem site_high {P x : ℕ} (_hP : 0<P) (hx : P≤x) (hy : x<2*P) :
    high (2*P) (fineSite (2*P) x) := by
  unfold fineSite high
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

/-- Actual fine reflection of a literal coarse embedded site. -/
theorem reflected_site {P x : ℕ} (_hP : 0<P) (hx : x<2*P) :
    fineSite (2*P) (2*P-1-x) = 4*P-fineSite (2*P) x := by
  unfold fineSite
  rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  omega

theorem normal_no_cross {n x : ℕ} (_hn : 1<n) (hx : x<2*n) :
    ¬ (low n x ∧ high n (step n x)) ∧
    ¬ (high n x ∧ low n (step n x)) := by
  unfold low high step
  by_cases h : x+1<2*n
  · rw [Nat.mod_eq_of_lt h]
    omega
  · have e : x+1=2*n := by omega
    rw [e,Nat.mod_self]
    omega

/-- Every single fine temporal link belongs to one closed slab.
There is no plaquette meeting both open slabs: an elementary
time-spatial plaquette has exactly these two normal slices, while
a spatial plaquette has one slice. -/
theorem closed_slab {n x : ℕ} (_hn : 1<n) (hx : x<2*n) :
    (¬ high n x ∧ ¬ high n (step n x)) ∨
    (¬ low n x ∧ ¬ low n (step n x)) := by
  unfold high low step
  by_cases h : x+1<2*n
  · rw [Nat.mod_eq_of_lt h]
    omega
  · have e : x+1=2*n := by omega
    rw [e,Nat.mod_self]
    omega

/-- Actual coarse crossing at middle: two fine constituents have
the common boundary site n between the two open slabs. -/
theorem middle_midpoint {P : ℕ} (hP : 0<P) :
    fineSite (2*P) (P-1) = 2*P-1 ∧
    step (2*P) (fineSite (2*P) (P-1)) = 2*P ∧
    fineSite (2*P) P = 2*P+1 := by
  have a : fineSite (2*P) (P-1)=2*P-1 := by
    unfold fineSite
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  rw [a]
  unfold step fineSite
  rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  omega

/-- Actual coarse exit seam: common fine reflecting site 0. -/
theorem exit_midpoint {P : ℕ} (hP : 0<P) :
    fineSite (2*P) (2*P-1) = 4*P-1 ∧
    step (2*P) (fineSite (2*P) (2*P-1)) = 0 ∧
    fineSite (2*P) 0 = 1 := by
  have a : fineSite (2*P) (2*P-1)=4*P-1 := by
    unfold fineSite
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  rw [a]
  unfold step fineSite
  have e : 4*P-1+1=2*(2*P) := by omega
  rw [e,Nat.mod_self,Nat.mod_eq_of_lt (by omega)]
  omega

/-- Native elementary plaquette partition: 0 boundary spatial,
1 lower closed slab, 2 upper closed slab. A normal plaquette spans
 x and step x; a tangential one only x. -/
instance (n x : ℕ) : Decidable (plane n x) := inferInstanceAs (Decidable (x=0 ∨ x=n))

def faceSlab (n x : ℕ) (normal : Bool) : Fin 3 :=
  if !normal && decide (plane n x) then 0 else if x<n then 1 else 2

theorem face_plane (n x : ℕ) (normal : Bool) :
    faceSlab n x normal=0 ↔ normal=false ∧ plane n x := by
  cases normal <;> by_cases h : x<n <;> by_cases hp : plane n x <;> simp [faceSlab,h,hp]

theorem normal_lower_safe {n x : ℕ} (_hn : 1<n) (hx : x<2*n)
    (h : faceSlab n x true=1) :
    ¬ high n x ∧ ¬ high n (step n x) := by
  unfold faceSlab at h
  simp only [Bool.not_true,Bool.false_and,Bool.false_eq_true,ite_false] at h
  split at h
  · unfold high step
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · omega

theorem normal_upper_safe {n x : ℕ} (_hn : 1<n) (hx : x<2*n)
    (h : faceSlab n x true=2) :
    ¬ low n x ∧ ¬ low n (step n x) := by
  unfold faceSlab at h
  simp only [Bool.not_true,Bool.false_and,Bool.false_eq_true,ite_false] at h
  split at h
  · omega
  · unfold low step
    by_cases e : x+1<2*n
    · rw [Nat.mod_eq_of_lt e]; omega
    · have e' : x+1=2*n := by omega
      rw [e',Nat.mod_self]; omega

/-- Face base reflection is at the head for a normal face,
at its own coordinate for a tangential one. -/
def reflectFaceBase (n x : ℕ) (normal : Bool) : ℕ :=
  (2*n-(if normal then x+1 else x)) % (2*n)

theorem normal_face_swap {n x : ℕ} (_hn : 1<n) (hx : x<2*n) :
    faceSlab n (reflectFaceBase n x true) true =
      if faceSlab n x true=1 then 2 else 1 := by
  simp only [reflectFaceBase,ite_true,faceSlab,Bool.not_true,Bool.false_and,
    Bool.false_eq_true,ite_false]
  have hlt : 2*n-(x+1)<2*n := by omega
  rw [Nat.mod_eq_of_lt hlt]
  by_cases h : x<n
  · have hh : ¬ (2*n-(x+1)<n) := by omega
    simp [h,hh]
  · have hh : 2*n-(x+1)<n := by omega
    simp [h,hh]

theorem tangential_face_swap {n x : ℕ} (hn : 1<n) (hx : x<2*n) :
    faceSlab n (reflectFaceBase n x false) false =
      if faceSlab n x false=0 then 0 else if faceSlab n x false=1 then 2 else 1 := by
  simp only [reflectFaceBase,Bool.false_eq_true,ite_false,faceSlab,Bool.not_false,
    Bool.true_and]
  by_cases hzero : x=0
  · subst x
    simp [plane, Nat.mod_self]
  · have hlt : 2*n-x<2*n := by omega
    rw [Nat.mod_eq_of_lt hlt]
    by_cases hmid : x=n
    · subst x
      have e : 2*n-n=n := by omega
      simp [e,plane]
    · have hplan : ¬ plane n x := by simp [plane,hzero,hmid]
      have hplan' : ¬ plane n (2*n-x) := by unfold plane; omega
      simp [hplan,hplan']
      by_cases hlo : x<n
      · have hhi : ¬ (2*n-x<n) := by omega
        simp [hlo,hhi]
      · have hhi : 2*n-x<n := by omega
        simp [hlo,hhi]

/-- Actual elementary positive plaquette roster with all four site
coordinates on the fine torus and ordered direction pair. -/
abbrev Plaquette (n : ℕ) := {p : (Fin 4→Fin (2*n)) × Fin 4 × Fin 4 // p.2.1<p.2.2}

def plaquetteSlab (n : ℕ) (a : Fin 4) (p : Plaquette n) : Fin 3 :=
  faceSlab n (p.val.1 a).val (decide (p.val.2.1=a ∨ p.val.2.2=a))

open scoped BigOperators

/-- Wilson times collar weight factors exactly over the actual
positive plaquette roster; each plaquette belongs once, shared
plane factor is index zero. Local face support shown above. -/
theorem actual_face_factor (n : ℕ) (a : Fin 4) (W : Plaquette n → ℝ) :
    (∏ p : Plaquette n, W p) =
      (∏ p : {p : Plaquette n // plaquetteSlab n a p=0}, W p.val) *
      (∏ p : {p : Plaquette n // plaquetteSlab n a p=1}, W p.val) *
      (∏ p : {p : Plaquette n // plaquetteSlab n a p=2}, W p.val) := by
  have h := Fintype.prod_fiberwise (plaquetteSlab n a) W
  rw [Fin.prod_univ_three] at h
  exact h.symm

/-- A positive link belongs to shared boundary iff tangent there;
otherwise it belongs to one slab. This reuses the literal face
normal-slice classification, not a new artificial gauge support. -/
abbrev Link (n : ℕ) := (Fin 4→Fin (2*n)) × Fin 4

def linkSlab (n : ℕ) (a : Fin 4) (e : Link n) : Fin 3 :=
  faceSlab n (e.1 a).val (decide (e.2=a))

def advanceSite (n : ℕ) (x : Fin 4→Fin (2*n)) (μ : Fin 4) : Fin 4→Fin (2*n) :=
  fun d => if d=μ then ⟨step n (x d).val, Nat.mod_lt _ (by have := (x d).isLt; omega)⟩ else x d

theorem advance_normal (n : ℕ) (x : Fin 4→Fin (2*n)) (a μ : Fin 4) :
    (advanceSite n x μ a).val = if a=μ then step n (x a).val else (x a).val := by
  unfold advanceSite
  split <;> simp_all

theorem tangent_at_low {n x : ℕ} (_hx : x<2*n) (h : x<n) :
    faceSlab n x false=0 ∨ faceSlab n x false=1 := by
  by_cases hp : plane n x <;> simp [faceSlab,hp,h]

theorem tangent_at_high {n x : ℕ} (_hx : x<2*n) (h : n≤x) :
    faceSlab n x false=0 ∨ faceSlab n x false=2 := by
  by_cases hp : plane n x <;> simp [faceSlab,hp,not_lt.mpr h]

theorem normal_tangent_end {n x : ℕ} (hn : 1<n) (hx : x<2*n) :
    (faceSlab n (step n x) false=0 ∨
      faceSlab n (step n x) false=faceSlab n x true) := by
  by_cases h : x<n
  · have hb := normal_lower_safe hn hx (by simp [faceSlab,h])
    have hstep : step n x<2*n := Nat.mod_lt _ (by omega)
    by_cases hh : step n x<n
    · have e := tangent_at_low hstep hh
      simpa [faceSlab,h] using e
    · have hh' : step n x=n := by
        unfold high at hb
        omega
      simp [hh', faceSlab,plane]
  · have hb := normal_upper_safe hn hx (by simp [faceSlab,h])
    have hstep : step n x<2*n := Nat.mod_lt _ (by omega)
    by_cases hh : n≤step n x
    · have e := tangent_at_high hstep hh
      simpa [faceSlab,h] using e
    · have hh' : step n x=0 := by
        unfold low at hb
        omega
      simp [hh',faceSlab,plane]

theorem normal_tangent_start {n x : ℕ} (hx : x<2*n) :
    faceSlab n x false=0 ∨ faceSlab n x false=faceSlab n x true := by
  by_cases h : x<n
  · simpa [faceSlab,h] using tangent_at_low hx h
  · simpa [faceSlab,h] using tangent_at_high hx (le_of_not_gt h)

/-- Actual plaquette reads four positive links: inversion changes
orientation only, not support. -/
def faceLinks (n : ℕ) (p : Plaquette n) : Fin 4→ Link n :=
  ![(p.val.1,p.val.2.1),
    (advanceSite n p.val.1 p.val.2.1,p.val.2.2),
    (advanceSite n p.val.1 p.val.2.2,p.val.2.1),
    (p.val.1,p.val.2.2)]

theorem actual_face_link_support (n : ℕ) (a : Fin 4) (p : Plaquette n)
    (hn : 1<n) (k : Fin 4) :
    linkSlab n a (faceLinks n p k)=0 ∨
      linkSlab n a (faceLinks n p k)=plaquetteSlab n a p := by
  rcases p with ⟨⟨x,μ,ν⟩,hμν⟩
  have hneq : μ≠ν := ne_of_lt hμν
  have hx := (x a).isLt
  by_cases hu : μ=a
  · subst μ
    have hv : ν≠a := Ne.symm hneq
    have hv' : a≠ν := hneq
    fin_cases k <;>
      simp [faceLinks,linkSlab,plaquetteSlab,advance_normal,hv,hv'] <;>
      first | exact normal_tangent_start hx | exact normal_tangent_end hn hx
  · by_cases hv : ν=a
    · subst ν
      have hu' : a≠μ := Ne.symm hu
      fin_cases k <;>
        simp [faceLinks,linkSlab,plaquetteSlab,advance_normal,hu,hu'] <;>
        first | exact normal_tangent_start hx | exact normal_tangent_end hn hx
    · have hu' : a≠μ := Ne.symm hu
      have hv' : a≠ν := Ne.symm hv
      fin_cases k <;>
        simp [faceLinks,linkSlab,plaquetteSlab,advance_normal,hu,hv,hu',hv']

/-- Reflection of a tangential stored link uses the reflected tail;
for a normal link it uses the reflected head and inverts its value.
This map is the actual fine geometrical coordinate permutation. -/
def mirrorSite (n : ℕ) (a μ : Fin 4) (x : Fin 4→Fin (2*n)) : Fin 4→Fin (2*n) :=
  fun d => if d=a then
    ⟨reflectFaceBase n (x d).val (decide (μ=a)), Nat.mod_lt _ (by have := (x d).isLt; omega)⟩
    else x d

def mirrorLink (n : ℕ) (a : Fin 4) (e : Link n) : Link n :=
  (mirrorSite n a e.2 e.1, e.2)

theorem reflected_base_involutive {n x : ℕ} (_hn : 0<n) (hx : x<2*n) (normal : Bool) :
    reflectFaceBase n (reflectFaceBase n x normal) normal=x := by
  cases normal
  · simp only [reflectFaceBase,Bool.false_eq_true,ite_false]
    by_cases hz : x=0
    · simp [hz]
    · have hlt : 2*n-x<2*n := by omega
      rw [Nat.mod_eq_of_lt hlt]
      have e : 2*n-(2*n-x)=x := by omega
      rw [e,Nat.mod_eq_of_lt hx]
  · simp only [reflectFaceBase,ite_true]
    have hlt : 2*n-(x+1)<2*n := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have e : 2*n-(2*n-(x+1)+1)=x := by omega
    rw [e,Nat.mod_eq_of_lt hx]

theorem mirror_link_twice (n : ℕ) (a : Fin 4) :
    Function.Involutive (mirrorLink n a) := by
  rintro ⟨x,μ⟩
  unfold mirrorLink
  simp only [Prod.mk.injEq,and_true]
  funext d
  by_cases h : d=a
  · subst d
    apply Fin.ext
    simp only [mirrorSite]
    exact reflected_base_involutive (by have := (x a).isLt; omega) (x a).isLt _
  · simp [mirrorSite,h]

theorem mirror_link_slab (n : ℕ) (a : Fin 4) (e : Link n) (hn : 1<n) :
    linkSlab n a (mirrorLink n a e) =
      if linkSlab n a e=0 then 0 else if linkSlab n a e=1 then 2 else 1 := by
  rcases e with ⟨x,μ⟩
  by_cases h : μ=a
  · subst μ
    simp only [linkSlab,mirrorLink,mirrorSite,decide_true,ite_true]
    have hswap := normal_face_swap hn (x a).isLt
    rw [hswap]
    have hz : faceSlab n (x a).val true≠0 := by
      simp only [faceSlab,Bool.not_true,Bool.false_and,Bool.false_eq_true,ite_false]
      split <;> decide
    rw [if_neg hz]
  · simp only [linkSlab,mirrorLink,mirrorSite,h,decide_false,ite_true]
    exact tangential_face_swap hn (x a).isLt

#print axioms ActualHardTwoPlane432.face_plane
#print axioms ActualHardTwoPlane432.normal_lower_safe
#print axioms ActualHardTwoPlane432.normal_upper_safe
#print axioms ActualHardTwoPlane432.normal_face_swap
#print axioms ActualHardTwoPlane432.tangential_face_swap
#print axioms ActualHardTwoPlane432.actual_face_factor
#print axioms ActualHardTwoPlane432.advance_normal
#print axioms ActualHardTwoPlane432.normal_tangent_end
#print axioms ActualHardTwoPlane432.normal_tangent_start
#print axioms ActualHardTwoPlane432.actual_face_link_support
#print axioms ActualHardTwoPlane432.reflected_base_involutive
#print axioms ActualHardTwoPlane432.mirror_link_twice
#print axioms ActualHardTwoPlane432.mirror_link_slab

theorem reflected_step_base {n x : ℕ} (hx : x<2*n) :
    reflectFaceBase n (step n x) false = reflectFaceBase n x true := by
  simp only [reflectFaceBase,step,Bool.false_eq_true,ite_false,ite_true]
  by_cases h : x+1<2*n
  · rw [Nat.mod_eq_of_lt h]
  · have e : x+1=2*n := by omega
    rw [e,Nat.mod_self]
    simp

theorem step_reflected_base {n x : ℕ} (hx : x<2*n) :
    step n (reflectFaceBase n x true) = reflectFaceBase n x false := by
  simp only [reflectFaceBase,step,Bool.false_eq_true,ite_false,ite_true]
  have hlt : 2*n-(x+1)<2*n := by omega
  rw [Nat.mod_eq_of_lt hlt]
  have e : 2*n-(x+1)+1=2*n-x := by omega
  rw [e]

theorem mirror_tangent_advance (n : ℕ) (a μ ν : Fin 4)
    (x : Fin 4→Fin (2*n)) (hν : ν≠a) :
    mirrorSite n a μ (advanceSite n x ν) =
      advanceSite n (mirrorSite n a μ x) ν := by
  funext d
  apply Fin.ext
  by_cases hd : d=a
  · subst d
    simp [mirrorSite,advanceSite,Ne.symm hν]
  · by_cases h : d=ν <;> simp [mirrorSite,advanceSite,hd,h,hν]

theorem mirror_normal_advance (n : ℕ) (a μ : Fin 4)
    (x : Fin 4→Fin (2*n)) (hμ : μ≠a) :
    mirrorSite n a μ (advanceSite n x a) = mirrorSite n a a x := by
  funext d
  apply Fin.ext
  by_cases h : d=a
  · subst d
    simp only [mirrorSite,advanceSite,hμ,decide_false,decide_true,ite_true]
    exact reflected_step_base (x a).isLt
  · simp [mirrorSite,advanceSite,h]

theorem mirror_normal_tail (n : ℕ) (a μ : Fin 4)
    (x : Fin 4→Fin (2*n)) (hμ : μ≠a) :
    advanceSite n (mirrorSite n a a x) a = mirrorSite n a μ x := by
  funext d
  apply Fin.ext
  by_cases h : d=a
  · subst d
    simp only [mirrorSite,advanceSite,hμ,decide_false,decide_true,ite_true]
    exact step_reflected_base (x a).isLt
  · simp [mirrorSite,advanceSite,h]

section Holonomy
variable {G : Type} [Group G]

def reflectedU (n : ℕ) (a : Fin 4) (u : Link n→G) : Link n→G :=
  fun e => if e.2=a then (u (mirrorLink n a e))⁻¹ else u (mirrorLink n a e)

def faceHol (n : ℕ) (u : Link n→G) (x : Fin 4→Fin (2*n)) (μ ν : Fin 4) : G :=
  u (x,μ) * u (advanceSite n x μ,ν) * (u (advanceSite n x ν,μ))⁻¹ * (u (x,ν))⁻¹

theorem tangential_mirror_face (n : ℕ) (a μ ν : Fin 4)
    (u : Link n→G) (x : Fin 4→Fin (2*n)) (hμ : μ≠a) (hν : ν≠a) :
    faceHol n (reflectedU n a u) x μ ν =
    faceHol n u (mirrorSite n a μ x) μ ν := by
  have hm (z : Fin 4→Fin (2*n)) : mirrorSite n a ν z=mirrorSite n a μ z := by
    funext d; simp [mirrorSite,hμ,hν]
  simp only [faceHol,reflectedU,mirrorLink,hμ,hν,if_false,hm]
  rw [mirror_tangent_advance n a μ ν x hν,mirror_tangent_advance n a μ μ x hμ]

theorem normal_first_mirror_face (n : ℕ) (a ν : Fin 4)
    (u : Link n→G) (x : Fin 4→Fin (2*n)) (hν : ν≠a) :
    let y := mirrorSite n a a x
    faceHol n (reflectedU n a u) x a ν =
      (u (y,a))⁻¹ * (faceHol n u y a ν)⁻¹ * u (y,a) := by
  dsimp only
  simp only [faceHol,reflectedU,mirrorLink,hν,if_false,ite_true,inv_inv]
  rw [mirror_normal_advance n a ν x hν, mirror_tangent_advance n a a ν x hν,
      ←mirror_normal_tail n a ν x hν]
  group

theorem normal_second_mirror_face (n : ℕ) (a μ : Fin 4)
    (u : Link n→G) (x : Fin 4→Fin (2*n)) (hμ : μ≠a) :
    let y := mirrorSite n a a x
    faceHol n (reflectedU n a u) x μ a =
      (u (y,a))⁻¹ * (faceHol n u y μ a)⁻¹ * u (y,a) := by
  dsimp only
  simp only [faceHol,reflectedU,mirrorLink,hμ,if_false,ite_true,inv_inv]
  rw [mirror_normal_advance n a μ x hμ, mirror_tangent_advance n a a μ x hμ,
      ←mirror_normal_tail n a μ x hμ]
  group
end Holonomy

#print axioms ActualHardTwoPlane432.reflected_step_base
#print axioms ActualHardTwoPlane432.step_reflected_base
#print axioms ActualHardTwoPlane432.mirror_tangent_advance
#print axioms ActualHardTwoPlane432.mirror_normal_advance
#print axioms ActualHardTwoPlane432.mirror_normal_tail
#print axioms ActualHardTwoPlane432.tangential_mirror_face
#print axioms ActualHardTwoPlane432.normal_first_mirror_face
#print axioms ActualHardTwoPlane432.normal_second_mirror_face

/-- Actual reflected positive face base, choosing its normal axis if
present, otherwise either tangential direction (same reflection). -/
def mirrorFace (n : ℕ) (a : Fin 4) (p : Plaquette n) : Plaquette n :=
  ⟨(mirrorSite n a (if p.val.2.1=a then p.val.2.1 else p.val.2.2) p.val.1,
     p.val.2.1,p.val.2.2),p.property⟩

theorem mirror_face_twice (n : ℕ) (a : Fin 4) :
    Function.Involutive (mirrorFace n a) := by
  rintro ⟨⟨x,μ,ν⟩,h⟩
  apply Subtype.ext
  let d := if μ=a then μ else ν
  have e := mirror_link_twice n a (x,d)
  have ee := congrArg Prod.fst e
  change (mirrorSite n a d (mirrorSite n a d x),μ,ν)=(x,μ,ν)
  rw [show mirrorSite n a d (mirrorSite n a d x)=x from ee]

theorem mirror_face_slab (n : ℕ) (a : Fin 4) (p : Plaquette n) (hn : 1<n) :
    plaquetteSlab n a (mirrorFace n a p) =
      if plaquetteSlab n a p=0 then 0 else if plaquetteSlab n a p=1 then 2 else 1 := by
  rcases p with ⟨⟨x,μ,ν⟩,h⟩
  by_cases hu : μ=a
  · subst μ
    have hv : ν≠a := Ne.symm (ne_of_lt h)
    simpa [plaquetteSlab,mirrorFace,mirrorSite,linkSlab,mirrorLink] using mirror_link_slab n a (x,a) hn
  · by_cases hv : ν=a
    · subst ν
      simpa [plaquetteSlab,mirrorFace,mirrorSite,linkSlab,mirrorLink,hu] using mirror_link_slab n a (x,a) hn
    · simpa [plaquetteSlab,mirrorFace,mirrorSite,linkSlab,mirrorLink,hu,hv] using mirror_link_slab n a (x,ν) hn

section Weight
variable {G : Type} [Group G]
def faceWeight (n : ℕ) (w : G→ℝ) (u : Link n→G) (p : Plaquette n) : ℝ :=
  w (faceHol n u p.val.1 p.val.2.1 p.val.2.2)

theorem face_weight_exchange (n : ℕ) (a : Fin 4) (w : G→ℝ)
    (hw : ∀ g h, w (h⁻¹*g⁻¹*h)=w g) (u : Link n→G) (p : Plaquette n) :
    faceWeight n w (reflectedU n a u) p = faceWeight n w u (mirrorFace n a p) := by
  rcases p with ⟨⟨x,μ,ν⟩,h⟩
  by_cases hu : μ=a
  · subst μ
    have hv : ν≠a := Ne.symm (ne_of_lt h)
    simp only [faceWeight,mirrorFace,ite_true]
    rw [normal_first_mirror_face n a ν u x hv,hw]
  · by_cases hv : ν=a
    · subst ν
      simp only [faceWeight,mirrorFace,hu,if_false]
      rw [normal_second_mirror_face n a μ u x hu,hw]
    · have e : mirrorSite n a ν x=mirrorSite n a μ x := by
        funext d; simp [mirrorSite,hu,hv]
      simp only [faceWeight,mirrorFace,hu,if_false]
      rw [tangential_mirror_face n a μ ν u x hu hv,e]

def slabWeight (n : ℕ) (a : Fin 4) (w : G→ℝ) (u : Link n→G) (t : Fin 3) : ℝ :=
  ∏ p : Plaquette n, if plaquetteSlab n a p=t then faceWeight n w u p else 1

theorem reflected_lower_upper_weight (n : ℕ) (a : Fin 4) (hn : 1<n) (w : G→ℝ)
    (hw : ∀ g h, w (h⁻¹*g⁻¹*h)=w g) (u : Link n→G) :
    slabWeight n a w (reflectedU n a u) 1 = slabWeight n a w u 2 := by
  classical
  let E : Plaquette n ≃ Plaquette n :=
    ⟨mirrorFace n a,mirrorFace n a,mirror_face_twice n a,mirror_face_twice n a⟩
  unfold slabWeight
  rw [← E.prod_comp (fun p => if plaquetteSlab n a p=2 then faceWeight n w u p else 1)]
  apply Finset.prod_congr rfl
  intro p _
  change (if plaquetteSlab n a p=1 then faceWeight n w (reflectedU n a u) p else 1)=
    if plaquetteSlab n a (mirrorFace n a p)=2 then faceWeight n w u (mirrorFace n a p) else 1
  rw [face_weight_exchange n a w hw,mirror_face_slab n a p hn]
  generalize ht : plaquetteSlab n a p=t
  fin_cases t <;> simp
end Weight

#print axioms ActualHardTwoPlane432.mirror_face_twice
#print axioms ActualHardTwoPlane432.mirror_face_slab
#print axioms ActualHardTwoPlane432.face_weight_exchange
#print axioms ActualHardTwoPlane432.reflected_lower_upper_weight

/-- Literal Paper.Lattice uses ZMod period 2*n rather than Fin.
This adapter identifies both actual source link endpoints exactly. -/
def zSite (n : ℕ) (x : Fin 4→Fin (2*n)) : Fin 4→ZMod (2*n) :=
  fun d => ((x d).val : ZMod (2*n))

theorem zSite_advance (n : ℕ) (x : Fin 4→Fin (2*n)) (μ : Fin 4) :
    zSite n (advanceSite n x μ) = zSite n x + Pi.single μ 1 := by
  have hn : 0<2*n := by have := (x μ).isLt; omega
  letI : NeZero (2*n) := ⟨by omega⟩
  funext d
  by_cases h : d=μ
  · subst d
    simp [zSite,advanceSite,step,Nat.cast_add]
  · simp [zSite,advanceSite,h]

theorem zSite_mirror (n : ℕ) (a μ : Fin 4) (x : Fin 4→Fin (2*n)) (d : Fin 4) :
    zSite n (mirrorSite n a μ x) d =
      if d=a then -(zSite n x d + if μ=a then 1 else 0) else zSite n x d := by
  have hn : 0<2*n := by have := (x a).isLt; omega
  letI : NeZero (2*n) := ⟨by omega⟩
  by_cases hd : d=a
  · subst d
    by_cases hμ : μ=a
    · subst μ
      have hle : (x a).val+1≤2*n := by have := (x a).isLt; omega
      simp only [zSite,mirrorSite,decide_true,ite_true,reflectFaceBase]
      rw [ZMod.natCast_mod, Nat.cast_sub hle,Nat.cast_add,Nat.cast_one]
      simp
    · have hle : (x a).val≤2*n := (x a).isLt.le
      simp only [zSite,mirrorSite,hμ,decide_false,ite_true,reflectFaceBase,
        Bool.false_eq_true,ite_false,add_zero]
      rw [ZMod.natCast_mod,Nat.cast_sub hle]
      simp
  · simp [zSite,mirrorSite,hd]

/-- The exact author positive plaquette convention writes the inverse
of the two-link opposite path, equal to our four-link expression. -/
theorem literal_author_face {G : Type} [Group G] (n : ℕ)
    (u : (Fin 4→ZMod (2*n)) × Fin 4→G) (x : Fin 4→Fin (2*n)) (μ ν : Fin 4) :
    faceHol n (fun e=>u (zSite n e.1,e.2)) x μ ν =
      u (zSite n x,μ) * u (zSite n x + Pi.single μ 1,ν) *
        (u (zSite n x,ν)*u (zSite n x + Pi.single ν 1,μ))⁻¹ := by
  simp only [faceHol,zSite_advance,mul_inv_rev]
  group


theorem zSite_bijective (n : ℕ) (hn : 0<n) : Function.Bijective (zSite n) := by
  letI : NeZero (2*n) := ⟨by omega⟩
  constructor
  · intro x y h
    funext d
    apply Fin.ext
    have e := congrArg (fun u : Fin 4→ZMod (2*n) => (u d).val) h
    simpa [zSite,ZMod.val_natCast_of_lt (x d).isLt,ZMod.val_natCast_of_lt (y d).isLt] using e
  · intro z
    refine ⟨fun d=>⟨(z d).val,ZMod.val_lt _⟩,?_⟩
    funext d
    simp [zSite]


theorem literal_fineSite_val (n : ℕ) (x : ZMod n) :
    (((2*x.val+1 : ℕ) : ZMod (2*n))).val = fineSite n x.val := by
  rw [ZMod.val_natCast]
  rfl

#print axioms ActualHardTwoPlane432.literal_fineSite_val
#print axioms ActualHardTwoPlane432.zSite_bijective
#print axioms ActualHardTwoPlane432.zSite_advance
#print axioms ActualHardTwoPlane432.zSite_mirror
#print axioms ActualHardTwoPlane432.literal_author_face

/-- Literal author's full over-all-directions Wilson product, with
identity on unordered/repeated direction pairs. -/
def authorWeight {G : Type} [Group G] (n : ℕ) [NeZero (2*n)] (w : G→ℝ)
    (u : (Fin 4→ZMod (2*n))×Fin 4→G) : ℝ :=
  ∏ p : (Fin 4→ZMod (2*n)) × Fin 4 × Fin 4,
    if p.2.1<p.2.2 then w (u (p.1,p.2.1) *
      u (p.1+Pi.single p.2.1 1,p.2.2) *
      (u (p.1,p.2.2)*u (p.1+Pi.single p.2.2 1,p.2.1))⁻¹)
    else 1

theorem author_weight_eq_actual_product {G : Type} [Group G] (n : ℕ) [NeZero (2*n)]
    (hn : 0<n) (w : G→ℝ) (u : (Fin 4→ZMod (2*n))×Fin 4→G) :
    authorWeight n w u =
    ∏ p : Plaquette n, faceWeight n w (fun e=>u (zSite n e.1,e.2)) p := by
  classical
  let E : ((Fin 4→Fin (2*n))×Fin 4×Fin 4) ≃ ((Fin 4→ZMod (2*n))×Fin 4×Fin 4) :=
    (Equiv.ofBijective (zSite n) (zSite_bijective n hn)).prodCongr (Equiv.refl _)
  let f : (Fin 4→ZMod (2*n))×Fin 4×Fin 4→ℝ := fun p =>
    if p.2.1<p.2.2 then w (u (p.1,p.2.1) * u (p.1+Pi.single p.2.1 1,p.2.2) *
      (u (p.1,p.2.2)*u (p.1+Pi.single p.2.2 1,p.2.1))⁻¹) else 1
  change (∏ p, f p) = _
  rw [← E.prod_comp f]
  change (∏ p, (f ∘ E) p) = _
  have h := Fintype.prod_subtype_mul_prod_subtype
      (fun p : (Fin 4→Fin (2*n))×Fin 4×Fin 4=>p.2.1<p.2.2) (f ∘ E)
  rw [← h]
  have hbad : (∏ p : {p : (Fin 4→Fin (2*n))×Fin 4×Fin 4 // ¬(p.2.1<p.2.2)}, (f ∘ E) p.val)=1 := by
    apply Finset.prod_eq_one
    intro p _
    have hp := p.property
    simp [f,E,hp]
  rw [hbad,mul_one]
  apply Finset.prod_congr rfl
  intro p _
  have hp := p.property
  change (if p.val.2.1<p.val.2.2 then w (u (zSite n p.val.1,p.val.2.1) *
    u (zSite n p.val.1+Pi.single p.val.2.1 1,p.val.2.2) *
    (u (zSite n p.val.1,p.val.2.2)*u (zSite n p.val.1+Pi.single p.val.2.2 1,p.val.2.1))⁻¹)
    else 1) = faceWeight n w (fun e=>u (zSite n e.1,e.2)) p
  rw [if_pos hp]
  unfold faceWeight
  rw [literal_author_face n u p.val.1 p.val.2.1 p.val.2.2]

#print axioms ActualHardTwoPlane432.author_weight_eq_actual_product

open MeasureTheory
section AuthorHaar
variable {G : Type} [MeasurableSpace G] {ρ : Measure G} [IsProbabilityMeasure ρ]

theorem author_haar_reindex (n : ℕ) [NeZero (2*n)] (hn : 0<n) :
    MeasurePreserving (fun (u : (Fin 4→ZMod (2*n))×Fin 4→G) (e : Link n) =>
      u (zSite n e.1,e.2))
      (Measure.pi fun _ : (Fin 4→ZMod (2*n))×Fin 4 => ρ)
      (Measure.pi fun _ : Link n=>ρ) := by
  let E : Link n ≃ ((Fin 4→ZMod (2*n))×Fin 4) :=
    (Equiv.ofBijective (zSite n) (zSite_bijective n hn)).prodCongr (Equiv.refl _)
  have hfun : (fun (u : (Fin 4→ZMod (2*n))×Fin 4→G) (e : Link n) =>
      u (zSite n e.1,e.2)) =
      (MeasurableEquiv.piCongrLeft (fun _ : Link n=>G) E.symm :
      (((Fin 4→ZMod (2*n))×Fin 4)→G)→(Link n→G)) := by
    funext u e
    have h := MeasurableEquiv.piCongrLeft_apply_apply (β:=fun _ : Link n=>G) E.symm u (E e)
    rw [E.symm_apply_apply] at h
    exact h.symm
  rw [hfun]
  exact measurePreserving_piCongrLeft (α:=fun _ : Link n=>G) (fun _ => ρ) E.symm
end AuthorHaar

section Read
variable {G : Type} [Group G]

theorem face_read_congr (n : ℕ) (p : Plaquette n) (w : G→ℝ) (u v : Link n→G)
    (h : ∀ k : Fin 4, u (faceLinks n p k)=v (faceLinks n p k)) :
    faceWeight n w u p = faceWeight n w v p := by
  classical
  have e0 := h 0
  have e1 := h 1
  have e2 := h 2
  have e3 := h 3
  change u (p.val.1,p.val.2.1)=v (p.val.1,p.val.2.1) at e0
  change u (advanceSite n p.val.1 p.val.2.1,p.val.2.2)=
    v (advanceSite n p.val.1 p.val.2.1,p.val.2.2) at e1
  change u (advanceSite n p.val.1 p.val.2.2,p.val.2.1)=
    v (advanceSite n p.val.1 p.val.2.2,p.val.2.1) at e2
  change u (p.val.1,p.val.2.2)=v (p.val.1,p.val.2.2) at e3
  simp only [faceWeight,faceHol,e0,e1,e2,e3]

theorem slab_read_congr (n : ℕ) (a : Fin 4) (hn : 1<n)
    (w : G→ℝ) (u v : Link n→G) (t : Fin 3)
    (h : ∀ e : Link n, linkSlab n a e=0 ∨ linkSlab n a e=t → u e=v e) :
    slabWeight n a w u t=slabWeight n a w v t := by
  unfold slabWeight
  apply Finset.prod_congr rfl
  intro p _
  by_cases hp : plaquetteSlab n a p=t
  · rw [if_pos hp,if_pos hp]
    apply face_read_congr
    intro k
    apply h
    have he := actual_face_link_support n a p hn k
    rw [hp] at he
    exact he
  · rw [if_neg hp,if_neg hp]
end Read

#print axioms ActualHardTwoPlane432.slab_read_congr
#print axioms ActualHardTwoPlane432.author_haar_reindex
#print axioms ActualHardTwoPlane432.face_read_congr

section Three
variable {G : Type} [Group G]
def stitchRaw (n : ℕ) (a : Fin 4) (g x y : Link n→G) : Link n→G :=
  fun e => if linkSlab n a e=0 then g e else if linkSlab n a e=1 then x e else y e
def mixRaw (n : ℕ) (a : Fin 4) (g x : Link n→G) : Link n→G :=
  fun e => if linkSlab n a e=0 then g e else x e

theorem shared_mirror_fixed (n : ℕ) (a : Fin 4) (e : Link n)
    (he : linkSlab n a e=0) : mirrorLink n a e=e ∧ e.2≠a := by
  rcases e with ⟨x,μ⟩
  have h := (face_plane n (x a).val (decide (μ=a))).mp he
  have hμ : μ≠a := by
    intro heq
    subst μ
    simp at h
  refine ⟨?_,hμ⟩
  unfold mirrorLink
  simp only [Prod.mk.injEq,and_true]
  funext d
  by_cases hd : d=a
  · subst d
    apply Fin.ext
    simp only [mirrorSite,hμ,decide_false,ite_true]
    rcases h.2 with hz|hz
    · simp [reflectFaceBase,hz]
    · have hlt := (x a).isLt
      have hh : 2*n-n=n := by omega
      simp [reflectFaceBase,hz,hh,Nat.mod_eq_of_lt (show n<2*n by omega)]
  · simp [mirrorSite,hd]

theorem reflected_mix (n : ℕ) (a : Fin 4) (hn : 1<n) (g y : Link n→G) :
    reflectedU n a (mixRaw n a g y)=mixRaw n a g (reflectedU n a y) := by
  funext e
  by_cases h : linkSlab n a e=0
  · have hf := shared_mirror_fixed n a e h
    simp [reflectedU,mixRaw,h,hf.1,hf.2]
  · have hm : linkSlab n a (mirrorLink n a e)≠0 := by
      rw [mirror_link_slab n a e hn,if_neg h]
      split <;> decide
    simp [reflectedU,mixRaw,h,hm]

theorem stitch_shared_weight (n : ℕ) (a : Fin 4) (hn : 1<n)
    (w : G→ℝ) (g x y : Link n→G) :
    slabWeight n a w (stitchRaw n a g x y) 0=slabWeight n a w g 0 := by
  apply slab_read_congr n a hn
  intro e h
  have he : linkSlab n a e=0 := h.elim id id
  simp [stitchRaw,he]

theorem stitch_lower_weight (n : ℕ) (a : Fin 4) (hn : 1<n)
    (w : G→ℝ) (g x y : Link n→G) :
    slabWeight n a w (stitchRaw n a g x y) 1=slabWeight n a w (mixRaw n a g x) 1 := by
  apply slab_read_congr n a hn
  intro e h
  rcases h with h|h <;> simp [stitchRaw,mixRaw,h]

theorem stitch_upper_weight (n : ℕ) (a : Fin 4) (hn : 1<n)
    (w : G→ℝ) (g x y : Link n→G) :
    slabWeight n a w (stitchRaw n a g x y) 2=slabWeight n a w (mixRaw n a g y) 2 := by
  apply slab_read_congr n a hn
  intro e h
  rcases h with h|h <;> simp [stitchRaw,mixRaw,h]

theorem all_slabs_product (n : ℕ) (a : Fin 4) (w : G→ℝ) (u : Link n→G) :
    (∏ p : Plaquette n,faceWeight n w u p)=
    slabWeight n a w u 0*slabWeight n a w u 1*slabWeight n a w u 2 := by
  unfold slabWeight
  rw [←Finset.prod_mul_distrib,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p _
  generalize h : plaquetteSlab n a p=t
  fin_cases t <;> simp

/-- Exact actual three-copy gauge weight, with shared boundary and
the SAME lower half scalar law after upper reflection. -/
theorem physical_three_weight (n : ℕ) (a : Fin 4) (hn : 1<n)
    (w : G→ℝ) (hw : ∀ g h, w (h⁻¹*g⁻¹*h)=w g) (g x y : Link n→G) :
    (∏ p : Plaquette n, faceWeight n w (stitchRaw n a g x y) p)=
      slabWeight n a w g 0 *
      slabWeight n a w (mixRaw n a g x) 1 *
      slabWeight n a w (mixRaw n a g (reflectedU n a y)) 1 := by
  rw [all_slabs_product n a w,stitch_shared_weight n a hn,stitch_lower_weight n a hn,
    stitch_upper_weight n a hn,←reflected_lower_upper_weight n a hn w hw,
    reflected_mix n a hn]
end Three

#print axioms ActualHardTwoPlane432.shared_mirror_fixed
#print axioms ActualHardTwoPlane432.reflected_mix
#print axioms ActualHardTwoPlane432.stitch_shared_weight
#print axioms ActualHardTwoPlane432.stitch_lower_weight
#print axioms ActualHardTwoPlane432.stitch_upper_weight
#print axioms ActualHardTwoPlane432.all_slabs_product
#print axioms ActualHardTwoPlane432.physical_three_weight
open MeasureTheory
variable {G : Type} [MeasurableSpace G] [Inv G] [MeasurableInv G]
variable {ρ : Measure G} [IsProbabilityMeasure ρ] [Measure.IsInvInvariant ρ]

/-- Actual reflected positive link field, normal link inverted. -/
def mirrorField (n : ℕ) (a : Fin 4) (u : Link n → G) : Link n → G :=
  fun e => if e.2=a then (u (mirrorLink n a e))⁻¹ else u (mirrorLink n a e)

theorem mirror_field_law (n : ℕ) (a : Fin 4) :
    let m := Measure.pi (fun _ : Link n=>ρ)
    MeasurePreserving (mirrorField (G:=G) n a) m m := by
  classical
  let E : Link n ≃ Link n :=
    ⟨mirrorLink n a, mirrorLink n a, mirror_link_twice n a, mirror_link_twice n a⟩
  let m := Measure.pi (fun _ : Link n=>ρ)
  have hp : MeasurePreserving (fun (u : Link n→G) e => u (mirrorLink n a e)) m m := by
    have hfun : (fun (u : Link n→G) e => u (mirrorLink n a e)) =
      (MeasurableEquiv.piCongrLeft (fun _ : Link n=>G) E : (Link n→G)→(Link n→G)) := by
      funext u e
      have h := MeasurableEquiv.piCongrLeft_apply_apply (β:=fun _ : Link n=>G) E u (E e)
      have he : E (E e)=e := mirror_link_twice n a e
      rw [he] at h
      exact h.symm
    rw [hfun]
    exact measurePreserving_piCongrLeft (α:=fun _ : Link n=>G) (fun _ => ρ) E
  have hi : MeasurePreserving
      (fun (u : Link n→G) e => if e.2=a then (u e)⁻¹ else u e) m m := by
    change MeasurePreserving (fun (u : Link n→G) e => if e.2=a then (u e)⁻¹ else u e) (Measure.pi (fun _ : Link n=>ρ)) (Measure.pi (fun _ : Link n=>ρ))
    exact measurePreserving_pi (fun _ : Link n=>ρ) (fun _ : Link n=>ρ)
      (f := fun e (g : G) => if e.2=a then g⁻¹ else g) (by
      intro e
      by_cases h : e.2=a
      · simpa [h] using Measure.measurePreserving_inv ρ
      · simp only [h,if_false]
        exact MeasurePreserving.id ρ)
  exact hi.comp hp

#print axioms ActualHardTwoPlane432.mirror_field_law
end ActualHardTwoPlane432
noncomputable section
namespace ActualHardTwoHaarSplit432
open MeasureTheory Set
open scoped BigOperators
variable {I X : Type} [Fintype I] [MeasurableSpace X]
variable {ρ : Measure X} [IsProbabilityMeasure ρ]

/-- Actual link class tag from the hard-two plane is 0 shared
boundary, 1 lower slab, 2 upper slab. Sample three independent
copies of the finite probability product, keeping each link once.
Unused coordinates integrate to one. -/
def stitch3 (tag : I→Fin 3) (z : (I→X) × ((I→X) × (I→X))) : I→X :=
  fun i => if tag i=0 then z.1 i else if tag i=1 then z.2.1 i else z.2.2 i

omit [Fintype I] in
theorem stitch3_measurable (tag : I→Fin 3) : Measurable (stitch3 (X:=X) tag) := by
  apply measurable_pi_iff.mpr
  intro i
  by_cases h0 : tag i=0
  · simpa only [stitch3,if_pos h0,Function.comp_def] using
      (measurable_pi_apply i (X:=fun _ : I=>X)).comp
        (measurable_fst (β:=(I→X)×(I→X)))
  · by_cases h1 : tag i=1
    · simpa only [stitch3,if_neg h0,if_pos h1,Function.comp_def] using
        (measurable_pi_apply i (X:=fun _ : I=>X)).comp
          ((measurable_fst (β:=I→X)).comp (measurable_snd (α:=I→X)))
    · simpa only [stitch3,if_neg h0,if_neg h1,Function.comp_def] using
        (measurable_pi_apply i (X:=fun _ : I=>X)).comp
          ((measurable_snd (α:=I→X)).comp (measurable_snd (α:=I→X)))

/-- Exact product Haar probability law, with no conditioning on
a fixed boundary value of measure zero. -/
theorem stitch3_law (tag : I→Fin 3) :
    let m := Measure.pi (fun _ : I => ρ)
    MeasurePreserving (stitch3 (X:=X) tag) (m.prod (m.prod m)) m := by
  refine ⟨stitch3_measurable tag, (Measure.pi_eq fun s hs=>?_).symm⟩
  let u (i : I) := if tag i=0 then s i else univ
  let v (i : I) := if tag i=1 then s i else univ
  let w (i : I) := if tag i=2 then s i else univ
  have htag (i : I) : tag i=0 ∨ tag i=1 ∨ tag i=2 := by omega
  have e : stitch3 (X:=X) tag ⁻¹' univ.pi s =
      (univ.pi u) ×ˢ ((univ.pi v) ×ˢ (univ.pi w)) := by
    ext z
    simp only [mem_preimage,mem_pi,mem_univ,true_implies,mem_prod]
    constructor
    · intro h
      refine ⟨?_,?_,?_⟩
      · intro i
        by_cases hi : tag i=0
        · simpa [stitch3,u,hi] using h i
        · simp [u,hi]
      · intro i
        by_cases hi : tag i=1
        · have h0 : tag i≠0 := by omega
          simpa [stitch3,v,hi,h0] using h i
        · simp [v,hi]
      · intro i
        by_cases hi : tag i=2
        · have h0 : tag i≠0 := by omega
          have h1 : tag i≠1 := by omega
          simpa [stitch3,w,hi,h0,h1] using h i
        · simp [w,hi]
    · rintro ⟨hu,hv,hw⟩ i
      rcases htag i with hi|hi|hi
      · simpa [stitch3,u,hi] using hu i
      · have h0 : tag i≠0 := by omega
        simpa [stitch3,v,hi,h0] using hv i
      · have h0 : tag i≠0 := by omega
        have h1 : tag i≠1 := by omega
        simpa [stitch3,w,hi,h0,h1] using hw i
  rw [Measure.map_apply (stitch3_measurable tag) (MeasurableSet.univ_pi hs),e,
      Measure.prod_prod,Measure.prod_prod,Measure.pi_pi,Measure.pi_pi,
      Measure.pi_pi,← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rcases htag i with hi|hi|hi <;> simp [u,v,w,hi]

/-- Whole actual finite kernel integral (including bounded Borel
word coefficients) after independent shared/lower/upper link draws.
No conditional density or pointwise vacuum is divided. -/
theorem stitch3_integral (tag : I→Fin 3) (F : (I→X)→ℂ)
    (hF : Integrable F (Measure.pi (fun _ : I=>ρ))) :
    let m := Measure.pi (fun _ : I=>ρ)
    (∫ g, ∫ x, ∫ y, F (stitch3 tag (g,x,y)) ∂m ∂m ∂m) =
      ∫ z, F z ∂m := by
  let m := Measure.pi (fun _ : I=>ρ)
  let T := stitch3 (X:=X) tag
  have hT : MeasurePreserving T (m.prod (m.prod m)) m := stitch3_law tag
  have hcomp : Integrable (F ∘ T) (m.prod (m.prod m)) :=
    hT.integrable_comp_of_integrable hF
  have hmap : (∫ z, (F ∘ T) z ∂m.prod (m.prod m)) = ∫ z,F z ∂m := by
    have hf : AEStronglyMeasurable F (Measure.map T (m.prod (m.prod m))) := by
      rw [hT.map_eq]
      exact hF.aestronglyMeasurable
    have h := (integral_map hT.measurable.aemeasurable hf).symm
    rw [hT.map_eq] at h
    exact h
  have his : (∫ z, (F ∘ T) z ∂m.prod (m.prod m)) =
      ∫ g, ∫ xy, (F ∘ T) (g,xy) ∂m.prod m ∂m :=
    integral_prod _ hcomp
  change (∫ g, ∫ x, ∫ y, (F ∘ T) (g,x,y) ∂m ∂m ∂m) = ∫ z,F z ∂m
  rw [← hmap,his]
  apply integral_congr_ae
  filter_upwards [hcomp.prod_right_ae] with g hg
  exact (integral_prod _ hg).symm

#print axioms ActualHardTwoHaarSplit432.stitch3_measurable
#print axioms ActualHardTwoHaarSplit432.stitch3_law
#print axioms ActualHardTwoHaarSplit432.stitch3_integral
end ActualHardTwoHaarSplit432
noncomputable section
namespace ActualHardTwoBoundaryGram432
open MeasureTheory
open scoped ComplexConjugate
variable {X : Type} [MeasurableSpace X] {m : Measure X}

/-- One actual reflected heat-endcap Gram entry, at a held shared
fine boundary. A includes the positive-half Wilson/collar factor. -/
theorem rank_one_reflected_integral (R : X→X) (hR : MeasurePreserving R m m)
    (A : X→ℂ) (hA : Integrable A m) (r : ℝ) :
    (∫ x, ∫ y, (r:ℂ)*conj (A x)*A (R y) ∂m ∂m) =
       (r:ℂ)*conj (∫ x,A x ∂m)*(∫ x,A x ∂m) := by
  have ha : AEStronglyMeasurable A (Measure.map R m) := by
    rw [hR.map_eq]
    exact hA.aestronglyMeasurable
  have hc : (∫ y,A (R y) ∂m)= ∫ y,A y ∂m := by
    have hh := (integral_map hR.measurable.aemeasurable ha).symm
    rw [hR.map_eq] at hh
    exact hh
  simp_rw [integral_const_mul,hc]
  rw [integral_mul_const,integral_const_mul,integral_conj]

theorem rank_one_reflected_nonneg (R : X→X) (hR : MeasurePreserving R m m)
    (A : X→ℂ) (hA : Integrable A m) (r : ℝ) (hr : 0≤r) :
    0≤(∫ x, ∫ y, (r:ℂ)*conj (A x)*A (R y) ∂m ∂m).re := by
  rw [rank_one_reflected_integral R hR A hA r, mul_assoc]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rw [Complex.conj_re,Complex.conj_im]
  have h : 0≤(∫ x,A x ∂m).re*(∫ x,A x ∂m).re-
      -(∫ x,A x ∂m).im*(∫ x,A x ∂m).im := by rw [neg_mul,sub_neg_eq_add]; exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  exact mul_nonneg hr h

/-- Integration over the one genuinely shared fine boundary; no
pointwise or half-vacuum normalization. -/
theorem shared_boundary_nonneg {Y : Type} [MeasurableSpace Y] (μ : Measure Y)
    (R : X→X) (hR : MeasurePreserving R m m) (A : Y→X→ℂ)
    (hA : ∀ g, Integrable (A g) m) (r : Y→ℝ) (hr : ∀ g,0≤r g)
    (hI : Integrable (fun g=>∫ x,∫ y,(r g:ℂ)*conj (A g x)*A g (R y) ∂m ∂m) μ) :
    0≤(∫ g,∫ x,∫ y,(r g:ℂ)*conj (A g x)*A g (R y) ∂m ∂m ∂μ).re := by
  have hh := integral_re hI
  change (∫ g,(∫ x,∫ y,(r g:ℂ)*conj (A g x)*A g (R y) ∂m ∂m).re ∂μ) =
    (∫ g,∫ x,∫ y,(r g:ℂ)*conj (A g x)*A g (R y) ∂m ∂m ∂μ).re at hh
  rw [← hh]
  exact integral_nonneg fun g=>rank_one_reflected_nonneg R hR (A g) (hA g) (r g) (hr g)

#print axioms rank_one_reflected_integral
#print axioms rank_one_reflected_nonneg
#print axioms shared_boundary_nonneg
end ActualHardTwoBoundaryGram432

noncomputable section
namespace ActualHardTwoPlane432
open MeasureTheory
open scoped ComplexConjugate
variable {G : Type} [Group G] [MeasurableSpace G] [MeasurableInv G]
variable {ρ : Measure G} [IsProbabilityMeasure ρ] [Measure.IsInvInvariant ρ]

/-- Exact gauge-only weighting of one physical heat rank-one endcap
before all gauge read variables are integrated. Full heat expansion
supplies hKernel, not a claim for the unfiltered overlap kernel. -/
theorem physical_rank_one_gram (n : ℕ) (a : Fin 4) (hn : 1<n)
    (w : G→ℝ) (hw : ∀ g h, w (h⁻¹*g⁻¹*h)=w g) (hwpos : ∀ g,0≤w g)
    (F : (Link n→G)→ℂ) (A : (Link n→G)→(Link n→G)→ℂ)
    (hF : Integrable F (Measure.pi (fun _ : Link n=>ρ)))
    (hKernel : ∀ g x y : Link n→G,
      F (stitchRaw n a g x y) =
      (↑(∏ p : Plaquette n, faceWeight n w (stitchRaw n a g x y) p):ℂ) *
        conj (A g x) * A g (reflectedU n a y))
    (hA : ∀ g, Integrable (fun x => (slabWeight n a w (mixRaw n a g x) 1:ℂ)*A g x)
      (Measure.pi (fun _ : Link n=>ρ))) :
    0≤(∫ z,F z ∂Measure.pi (fun _ : Link n=>ρ)).re := by
  let m := Measure.pi (fun _ : Link n=>ρ)
  let B (g x : Link n→G) := (slabWeight n a w (mixRaw n a g x) 1:ℂ)*A g x
  let r (g : Link n→G) := slabWeight n a w g 0
  let R := reflectedU (G:=G) n a
  have hR : MeasurePreserving R m m := mirror_field_law n a
  have hT : MeasurePreserving (fun z : (Link n→G)×((Link n→G)×(Link n→G)) =>
      stitchRaw n a z.1 z.2.1 z.2.2) (m.prod (m.prod m)) m :=
    ActualHardTwoHaarSplit432.stitch3_law (linkSlab n a)
  have hcomp : Integrable (fun z : (Link n→G)×((Link n→G)×(Link n→G)) =>
      F (stitchRaw n a z.1 z.2.1 z.2.2)) (m.prod (m.prod m)) :=
    hT.integrable_comp_of_integrable hF
  have hI : Integrable (fun g => ∫ x,∫ y,F (stitchRaw n a g x y) ∂m ∂m) m := by
    have hg := hcomp.integral_prod_left
    apply hg.congr
    filter_upwards [hcomp.prod_right_ae] with g hg'
    exact integral_prod _ hg'
  have hpoint (g x y : Link n→G) : F (stitchRaw n a g x y) =
      (r g:ℂ)*conj (B g x)*B g (R y) := by
    rw [hKernel,physical_three_weight n a hn w hw]
    simp [B,r,R,map_mul]
    ring
  have hI' : Integrable (fun g => ∫ x,∫ y,(r g:ℂ)*conj (B g x)*B g (R y) ∂m ∂m) m := by
    simpa only [hpoint] using hI
  have hr (g : Link n→G) : 0≤r g := by
    unfold r slabWeight
    apply Finset.prod_nonneg
    intro p _
    split
    · exact hwpos _
    · exact zero_le_one
  have hpos := ActualHardTwoBoundaryGram432.shared_boundary_nonneg m R hR B hA r hr hI'
  have hFF : (∫ g,∫ x,∫ y,F (stitchRaw n a g x y) ∂m ∂m ∂m)=∫ z,F z ∂m :=
    ActualHardTwoHaarSplit432.stitch3_integral (linkSlab n a) F hF
  rw [←hFF]
  simpa only [hpoint] using hpos

#print axioms ActualHardTwoPlane432.physical_rank_one_gram

/-- Literal author Wilson times a genuine rank-one finite heat
kernel. GaugeField uses the native ZMod coordinate product. -/
theorem literal_author_rank_one_gram (n : ℕ) [NeZero (2*n)] (a : Fin 4)
    (hn : 1<n) (w : G→ℝ) (hw : ∀ g h, w (h⁻¹*g⁻¹*h)=w g) (hwpos : ∀ g,0≤w g)
    (K : (Link n→G)→ℂ) (A : (Link n→G)→(Link n→G)→ℂ)
    (hF : Integrable (fun z : Link n→G=>↑(∏ p : Plaquette n,faceWeight n w z p)*K z)
      (Measure.pi (fun _ : Link n=>ρ)))
    (hKernel : ∀ g x y : Link n→G,
      K (stitchRaw n a g x y)=conj (A g x)*A g (reflectedU n a y))
    (hA : ∀ g, Integrable (fun x => (slabWeight n a w (mixRaw n a g x) 1:ℂ)*A g x)
      (Measure.pi (fun _ : Link n=>ρ))) :
    0≤(∫ u : ((Fin 4→ZMod (2*n))×Fin 4→G),
      (authorWeight n w u:ℂ)*K (fun e=>u (zSite n e.1,e.2))
      ∂Measure.pi (fun _ : (Fin 4→ZMod (2*n))×Fin 4=>ρ)).re := by
  let m := Measure.pi (fun _ : Link n=>ρ)
  let mA := Measure.pi (fun _ : (Fin 4→ZMod (2*n))×Fin 4=>ρ)
  let pull (u : (Fin 4→ZMod (2*n))×Fin 4→G) : Link n→G := fun e=>u (zSite n e.1,e.2)
  let F (z : Link n→G) : ℂ := ↑(∏ p : Plaquette n,faceWeight n w z p)*K z
  have hT : MeasurePreserving pull mA m := author_haar_reindex n (by omega)
  have hmeas : AEStronglyMeasurable F (Measure.map pull mA) := by
    rw [hT.map_eq]
    exact hF.aestronglyMeasurable
  have hmap : (∫ u,F (pull u) ∂mA)=∫ z,F z ∂m := by
    have h := (integral_map hT.measurable.aemeasurable hmeas).symm
    rw [hT.map_eq] at h
    exact h
  have hpos : 0≤(∫ z,F z ∂m).re := by
    apply physical_rank_one_gram n a hn w hw hwpos F A hF _ hA
    intro g x y
    simp only [F,hKernel]
    rw [mul_assoc]
  change 0≤(∫ u,(authorWeight n w u:ℂ)*K (pull u) ∂mA).re
  have hEq : (fun u=>(authorWeight n w u:ℂ)*K (pull u))=(fun u=>F (pull u)) := by
    funext u
    rw [author_weight_eq_actual_product n (by omega) w u]
  rw [hEq,hmap]
  exact hpos

/-- Finite heat Gram sums over actual rank-one terms, before either
cutoff or the physical source comparison. -/
theorem physical_finite_gram (n : ℕ) (a : Fin 4) (hn : 1<n)
    (w : G→ℝ) (hw : ∀ g h, w (h⁻¹*g⁻¹*h)=w g) (hwpos : ∀ g,0≤w g)
    {J : Type} (s : Finset J)
    (F : J→(Link n→G)→ℂ) (A : J→(Link n→G)→(Link n→G)→ℂ)
    (hF : ∀ j ∈ s, Integrable (F j) (Measure.pi (fun _ : Link n=>ρ)))
    (hKernel : ∀ j ∈ s, ∀ g x y : Link n→G,
      F j (stitchRaw n a g x y) =
      (↑(∏ p : Plaquette n,faceWeight n w (stitchRaw n a g x y) p):ℂ) *
        conj (A j g x) * A j g (reflectedU n a y))
    (hA : ∀ j ∈ s, ∀ g, Integrable (fun x => (slabWeight n a w (mixRaw n a g x) 1:ℂ)*A j g x)
      (Measure.pi (fun _ : Link n=>ρ))) :
    0≤(∫ z,∑ j ∈ s,F j z ∂Measure.pi (fun _ : Link n=>ρ)).re := by
  rw [integral_finsetSum s hF,Complex.re_sum]
  apply Finset.sum_nonneg
  intro j hj
  exact physical_rank_one_gram n a hn w hw hwpos (F j) (A j) (hF j hj)
    (hKernel j hj) (hA j hj)

#print axioms ActualHardTwoPlane432.literal_author_rank_one_gram
#print axioms ActualHardTwoPlane432.physical_finite_gram
end ActualHardTwoPlane432
noncomputable section
namespace ActualHeatEulerRoster432
open Matrix
open scoped BigOperators
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
abbrev Mat (I : Type) := Matrix I I ℂ

/-- Actual TwistedVacuum.Dynamics corrected layer's finite channel roster. -/
def channel (r : ℝ) (A : Mat I) (D : J→Mat I) : Option J→Mat I
  | none => 1 + (r:ℂ) • A
  | some j => (Real.sqrt r:ℂ) • D j

def layer (r : ℝ) (A B : Mat I) (D E : J→Mat I) (X : Mat I) :=
  (1+(r:ℂ) • A)*X*(1+(r:ℂ) • B)ᴴ + (r:ℂ) • ∑ j, D j * X * (E j)ᴴ

omit [DecidableEq I] in
theorem channel_pair (r : ℝ) (hr : 0≤r) (D E X : Mat I) :
    ((Real.sqrt r:ℂ) • D)*X*((Real.sqrt r:ℂ) • E)ᴴ = (r:ℂ) • (D*X*Eᴴ) := by
  have hs : star (Real.sqrt r:ℂ) = (Real.sqrt r:ℂ) := Complex.conj_ofReal _
  simp only [Matrix.conjTranspose_smul,hs,Matrix.smul_mul,
    Matrix.mul_smul,smul_smul]
  norm_cast
  rw [←sq,Real.sq_sqrt hr]

theorem layer_roster (r : ℝ) (hr : 0≤r) (A B : Mat I) (D E : J→Mat I) (X : Mat I) :
    layer r A B D E X =
      ∑ j : Option J, channel r A D j * X * (channel r B E j)ᴴ := by
  rw [Fintype.sum_option]
  simp only [channel,layer,channel_pair _ hr]
  rw [Finset.smul_sum]

def Roster (J : Type) : ℕ → Type
  | 0 => Unit
  | m+1 => Option J × Roster J m

instance rosterFintype (m : ℕ) : Fintype (Roster J m) := by
  induction m with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ m ih => exact inferInstanceAs (Fintype (Option J × Roster J m))

def word (r : ℝ) (A : Mat I) (D : J→Mat I) : (m : ℕ) → Roster J m → Mat I
  | 0, _ => 1
  | m+1, p => channel r A D p.1 * word r A D m p.2

def iterate (r : ℝ) (A B : Mat I) (D E : J→Mat I) (X : Mat I) : ℕ → Mat I
  | 0 => X
  | m+1 => layer r A B D E (iterate r A B D E X m)

theorem iterate_roster (r : ℝ) (hr : 0≤r) (A B : Mat I) (D E : J→Mat I)
    (U V : Mat I) (m : ℕ) :
    iterate r A B D E (U*Vᴴ) m =
      ∑ p : Roster J m, (word r A D m p * U) * (word r B E m p * V)ᴴ := by
  classical
  induction m with
  | zero =>
    change U*Vᴴ = ∑ p : Unit, (1*U)*(1*V)ᴴ
    simp
  | succ m ih =>
    rw [iterate,layer_roster r hr,ih]
    change (∑ j : Option J, channel r A D j * (∑ p : Roster J m,
      (word r A D m p * U) * (word r B E m p * V)ᴴ) * (channel r B E j)ᴴ) =
      ∑ p : Option J × Roster J m, (word r A D (m+1) p * U) * (word r B E (m+1) p * V)ᴴ
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro j _
    rw [Matrix.mul_sum,Matrix.sum_mul]
    apply Finset.sum_congr rfl
    intro p _
    simp only [word,Matrix.conjTranspose_mul,Matrix.mul_assoc]

/-- Full complex final matrix entry, before Re and before gauge integration. -/
theorem final_entry_roster (r : ℝ) (hr : 0≤r) (A B : Mat I) (D E : J→Mat I)
    (U V L M : Mat I) (m : ℕ) (i : I) :
    (L * iterate r A B D E (U*Vᴴ) m * Mᴴ) i i =
       ∑ p : Roster J m, ∑ k : I,
        (L*word r A D m p*U) i k * star ((M*word r B E m p*V) i k) := by
  classical
  rw [iterate_roster r hr]
  simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro p _
  have e : L * (word r A D m p * U * (word r B E m p * V)ᴴ) * Mᴴ =
      (L*word r A D m p*U)*(M*word r B E m p*V)ᴴ := by
    simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
  rw [e,Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply]
#print axioms channel_pair
#print axioms layer_roster
#print axioms iterate_roster
#print axioms final_entry_roster
end ActualHeatEulerRoster432

noncomputable section
namespace ActualHardTwoPlane432
open MeasureTheory
open scoped ComplexConjugate
variable {G : Type} [Group G] [MeasurableSpace G] [MeasurableInv G]
variable {ρ : Measure G} [IsProbabilityMeasure ρ] [Measure.IsInvInvariant ρ]

/-- The actual lower half and shared boundary, with identity only in
the unread other half. This is a read adapter, not a new gauge law. -/
def restrictLower (n : ℕ) (a : Fin 4) (g x : Link n→G) : Link n→G :=
  fun e => if linkSlab n a e=0 then g e else if linkSlab n a e=1 then x e else 1

omit [MeasurableSpace G] [MeasurableInv G] in
theorem lower_stitch (n : ℕ) (a : Fin 4) (g x y : Link n→G) :
    restrictLower n a (stitchRaw n a g x y) (stitchRaw n a g x y)=
      restrictLower n a g x := by
  funext e
  by_cases h0 : linkSlab n a e=0
  · simp [restrictLower,stitchRaw,h0]
  · by_cases h1 : linkSlab n a e=1 <;> simp [restrictLower,stitchRaw,h0,h1]

omit [MeasurableSpace G] [MeasurableInv G] in
theorem lower_reflected_stitch (n : ℕ) (a : Fin 4) (hn : 1<n) (g x y : Link n→G) :
    restrictLower n a (reflectedU n a (stitchRaw n a g x y))
      (reflectedU n a (stitchRaw n a g x y)) =
    restrictLower n a g (reflectedU n a y) := by
  funext e
  by_cases h0 : linkSlab n a e=0
  · have hf := shared_mirror_fixed n a e h0
    simp [restrictLower,reflectedU,stitchRaw,h0,hf.1,hf.2]
  · by_cases h1 : linkSlab n a e=1
    · have hm : linkSlab n a (mirrorLink n a e)=2 := by
        rw [mirror_link_slab n a e hn]
        simp [h1]
      simp [restrictLower,reflectedU,stitchRaw,h1,hm]
    · simp [restrictLower,h0,h1]

section Euler
open ActualHeatEulerRoster432 Matrix
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
def cutL (n : ℕ) (a : Fin 4) (z : Link n→G) := restrictLower n a z z

/-- One genuine complex column of the corrected heat word, evaluated
on the actual complete positive half-field restriction. -/
def columnRead (r : ℝ) (m : ℕ) (A : (Link n→G)→Mat I)
    (D : (Link n→G)→J→Mat I) (U L : (Link n→G)→Mat I)
    (i : I) (p : Roster J m × I) (x : Link n→G) : ℂ :=
  (L x * word r (A x) (D x) m p.1 * U x) i p.2

def physicalEulerKernel (n : ℕ) (a : Fin 4) (r : ℝ) (m : ℕ)
    (A : (Link n→G)→Mat I) (D : (Link n→G)→J→Mat I)
    (U L : (Link n→G)→Mat I) (i : I) (z : Link n→G) : ℂ :=
  let x := cutL n a z
  let y := cutL n a (reflectedU n a z)
  (L x * iterate r (A x) (A y) (D x) (D y) (U x * (U y)ᴴ) m * (L y)ᴴ) i i

def eulerTerm (n : ℕ) (a : Fin 4) (w : G→ℝ) (r : ℝ) (m : ℕ)
    (A : (Link n→G)→Mat I) (D : (Link n→G)→J→Mat I) (U L : (Link n→G)→Mat I)
    (i : I) (p : Roster J m × I) (z : Link n→G) : ℂ :=
  (↑(∏ f : Plaquette n, faceWeight n w z f):ℂ) *
    columnRead r m A D U L i p (cutL n a z) *
    conj (columnRead r m A D U L i p (cutL n a (reflectedU n a z)))

omit [MeasurableSpace G] [MeasurableInv G] in
theorem actual_euler_kernel_sum (n : ℕ) (a : Fin 4) (w : G→ℝ) (r : ℝ) (hr : 0≤r)
    (m : ℕ) (A : (Link n→G)→Mat I) (D : (Link n→G)→J→Mat I) (U L : (Link n→G)→Mat I)
    (i : I) (z : Link n→G) :
    (↑(∏ f : Plaquette n,faceWeight n w z f):ℂ) * physicalEulerKernel n a r m A D U L i z =
      ∑ p : Roster J m × I, eulerTerm n a w r m A D U L i p z := by
  unfold physicalEulerKernel
  rw [final_entry_roster r hr,Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [eulerTerm,columnRead,Complex.star_def,mul_assoc]

/-- Exact physical finite corrected heat approximation positivity.
The only analytic inputs are integrability of the actual finite
half-column weights and their whole finite gauge terms. -/
theorem actual_euler_positive (n : ℕ) (a : Fin 4) (hn : 1<n)
    (w : G→ℝ) (hw : ∀ g h, w (h⁻¹*g⁻¹*h)=w g) (hwpos : ∀g,0≤w g)
    (r : ℝ) (hr : 0≤r) (m : ℕ)
    (A : (Link n→G)→Mat I) (D : (Link n→G)→J→Mat I) (U L : (Link n→G)→Mat I) (i : I)
    (hF : ∀ p, Integrable (eulerTerm n a w r m A D U L i p) (Measure.pi (fun _ : Link n=>ρ)))
    (hA : ∀ p g, Integrable (fun x => (slabWeight n a w (mixRaw n a g x) 1:ℂ) *
      conj (columnRead r m A D U L i p (restrictLower n a g x))) (Measure.pi (fun _ : Link n=>ρ))) :
    0≤(∫ z,(↑(∏ f : Plaquette n,faceWeight n w z f):ℂ) *
      physicalEulerKernel n a r m A D U L i z ∂Measure.pi (fun _ : Link n=>ρ)).re := by
  simp_rw [actual_euler_kernel_sum n a w r hr]
  let B (p : Roster J m × I) (g x : Link n→G) :=
    conj (columnRead r m A D U L i p (restrictLower n a g x))
  apply physical_finite_gram n a hn w hw hwpos Finset.univ
    (eulerTerm n a w r m A D U L i) B
  · exact fun p _=>hF p
  · intro p _ g x y
    unfold eulerTerm B cutL
    rw [lower_stitch,lower_reflected_stitch n a hn]
    simp
  · exact fun p _ g=>hA p g
end Euler

#print axioms ActualHardTwoPlane432.lower_stitch
#print axioms ActualHardTwoPlane432.lower_reflected_stitch
#print axioms ActualHardTwoPlane432.actual_euler_kernel_sum
#print axioms ActualHardTwoPlane432.actual_euler_positive
end ActualHardTwoPlane432
