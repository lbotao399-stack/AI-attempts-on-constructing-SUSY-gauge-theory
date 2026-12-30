import Mathlib.Tactic.Group
import Mathlib.Tactic.FinCases
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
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
end ActualHardTwoPlane432
