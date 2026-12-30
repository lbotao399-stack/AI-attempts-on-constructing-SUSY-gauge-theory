import Inverse
import Derivative
import Bands

/-! The literal row and contact prescription. X = F C⁻¹, where F contains
the inverse square root. The second (ordinary) dilation is its reciprocal.
The input fields and the two lists use the same ordered port coordinates. -/
set_option autoImplicit false
noncomputable section
open Actual1655 Finset
open scoped Matrix
namespace Contact1655
variable {I : Type} [Fintype I]

def dualRows (K : Mat I) (u : ℂ) (V : Rows I) :=
  V.map (fun r => row (u • r) K)

def ordinaryRows (v : ℂ) (V : Rows I) := V.map (fun r => v • r)

/-- Callback receives the uncorrected field-order coefficient, no division. -/
def observe (A : Mat I) (es os : Rows I) (read : Rows I → ℂ) :=
  (-1:ℂ)^((es.length + os.length).choose 2) *
    normal (hh A) (fun keep => read (keep.map (force A) ++ os)) es.length es.reverse []

theorem as_prescribed [LinearOrder I] (A : Mat I) (es os : Rows I)
    (read : Rows I → ℂ) (h : ∀ rs, read rs = ordinary A rs) :
    observe A es os read = source A es os := by
  rw [show read = ordinary A from funext h]
  unfold observe
  change _ * expanded _ _ _ = _
  rw [expanded_eq,source]

variable [DecidableEq I]
/-- The physical program takes the explicit matrix D_m and uses E=F D_m
as the rows, and H=F D_m K Fᵀ as the subtracted contact. The function
read is evaluated at the same mass. -/
def physical (D K : Mat I) (u v m : ℂ) (V W : Rows I) (read : Rows I → ℂ) :=
  let F : Row I → Row I := fun x => u • x
  let E : Row I → Row I := fun x => row (F x) (massOp D m)
  let H : Row I → Row I → ℂ := fun x y => prod (row (F x) (massOp D m * K)) (F y)
  (-1:ℂ)^((V.length + W.length).choose 2) *
    normal H (fun keep => read (keep.map E ++ ordinaryRows v W)) V.length V.reverse []

omit [Fintype I] [DecidableEq I] in
theorem alt_map {α β : Type} (w : β → ℂ) (f : α → β) (l : List α) (g : List β → ℂ) :
    alt w (l.map f) g = alt (fun x => w (f x)) l (fun t => g (t.map f)) := by
  induction l generalizing g with
  | nil => rfl
  | cons a l ih => rw [List.map_cons,alt,alt,ih]; rfl

omit [Fintype I] [DecidableEq I] in
theorem normal_map {α β : Type} (H : β → β → ℂ) (read : List β → ℂ)
    (f : α → β) (n : ℕ) (xs keep : List α) :
    normal H read n (xs.map f) (keep.map f) =
    normal (fun x y => H (f x) (f y)) (fun t => read (t.map f)) n xs keep := by
  induction n generalizing xs keep with
  | zero => cases xs <;> rfl
  | succ n ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      rw [List.map_cons,normal,normal,← List.map_cons,ih,alt_map]
      simp only [ih]

theorem physical_eq (C K D : Mat I) (inv : K*C = 1) (k : Kᵀ = -K)
    (a : (C*D)ᵀ = -(C*D)) (c : Cᵀ = -C) (u v m : ℂ) (V W : Rows I)
    (read : Rows I → ℂ) :
    physical D K u v m V W read =
    observe (affine (C*D) C m) (dualRows K u V) (ordinaryRows v W) read := by
  let f : Row I → Row I := fun x => row (u • x) K
  unfold physical observe dualRows ordinaryRows
  simp only [List.length_map,← List.map_reverse]
  rw [show ([] : Rows I) = ([] : Rows I).map f by rfl,normal_map]
  simp only [List.map_nil,List.map_map,Function.comp_def,f,real_equation C K D inv,real_contact C K D inv k a c]

omit [DecidableEq I] in
theorem det_map (K : Mat I) (u v : ℂ) (uv : u*v = 1) (V W : Rows I) :
    lastDet (dualRows K u V) (ordinaryRows v W) =
    lastDet (dualRows K 1 V) W := by
  induction V generalizing W with
  | nil => simp [dualRows,ordinaryRows,lastDet]
  | cons x xs ih =>
    simp only [dualRows,List.map_cons,lastDet,List.length_map]
    unfold ordinaryRows
    rw [alt_map]
    simp only [mixed_scale _ _ _ u v uv,one_smul]
    congr 1
    apply alt_congr
    intro t _
    simpa only [dualRows,ordinaryRows,one_smul] using ih t

omit [DecidableEq I] in
theorem minor_physical (K : Mat I) (u v : ℂ) (uv : u*v = 1) (V W : Rows I) :
    minor (dualRows K u V) (ordinaryRows v W) = minor (dualRows K 1 V) W := by
  unfold minor
  have rev (d : ℂ) : (dualRows K d V).reverse = dualRows K d V.reverse :=
    List.map_reverse.symm
  rw [rev,rev,det_map K u v uv]
  simp only [dualRows,List.length_map]

end Contact1655
