import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Data.Real.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Original centered-box observer: the first uniform four-digit box
and each independent remainder choice have a literal unique fine-site
preimage. Seam signs remain in transport, not in probability weights. -/

noncomputable section
open scoped BigOperators
namespace U07LiteralObserver
variable (n L : ℕ) [NeZero (n*L)]
abbrev Root := Fin 4 → Fin n
abbrev Digit := Fin 4 → Fin L
abbrev Fine := Fin 4 → ZMod (n*L)

def oneAxis (c : ZMod (n*L)) :
    Fin n × Fin L ≃ ZMod (n*L) :=
  (finProdFinEquiv.trans (ZMod.finEquiv (n*L)).toEquiv).trans
    (Equiv.addRight c)

def firstBox (c : Fine n L) : Root n × Digit L ≃ Fine n L where
  toFun p i := oneAxis n L (c i) (p.1 i, p.2 i)
  invFun y := (fun i => ((oneAxis n L (c i)).symm (y i)).1,
    fun i => ((oneAxis n L (c i)).symm (y i)).2)
  left_inv := by
    intro p
    apply Prod.ext <;> funext i
    · exact congrArg Prod.fst ((oneAxis n L (c i)).symm_apply_apply (p.1 i,p.2 i))
    · exact congrArg Prod.snd ((oneAxis n L (c i)).symm_apply_apply (p.1 i,p.2 i))
  right_inv := by
    intro y
    funext i
    exact (oneAxis n L (c i)).apply_symm_apply (y i)

theorem zmodFin_value (m : ℕ) [NeZero m] (x : Fin m) :
    (ZMod.finEquiv m x).val = x.val := by
  cases m with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ k => rfl

theorem endpoint_formula (c : Fine n L) (r : Root n) (d : Digit L) (i : Fin 4) :
    firstBox n L c (r,d) i = ((d i).val + L*(r i).val : ℕ) + c i := by
  change (ZMod.finEquiv (n*L) (finProdFinEquiv (r i,d i))) + c i = _
  rw [← ZMod.natCast_zmod_val (ZMod.finEquiv (n*L) (finProdFinEquiv (r i,d i))),zmodFin_value]
  rfl

theorem unique_preimage (c z : Fine n L) :
    (∑ r : Root n, ∑ d : Digit L, if firstBox n L c (r,d) = z then (1:ℝ) else 0) = 1 := by
  classical
  rw [← Fintype.sum_prod_type' (fun (r : Root n) (d : Digit L) => if firstBox n L c (r,d)=z then (1:ℝ) else 0)]
  have he (p : Root n × Digit L) : firstBox n L c p = z ↔ p = (firstBox n L c).symm z :=
    ⟨fun h => (firstBox n L c).injective (h.trans ((firstBox n L c).apply_symm_apply z).symm),
    fun h => h ▸ (firstBox n L c).apply_symm_apply z⟩
  simp only [he]
  simp

variable {Tail : Type*} [Fintype Tail] [Nonempty Tail]
def pathWeight (tail : Tail → Fine n L) (r : Root n)
    (z : Fine n L) (d : Digit L) (q : Tail) : ℝ :=
  if firstBox n L (tail q) (r,d) = z then
    ((L:ℝ)^4 * (Fintype.card Tail:ℝ))⁻¹ else 0

theorem row_mass (tail : Tail → Fine n L) (r : Root n) :
    (∑ z : Fine n L, ∑ d : Digit L, ∑ q : Tail, pathWeight n L tail r z d q) = 1 := by
  classical
  let C := ((L:ℝ)^4 * (Fintype.card Tail:ℝ))⁻¹
  have hL : (L:ℝ) ≠ 0 := by exact_mod_cast (show L ≠ 0 from fun h => NeZero.ne (n*L) (by simp [h]))
  have hT : (Fintype.card Tail:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  calc
    _ = ∑ d : Digit L, ∑ z : Fine n L, ∑ q : Tail, pathWeight n L tail r z d q :=
      Finset.sum_comm
    _ = ∑ d : Digit L, ∑ q : Tail, ∑ z : Fine n L, pathWeight n L tail r z d q :=
      Finset.sum_congr rfl (fun d _ => Finset.sum_comm)
    _ = ∑ d : Digit L, ∑ q : Tail, C := by
      apply Finset.sum_congr rfl
      intro d hd
      apply Finset.sum_congr rfl
      intro q hq
      simp [pathWeight, C, eq_comm]
    _ = 1 := by
      simp [C]
      field_simp

theorem column_mass (tail : Tail → Fine n L) (z : Fine n L) :
    (∑ r : Root n, ∑ d : Digit L, ∑ q : Tail, pathWeight n L tail r z d q) = ((L:ℝ)^4)⁻¹ := by
  classical
  let C := ((L:ℝ)^4 * (Fintype.card Tail:ℝ))⁻¹
  have hL : (L:ℝ) ≠ 0 := by exact_mod_cast (show L ≠ 0 from fun h => NeZero.ne (n*L) (by simp [h]))
  have hT : (Fintype.card Tail:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hs (q : Tail) : (∑ r : Root n, ∑ d : Digit L, pathWeight n L tail r z d q) = C := by
    calc
      _ = (∑ r : Root n, ∑ d : Digit L, if firstBox n L (tail q) (r,d)=z then (1:ℝ) else 0)*C := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro r hr
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro d hd
        unfold pathWeight C
        split <;> simp
      _ = C := by rw [unique_preimage,one_mul]
  calc
    _ = ∑ r : Root n, ∑ q : Tail, ∑ d : Digit L, pathWeight n L tail r z d q :=
      Finset.sum_congr rfl (fun r _ => Finset.sum_comm)
    _ = ∑ q : Tail, ∑ r : Root n, ∑ d : Digit L, pathWeight n L tail r z d q :=
      Finset.sum_comm
    _ = ∑ q : Tail, C := Finset.sum_congr rfl (fun q _ => hs q)
    _ = _ := by
      simp [C]

/-! The historical actual source uses the literal nested product of
four Fin coordinates, rather than functions on Fin 4. This
equivalence fills the exact shape of its supplied child map. -/
abbrev NativeSite (m : ℕ) := Fin m × Fin m × Fin m × Fin m

def nativeSiteEquiv (m : ℕ) : NativeSite m ≃ (Fin 4 → Fin m) where
  toFun x := ![x.1,x.2.1,x.2.2.1,x.2.2.2]
  invFun f := (f 0,f 1,f 2,f 3)
  left_inv := by intro x; rfl
  right_inv := by intro f; funext i; fin_cases i <;> rfl

def fineCoordinates : NativeSite (n*L) ≃ Fine n L :=
  (nativeSiteEquiv (n*L)).trans (Equiv.piCongrRight (fun _ =>
    (ZMod.finEquiv (n*L)).toEquiv))

def nativeChild (c : Fine n L) :
    NativeSite n × NativeSite L ≃ NativeSite (n*L) :=
  (Equiv.prodCongr (nativeSiteEquiv n) (nativeSiteEquiv L)).trans
    ((firstBox n L c).trans (fineCoordinates n L).symm)

theorem native_endpoint_formula (c : Fine n L) (r : NativeSite n)
    (d : NativeSite L) (i : Fin 4) :
    fineCoordinates n L (nativeChild n L c (r,d)) i =
      ((nativeSiteEquiv L d i).val+L*(nativeSiteEquiv n r i).val : ℕ)+c i := by
  have h : fineCoordinates n L (nativeChild n L c (r,d)) =
      firstBox n L c (nativeSiteEquiv n r,nativeSiteEquiv L d) := by
    exact (fineCoordinates n L).apply_symm_apply _
  rw [h]
  exact endpoint_formula n L c (nativeSiteEquiv n r) (nativeSiteEquiv L d) i

#print axioms U07LiteralObserver.native_endpoint_formula

#print axioms U07LiteralObserver.zmodFin_value
#print axioms U07LiteralObserver.endpoint_formula
#print axioms U07LiteralObserver.unique_preimage
#print axioms U07LiteralObserver.row_mass
#print axioms U07LiteralObserver.column_mass
end U07LiteralObserver
