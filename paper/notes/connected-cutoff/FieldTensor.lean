import FieldOrientation

/-! # Exact comparison to the ordered tensor of Paper.latticeCorrelation

The reflected test is evaluated about time -a/2. The tuple on the
right of the tensor is reversed. The positive-time requirement only
concerns the word to be reflected. No restriction on the other word
or on coinciding points is needed for this finite identity.
-/
namespace Paper.Reflection
open ConnectedCutoff
noncomputable section
variable {N : ℕ+} {k r : ℕ}

def mirrorPosition (a : ℝ) (y : Space) : Space :=
  WithLp.toLp 2 (fun i : Fin 4 => if i = 3 then -a - y 3 else y i)

def pairedTest (a : ℝ) (f : (Fin k → Space) → ℂ) (g : (Fin r → Space) → ℂ)
    (y : Fin (r+k) → Space) : ℂ :=
  star (f fun j => mirrorPosition a (y (Fin.natAdd r (Fin.rev j)))) *
    g (fun i => y (Fin.castAdd k i))

def pairedLabels (m : Fin k → Field) (l : Fin r → Field) : Fin (r+k) → Field :=
  Fin.append l (fun j => adjointLabel (m (Fin.rev j)))

def pairedSites : ((Fin k → Lattice N) × (Fin r → Lattice N)) ≃
    (Fin (r+k) → Lattice N) where
  toFun p := Fin.append p.2 (fun j => coarseMirror (p.1 (Fin.rev j)))
  invFun y := (fun j => coarseMirror (y (Fin.natAdd r (Fin.rev j))),
    fun i => y (Fin.castAdd k i))
  left_inv := by
    rintro ⟨u,v⟩
    simp only [Fin.append_left,Fin.append_right,Fin.rev_rev,coarseMirror_twice]
  right_inv := by
    intro y
    simp only [Fin.rev_rev,coarseMirror_twice,Fin.append_castAdd_natAdd]

def positiveWindow (N : ℕ+) (a : ℝ) (f : (Fin k → Space) → ℂ) : Prop :=
  ∀ y, f y ≠ 0 → ∀ j, 0 ≤ y j 3 ∧ y j 3 + a < a * (↑(N.val/2) : ℝ)

variable {a : ℝ} (ha : 0 < a) (hN : Even N.val)
variable {f : (Fin k → Space) → ℂ} (hf : positiveWindow N a f)

include ha hf in
theorem positiveWindow_interior (x : Fin k → Lattice N)
    (h : f (fun j => position a (x j)) ≠ 0) (j : Fin k) :
    (x j 3).val + 1 < N.val/2 := by
  obtain ⟨hl,hu⟩ := hf _ h j
  change 0 ≤ a * ((x j 3).valMinAbs : ℝ) at hl
  change a * ((x j 3).valMinAbs : ℝ) + a < _ at hu
  have h0 : 0 ≤ (x j 3).valMinAbs := by
    exact_mod_cast nonneg_of_mul_nonneg_right hl ha
  have hx := (ZMod.valMinAbs_nonneg_iff _).mp h0
  rw [ZMod.valMinAbs_def_pos,if_pos hx,← mul_one a] at hu
  push_cast at hu
  have hh : a * ((x j 3).val + 1 : ℝ) < a * (↑(N.val/2) : ℝ) := by
    linarith
  exact_mod_cast (mul_lt_mul_iff_right₀ ha).mp hh

include hN ha hf in
theorem mirrorPosition_test (x : Fin k → Lattice N) :
    f (fun j => mirrorPosition a (position a (coarseMirror (x j)))) =
      f (fun j => position a (x j)) := by
  by_cases h : ∀ j, (x j 3).val + 1 < N.val/2
  · apply congrArg f
    funext j
    rw [position_coarseMirror a (x j) (h j)]
    ext i
    by_cases hi : i = 3 <;> simp [mirrorPosition,hi]
  · have hv : f (fun j => position a (x j)) = 0 :=
      by_contra fun hv => h (positiveWindow_interior ha hf x hv)
    rw [hv]
    by_contra hs
    apply h
    intro j
    have h0 := (hf _ hs j).1
    change 0 ≤ -a - a * ((coarseMirror (x j) 3).valMinAbs : ℝ) at h0
    have ht : (coarseMirror (x j) 3).valMinAbs < 0 := by
      by_contra! he
      have he' : 0 ≤ ((coarseMirror (x j) 3).valMinAbs : ℝ) := by exact_mod_cast he
      linarith [mul_nonneg ha.le he']
    have he := not_le.mpr ht
    rw [ZMod.valMinAbs_nonneg_iff,coarseMirror_val] at he
    obtain ⟨n,hn⟩ := hN
    omega

include hN ha hf in
theorem pairedTest_sites (g : (Fin r → Space) → ℂ)
    (x : Fin k → Lattice N) (y : Fin r → Lattice N) :
    pairedTest a f g (fun i => position a (pairedSites (x,y) i)) =
      star (f fun j => position a (x j)) * g (fun i => position a (y i)) := by
  simp only [pairedTest,pairedSites,Equiv.coe_fn_mk,Fin.append_left,Fin.append_right,
    Fin.rev_rev,mirrorPosition_test ha hN hf]

def siteWord (x : Fin k → Lattice N) (m : Fin k → Field) : List (Lattice N × Field) :=
  List.ofFn fun j => (x j,m j)

def tensorPartner (Z : Matrix Field Field ℂ) (x : Fin k → Lattice N) (m : Fin k → Field)
    (U : GaugeField (N*2)) : Grassmann N :=
  (∏ j, adjointFactor (m j)) •
    column (fun j => coarseMirror (x (Fin.rev j))) (fun j => adjointLabel (m (Fin.rev j))) Z U

theorem paired_column (Z : Matrix Field Field ℂ) (m : Fin k → Field) (l : Fin r → Field)
    (x : Fin k → Lattice N) (y : Fin r → Lattice N) (U : GaugeField (N*2)) :
    (∏ j, adjointFactor (m j)) • column (pairedSites (x,y)) (pairedLabels m l) Z U =
      fieldProduct Z (siteWord y l) U * tensorPartner Z x m U := by
  rw [siteWord,fieldProduct_ofFn,tensorPartner,mul_smul_comm]
  simp only [column,pairedSites,pairedLabels,Equiv.coe_fn_mk,List.ofFn_add,
    Fin.append_left',Fin.append_right,List.prod_append]

def reflectedMatrixEntry (a β : ℝ) (w : SU2 → ℝ) (Z : Matrix Field Field ℂ)
    (l : Fin r → Field) (f : (Fin k → Space) → ℂ)
    (g : (Fin r → Space) → ℂ) (R : (Fin k → Lattice N) → GaugeField (N*2) → Grassmann N) : ℂ :=
  ∑ x : Fin k → Lattice N, ∑ y : Fin r → Lattice N,
    (star ((a:ℂ)^(4*k) * f (fun j => position a (x j))) *
      ((a:ℂ)^(4*r) * g (fun i => position a (y i)))) *
      expectation β w (fun U => fieldProduct Z (siteWord y l) U * R x U)

include ha hN hf in
theorem latticeCorrelation_paired (β : ℝ) (w : SU2 → ℝ) (Z : Matrix Field Field ℂ)
    (m : Fin k → Field) (l : Fin r → Field) (g : (Fin r → Space) → ℂ) :
    (∏ j, adjointFactor (m j)) * latticeCorrelation (N:=N) a β w Z (pairedLabels m l)
      (pairedTest a f g) =
    reflectedMatrixEntry a β w Z l f g (fun x : Fin k → Lattice N => tensorPartner Z x m) := by
  rw [latticeCorrelation,Finset.mul_sum,reflectedMatrixEntry,← Fintype.sum_prod_type']
  symm
  refine Fintype.sum_equiv pairedSites _ _ ?_
  rintro ⟨x,y⟩
  rw [pairedTest_sites ha hN hf]
  have he : (fun U => fieldProduct Z (siteWord y l) U * tensorPartner Z x m U) =
      fun U => (∏ j, adjointFactor (m j)) • column (pairedSites (x,y)) (pairedLabels m l) Z U :=
    funext fun U => (paired_column Z m l x y U).symm
  rw [he,expectation_scalar]
  unfold column
  simp only [star_mul',star_pow,Complex.star_def,Complex.conj_ofReal,Nat.mul_add,pow_add]
  ring

private theorem reverse_ofFn {α : Type*} (v : Fin k → α) :
    (List.ofFn v).reverse = List.ofFn (fun j => v (Fin.rev j)) := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    rw [List.getElem_reverse,List.getElem_ofFn,List.getElem_ofFn]
    apply congrArg v
    apply Fin.ext
    simp [Fin.rev]
    omega

private theorem list_scalar {α : Type*} (v : List α) (d : α → ℂ) (F : α → Grassmann N) :
    (v.map fun p => d p • F p).prod = (v.map d).prod • (v.map F).prod := by
  induction v with
  | nil => simp
  | cons p v ih => simp only [List.map_cons,List.prod_cons,ih,smul_mul_smul_comm]

theorem adjointProduct_tensor (Z : Matrix Field Field ℂ) (x : Fin k → Lattice N)
    (m : Fin k → Field) (U : GaugeField (N*2))
    (h : ∀ j, adjointMixedField (opposite N) Z (x j) U (m j) =
      adjointFactor (m j) • mixedField Z (coarseMirror (x j)) U (adjointLabel (m j))) :
    adjointProduct (opposite N) Z (siteWord x m) U = tensorPartner Z x m U := by
  rw [adjointProduct,siteWord,reverse_ofFn,List.map_ofFn]
  let d (j : Fin k) := adjointFactor (m j)
  let F (j : Fin k) := mixedField Z (coarseMirror (x j)) U (adjointLabel (m j))
  have he := list_scalar (List.ofFn fun j : Fin k => Fin.rev j) d F
  simp only [List.map_ofFn,Function.comp_def] at he
  have hr : (List.ofFn fun j => d (Fin.rev j)).prod = ∏ j, d j := by
    rw [← reverse_ofFn,List.prod_reverse,Fin.prod_ofFn]
  simp only [Function.comp_def,h]
  rw [hr] at he
  exact he

include ha hN hf in
theorem latticeCorrelation_adjoint (β : ℝ) (w : SU2 → ℝ) (Z : Matrix Field Field ℂ)
    (m : Fin k → Field) (l : Fin r → Field) (g : (Fin r → Space) → ℂ)
    (h : ∀ j, ∀ x : Lattice N, (x 3).val + 1 < N.val/2 → ∀ U,
      adjointMixedField (opposite N) Z x U (m j) =
      adjointFactor (m j) • mixedField Z (coarseMirror x) U (adjointLabel (m j))) :
    (∏ j, adjointFactor (m j)) * latticeCorrelation (N:=N) a β w Z (pairedLabels m l)
      (pairedTest a f g) =
    reflectedMatrixEntry a β w Z l f g (fun x => adjointProduct (opposite N) Z (siteWord x m)) := by
  rw [latticeCorrelation_paired ha hN hf,reflectedMatrixEntry,reflectedMatrixEntry]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases h0 : f (fun j => position a (x j)) = 0
  · rw [h0,mul_zero,star_zero,zero_mul,zero_mul,zero_mul]
  · have he : adjointProduct (opposite N) Z (siteWord x m) = tensorPartner Z x m :=
      funext fun U => adjointProduct_tensor Z x m U fun j =>
        h j (x j) (positiveWindow_interior ha hf x h0 j) U
    rw [he]

include ha hN hf in
theorem latticeCorrelation_spatial (β : ℝ) (w : SU2 → ℝ) (Z : Matrix Field Field ℂ)
    (m : Fin k → Field) (l : Fin r → Field) (g : (Fin r → Space) → ℂ)
    (hZ : ∀ m a : Field, ¬ (m.fermionic ↔ a.fermionic) → Z m a = 0)
    (he : ∀ j p, star (Z (m j) p) * adjointFactor p =
      adjointFactor (m j) * Z (adjointLabel (m j)) (adjointLabel p))
    (hs : ∀ j p, Z (m j) p ≠ 0 → spatialLabel p) :
    (∏ j, adjointFactor (m j)) * latticeCorrelation (N:=N) a β w Z (pairedLabels m l)
      (pairedTest a f g) =
    reflectedMatrixEntry a β w Z l f g (fun x => adjointProduct (opposite N) Z (siteWord x m)) :=
  latticeCorrelation_adjoint ha hN hf β w Z m l g fun j x hx U =>
    adjointMixedField_spatial Z hZ hN x hx U (m j) (he j) (hs j)

end
end Paper.Reflection
