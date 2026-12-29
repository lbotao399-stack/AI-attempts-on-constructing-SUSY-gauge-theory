import U13OriginalSeriesCapsCombined
import U13OriginalMarkedLimitCombined
import U13OriginalTwistDensityCombined

/- BEGIN ORIGINAL MagneticSource/BareDegree.lean SHA256 9160fc50cab18dab6ba924a5590dc44eb7a7337714dcb40977783067ff9de612 -/
section

/-!
# Exact degree selection in the full microscopic Fock space
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
variable {n : ℕ}
variable {m k : ℕ}
variable {P : Submodule ℂ (Fields n)}
variable {l r : List (Fields n)}

theorem one_erase (u : Fields n) (r : List (Fields n)) (F : State n →ₗ[ℂ] ℂ)
    (h : ∀ t : List (Fields n), t.length+1=r.length → F (filled t) = 0) :
    F (eraseField u (filled r)) = 0 := by
  induction r generalizing F with
  | nil => rw [filled,vacuum_erase,map_zero]
  | cons v r ih =>
    have a := ih (F.comp (insertField v)) (fun s e => h (v::s) (by simp [e]))
    rw [LinearMap.comp_apply] at a
    rw [filled,eq_sub_of_add_eq (field_car u v (filled r)),map_sub,map_smul,h r rfl,
      smul_zero,a,sub_zero]

theorem degree_zero (l r : List (Fields n)) (h : l.length ≠ r.length) :
    ⟪filled l,filled r⟫_ℂ = 0 := by
  induction l generalizing r with
  | nil =>
    cases r with
    | nil => exact (h rfl).elim
    | cons u t =>
      rw [filled,filled,←erase_adjoint,vacuum_erase,inner_zero_left]
  | cons v l ih =>
    rw [filled,insert_adjoint]
    exact one_erase v r (innerₛₗ ℂ (filled l)) fun t e =>
      ih t (fun a => h (by simp only [List.length_cons,a,e]))

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.one_erase
#print axioms XuGap.MagneticGrid.degree_zero

end
/- END ORIGINAL BareDegree.lean -/

/- BEGIN ORIGINAL MagneticSource/BareProject.lean SHA256 40ca5b233604f9d5a1b8e4b14f132367a0f8d090c72d5c6ef55257a8d1210c92 -/
section

/-!
# Only the column pairings with the bra enter the overlap
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
variable {n : ℕ}
variable {m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {b l r : List (Fields n)}

theorem slide_to_front (v : Fields n) (l r : List (Fields n)) :
    filled (l++v::r) = ((-1:ℂ)^l.length) • insertField v (filled (l++r)) := by
  induction l with
  | nil => simp [filled]
  | cons u l ih =>
    rw [List.cons_append,List.cons_append,filled,filled,ih,map_smul,
      eq_neg_of_add_eq_zero_left (insert_car u v _),List.length_cons,pow_succ,
      mul_smul,neg_one_smul]

theorem slide_empty (b : List (Fields n)) (v : Fields n) (h : ∀ u ∈ b, ⟪u,v⟫_ℂ = 0)
    (l r : List (Fields n)) : ⟪filled b,filled (l++v::r)⟫_ℂ = 0 := by
  have e := filled_erase b v (fun u hu => inner_eq_zero_symm.mp (h u hu))
  rw [slide_to_front,inner_smul_right,←erase_adjoint,e,inner_zero_left,mul_zero]

theorem keep_pairings (b : List (Fields n)) (R : Fields n → Fields n)
    (h : ∀ u ∈ b, ∀ v, ⟪u,v⟫_ℂ = ⟪u,R v⟫_ℂ) (l r : List (Fields n)) :
    ⟪filled b,filled (l++r)⟫_ℂ = ⟪filled b,filled (l++r.map R)⟫_ℂ := by
  induction r generalizing l with
  | nil => rfl
  | cons v r ih =>
    have e := slide_empty b (v-R v) (fun u hu => by
      rw [inner_sub_right,h u hu v,sub_self]) l r
    rw [sub_eq_add_neg,filled_add,inner_add_right,←neg_one_smul ℂ (R v),
      filled_scale,inner_smul_right,neg_one_mul,←sub_eq_add_neg,sub_eq_zero] at e
    rw [List.map_cons,e]
    simpa only [List.append_assoc,List.singleton_append] using ih (l++[R v])

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.slide_to_front
#print axioms XuGap.MagneticGrid.slide_empty
#print axioms XuGap.MagneticGrid.keep_pairings

end
/- END ORIGINAL BareProject.lean -/

/- BEGIN ORIGINAL MagneticSource/BareDet.lean SHA256 0a5092d0f532951ea926e8edb9f74b14eaeab5e752816e815850522e025dbfae -/
section

/-!
# A single complex determinant for an arbitrary second frame
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
variable {n : ℕ}
variable {m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {b l r : List (Fields n)}

def crossMatrix (u v : Fin m → Fields n) : Matrix (Fin m) (Fin m) ℂ :=
  fun i j => ⟪u i,v j⟫_ℂ

theorem slater_cross (u v : Fin m → Fields n) (a : Orthonormal ℂ u) :
    ⟪filled (List.ofFn u),filled (List.ofFn v)⟫_ℂ = (crossMatrix u v).det := by
  let T := Fintype.linearCombination ℂ u
  let π := fun z : Fields n => T (fun i => ⟪u i,z⟫_ℂ)
  have p : ∀ t ∈ List.ofFn u, ∀ z, ⟪t,z⟫_ℂ = ⟪t,π z⟫_ℂ := by
    intro t ht z
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
    simp [π,T,Fintype.linearCombination_apply,inner_sum,inner_smul_right,orthonormal_iff_ite.mp a]
  have b : columns T = List.ofFn u := by
    simp [columns,T,Fintype.linearCombination_apply_single]
  have z : ‖filled (List.ofFn u)‖ = 1 := by
    apply filled_norm
    · intro t ht
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
      exact a.1 i
    · exact List.pairwise_ofFn.mpr fun i j e => a.2 e.ne
  have e := keep_pairings _ π p [] (List.ofFn v)
  rw [List.nil_append,List.nil_append,List.map_ofFn] at e
  rw [e]
  change _ = (crossMatrix u v).det
  have h := slater_det T (crossMatrix u v)
  rw [b] at h
  change filled (List.ofFn (π ∘ v)) = _ at h
  rw [h,inner_smul_right,inner_self_eq_norm_sq_to_K,z]
  simp

theorem signed_cross (u v : Fin m → Fields n) (a : Orthonormal ℂ u)
    (e : Lines k ≃ Fin m)
    (b : ∀ i, u (e (i,1)) = gridJ physicalJ (u (e (i,0))))
    (c : ∀ i, v (e (i,1)) = gridJ physicalJ (v (e (i,0)))) :
    ⟪filled (List.ofFn u),filled (List.ofFn v)⟫_ℂ =
      (‖⟪filled (List.ofFn u),filled (List.ofFn v)⟫_ℂ‖:ℂ) := by
  rw [slater_cross u v a]
  refine ordered_sign _ e ?_
  intro i j
  unfold paired
  simp only [Matrix.submatrix_apply,crossMatrix,b,c,field_anti]
  refine ⟨?_,True.intro⟩
  rw [← field_anti,field_square,inner_neg_right,neg_neg]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.slater_cross
#print axioms XuGap.MagneticGrid.signed_cross

end
/- END ORIGINAL BareDet.lean -/

/- BEGIN ORIGINAL MagneticSource/BareOrder.lean SHA256 e3b5234c70470d09d1edf852a5c9400a975d6a524a8d855439e35148dbfd01b0 -/
section

/-!
# Common order with new pairs at the front
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
variable {n : ℕ}
variable {m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {b l r : List (Fields n)}

def firstTwo (k : ℕ) : Fin 2 ⊕ Fin k ≃ Fin (k+2) where
  toFun
    | .inl i => Fin.cases 0 (fun _ => Fin.succ 0) i
    | .inr i => i.succ.succ
  invFun i := Fin.cases (Sum.inl 0)
      (fun j => Fin.cases (Sum.inl 1) (fun t => Sum.inr t) j) i
  left_inv := by
    rintro (i|i)
    · fin_cases i <;> rfl
    · simp
  right_inv i := by
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases <;> rfl

def adjacent : (m : ℕ) → Lines m ≃ Fin (2*m)
  | 0 => Equiv.equivOfIsEmpty (Lines 0) (Fin 0)
  | m+1 => ((splitLines m).symm.trans
      (Equiv.sumCongr (Equiv.refl _) (adjacent m))).trans (firstTwo _)

structure Bare (n m : ℕ) where
  v : Fin (2*m) → Fields n
  pair : ∀ i, v (adjacent m (i,1)) = gridJ physicalJ (v (adjacent m (i,0)))

def Bare.add (a : Bare n m) (u : Fields n) : Bare n (m+1) where
  v := Fin.cons u (Fin.cons (gridJ physicalJ u) a.v)
  pair := by
    intro i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      have e (j : Fin 2) : adjacent (m+1) (i.succ,j) = (adjacent m (i,j)).succ.succ :=
        by rw [adjacent]; rfl
      simp only [e,Fin.cons_succ,a.pair]

def Bare.ket (a : Bare n m) := filled (List.ofFn a.v)

theorem bare_front (a : Bare n m) (u : Fields n) :
    (a.add u).ket = insertField u (insertField (gridJ physicalJ u) a.ket) := by
  change filled (List.ofFn (Fin.cons u (Fin.cons (gridJ physicalJ u) a.v))) = _
  rw [List.ofFn_succ,List.ofFn_succ]
  simp [filled,Bare.ket]

theorem bare_sign (a : Bare n m) (b : Bare n k) (h : Orthonormal ℂ a.v) :
    ⟪a.ket,b.ket⟫_ℂ = (‖⟪a.ket,b.ket⟫_ℂ‖:ℂ) := by
  by_cases e : m=k
  · subst k
    exact signed_cross _ _ h (adjacent m) a.pair b.pair
  have ne : (List.ofFn a.v).length ≠ (List.ofFn b.v).length := by
    simp only [List.length_ofFn]
    omega
  rw [Bare.ket,Bare.ket,degree_zero _ _ ne,norm_zero,Complex.ofReal_zero]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.bare_front
#print axioms XuGap.MagneticGrid.bare_sign

end
/- END ORIGINAL BareOrder.lean -/

/- BEGIN ORIGINAL MagneticSource/BareBasis.lean SHA256 626462cd88acb0821cfa3a31a6f8cd5061c9a37407074beefc27029ef80d9111 -/
section

/-!
# Canonical adjacent frames in every invariant subspace
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
variable {n : ℕ}
variable {m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {b l r : List (Fields n)}

def Bare.space (a : Bare n m) := span ℂ (Set.range a.v)

structure Roster (P : Submodule ℂ (Fields n)) (m : ℕ) extends Bare n m where
  orth : Orthonormal ℂ v
  full : toBare.space = P

theorem roster_exists (P : Submodule ℂ (Fields n))
    (h : ∀ u ∈ P, gridJ physicalJ u ∈ P) :
    ∃ m, Nonempty (Roster P m) := by
  obtain ⟨m,_,⟨T⟩⟩ := fields_basis P h
  let e := (adjacent m).symm.trans (lineOrder m)
  refine ⟨m,⟨⟨⟨T.v ∘ e,?_⟩,T.orth.comp _ e.injective,?_⟩⟩⟩
  · intro i
    simp only [Function.comp_apply,e,Equiv.trans_apply,Equiv.symm_apply_apply,T.paired]
  · change span ℂ (Set.range (T.v ∘ e)) = P
    rw [Set.range_comp,Equiv.range_eq_univ,Set.image_univ,T.full]

theorem roster_size (a : Roster P m) : finrank ℂ P = 2*m := by
  rw [←a.full,Bare.space,finrank_span_eq_card a.orth.linearIndependent,Fintype.card_fin]

theorem roster_norm (a : Roster P m) : ‖a.ket‖ = 1 := by
  apply filled_norm
  · intro t ht
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
    exact a.orth.1 i
  · exact List.pairwise_ofFn.mpr fun i j e => a.orth.2 e.ne

theorem roster_unit (a b : Roster P m) :
    b.ket = ⟪a.ket,b.ket⟫_ℂ • a.ket := by
  let T := Fintype.linearCombination ℂ a.v
  have r : LinearMap.range T = P := by rw [Fintype.range_linearCombination];exact a.full
  have e (j : Fin (2*m)) : b.v j ∈ LinearMap.range T := by
    rw [r.trans b.full.symm]
    exact subset_span (Set.mem_range_self j)
  choose z hz using (show ∀ j, ∃ v, T v = b.v j from e)
  let D : Matrix (Fin (2*m)) (Fin (2*m)) ℂ := fun i j => z j i
  have g : b.ket = D.det • a.ket := by
    have u := slater_det T D
    have h : columns T = List.ofFn a.v := by
      simp [columns,T,Fintype.linearCombination_apply_single]
    rw [h] at u
    change filled (List.ofFn fun j => T (z j)) = _ at u
    simp only [hz] at u
    exact u
  rw [g,inner_smul_right,inner_self_eq_norm_sq_to_K,roster_norm]
  simp

theorem roster_unique (a : Roster P m) (b : Roster P k) : b.ket = a.ket := by
  have e : m=k := by have q := (roster_size a).symm.trans (roster_size b); omega
  subst k
  have q := roster_unit a b
  have t := congrArg norm q
  rw [norm_smul,roster_norm,roster_norm,mul_one] at t
  rw [bare_sign _ _ a.orth,←t,Complex.ofReal_one,one_smul] at q
  exact q

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.roster_exists
#print axioms XuGap.MagneticGrid.roster_size
#print axioms XuGap.MagneticGrid.roster_norm
#print axioms XuGap.MagneticGrid.roster_unit
#print axioms XuGap.MagneticGrid.roster_unique

end
/- END ORIGINAL BareBasis.lean -/

/- BEGIN ORIGINAL MagneticSource/BareSlot.lean SHA256 5c1f10b35aa0d60af7abfa21e120f57d4357811e9223683b3dc55f3d35856ed0 -/
section

/-!
# Two chiral bilinears as ordered pairs of literal creation columns
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
variable {n : ℕ}
variable {m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {b l r : List (Fields n)}
variable {f g : Site n → ℝ}
variable {a : Roster (physicalPlus n) m} {y : Roster P k}

theorem unit_pair (i : RootColor n) : gridJ physicalJ (fieldUnit i 0) = fieldUnit i 1 := by
  apply ext_inner_left ℂ
  intro u
  have h := field_anti (gridJ physicalJ u) (fieldUnit i 0)
  rw [field_square,inner_neg_left,unit_entry,gridJ_apply] at h
  rw [unit_entry]
  simp [physicalJ_apply] at h
  exact h

theorem unit_norm (i : RootColor n) (j : Fin 4) : ‖fieldUnit i j‖ = 1 := by
  have q := unit_entry i j (fieldUnit i j)
  rw [inner_self_eq_norm_sq_to_K] at q
  change (‖fieldUnit i j‖:ℂ)^2 =
    star ((Pi.single (i.1,j,i.2) (1:ℂ) : Slot n → ℂ) (i.1,j,i.2)) at q
  rw [Pi.single_eq_same,star_one] at q
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [one_pow]
  exact_mod_cast q

def plusPair (i : RootColor n) (v : State n) :=
  insertField (fieldUnit i 0) (insertField (fieldUnit i 1) v)

theorem pair_front (z : Bare n k) (i : RootColor n) :
    plusPair i z.ket = (z.add (fieldUnit i 0)).ket := by
  rw [bare_front,unit_pair]
  rfl

theorem pair_norm (i : RootColor n) (v : State n) : ‖plusPair i v‖ ≤ ‖v‖ := by
  refine (insert_norm _ _).trans ?_
  rw [unit_norm,one_mul]
  simpa only [unit_norm,one_mul] using insert_norm (fieldUnit i 1) v

def bareEntry (r s : State n) (i j : RootColor n) :=
  ⟪r,plusPair i (plusPair j s)⟫_ℂ

theorem entry_sign (a : Roster (physicalPlus n) m) (y : Roster P k) (i j : RootColor n) :
    bareEntry a.ket y.ket i j = (‖bareEntry a.ket y.ket i j‖:ℂ) := by
  rw [bareEntry,pair_front,pair_front]
  exact bare_sign _ _ a.orth

theorem entry_bound (a : Roster (physicalPlus n) m) (y : Roster P k) (i j : RootColor n) :
    ‖bareEntry a.ket y.ket i j‖ ≤ 1 := by
  refine (norm_inner_le_norm _ _).trans ?_
  rw [roster_norm,one_mul]
  exact (pair_norm _ _).trans ((pair_norm _ _).trans_eq (roster_norm _))

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.unit_pair
#print axioms XuGap.MagneticGrid.unit_norm
#print axioms XuGap.MagneticGrid.pair_front
#print axioms XuGap.MagneticGrid.pair_norm
#print axioms XuGap.MagneticGrid.entry_sign
#print axioms XuGap.MagneticGrid.entry_bound

end
/- END ORIGINAL BareSlot.lean -/

/- BEGIN ORIGINAL MagneticSource/BareMass.lean SHA256 37ae9f274d4dd30e4ba25c89a6546b1fa90de48be5ef1d75818fbd2f41c5fdf7 -/
section

/-!
# The charge form and the two signs before integration
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
variable {n : ℕ}
variable {m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {b l r : List (Fields n)}
variable {f g : Site n → ℝ}
variable {a : Roster (physicalPlus n) m} {y : Roster P k}

open XuGap.ActualFiniteSU2OverlapU01 (chargeSpin spinJ gradingSpin)
open Matrix

def plusX (i : RootColor n) (s : Fin 2) (v : State n) :=
  ∑ t : Fin 2, spinJ (Fin.castLE (by decide : 2 ≤ 4) s) (Fin.castLE (by decide : 2 ≤ 4) t) •
    insertField (fieldUnit i (Fin.castLE (by decide : 2 ≤ 4) t)) v

def singleMass (i : RootColor n) (v : State n) :=
  (1/2:ℂ) • ∑ s : Fin 2, ∑ t : Fin 2,
    chargeSpin (Fin.castLE (by decide : 2 ≤ 4) s) (Fin.castLE (by decide : 2 ≤ 4) t) •
      plusX i s (plusX i t v)

theorem single_mass (i : RootColor n) (v : State n) :
    singleMass i v = -plusPair i v := by
  have z (u : State n) : plusX i 0 u = insertField (fieldUnit i 1) u := by
    rw [plusX,Fin.sum_univ_two]
    change (0:ℂ) • insertField (fieldUnit i 0) u + (1:ℂ) • insertField (fieldUnit i 1) u = _
    rw [zero_smul,zero_add,one_smul]
  have t (u : State n) : plusX i 1 u = -insertField (fieldUnit i 0) u := by
    rw [plusX,Fin.sum_univ_two]
    change (-1:ℂ) • insertField (fieldUnit i 0) u + (0:ℂ) • insertField (fieldUnit i 1) u = _
    rw [zero_smul,add_zero,neg_one_smul]
  have e (s t : Fin 2) :
      chargeSpin (Fin.castLE (by decide : 2 ≤ 4) s) (Fin.castLE (by decide : 2 ≤ 4) t) =
        (!![0,-1;1,0] : Matrix (Fin 2) (Fin 2) ℂ) s t := by
    fin_cases s <;> fin_cases t <;> norm_num [chargeSpin,spinJ,gradingSpin,
      Matrix.mul_apply,Fin.sum_univ_four,Fin.castLE] <;> simp only [show (2:Fin 4) = Fin.succ (Fin.succ 0) from rfl,
      show (3:Fin 4) = Fin.succ (Fin.succ (Fin.succ 0)) from rfl,
      show (2:Fin 3) = Fin.succ (Fin.succ 0) from rfl,Matrix.cons_val_succ,
      Matrix.cons_val_zero] <;> norm_num
  simp [singleMass,Fin.sum_univ_two,e,t,z]
  rw [eq_neg_of_add_eq_zero_left (insert_car (fieldUnit i 1) (fieldUnit i 0) v)]
  unfold plusPair
  module

theorem double_mass (i j : RootColor n) (v : State n) :
    singleMass i (singleMass j v) = plusPair i (plusPair j v) := by
  rw [single_mass,single_mass]
  simp [plusPair]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.single_mass
#print axioms XuGap.MagneticGrid.double_mass

end
/- END ORIGINAL BareMass.lean -/

/- BEGIN ORIGINAL MagneticSource/BareWeights.lean SHA256 afad24dde29f8829723de601cb60d035fb7c5c3cd78a7ad1cfe5ea5b6050cd57 -/
section

/-!
# The original real weights on the unrestricted occupation sector
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
variable {n : ℕ}
variable {m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {b l r : List (Fields n)}
variable {f g : Site n → ℝ}
variable {a : Roster (physicalPlus n) m} {y : Roster P k}

def barePair (r s : State n) (f g : Site n → ℝ) (c : ℝ) :=
  (c:ℂ)^2 * ∑ i : RootColor n, ∑ j : RootColor n, (f i.1:ℂ)*(g j.1:ℂ) *
    ⟪r,singleMass i (singleMass j s)⟫_ℂ

theorem bare_positive (a : Roster (physicalPlus n) m) (y : Roster P k)
    (p : ∀ x, 0 ≤ f x) (q : ∀ x, 0 ≤ g x) (c : ℝ) :
    0 ≤ (barePair a.ket y.ket f g c).re ∧ (barePair a.ket y.ket f g c).im = 0 := by
  let t := c^2 * ∑ i : RootColor n, ∑ j : RootColor n,
    f i.1*g j.1*‖bareEntry a.ket y.ket i j‖
  have u : 0 ≤ t := mul_nonneg (sq_nonneg _) (sum_nonneg fun i _ => sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (p _) (q _)) (norm_nonneg _))
  have e : barePair a.ket y.ket f g c = t := by
    simp only [barePair,t,double_mass,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_sum]
    congr 1
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [←entry_sign]
    rfl
  rw [e,Complex.ofReal_re,Complex.ofReal_im]
  exact ⟨u,rfl⟩

theorem sector_zero (a : Roster (physicalPlus n) m) (y : Roster P k)
    (h : finrank ℂ P + 4 ≠ 6*n^4) (f g : Site n → ℝ) (c : ℝ) :
    barePair a.ket y.ket f g c = 0 := by
  have v := roster_size a
  rw [physicalPlus_rank] at v
  rw [roster_size y] at h
  unfold barePair
  rw [sum_eq_zero,mul_zero]
  intro i _
  apply sum_eq_zero
  intro j _
  rw [double_mass,pair_front,pair_front,Bare.ket,Bare.ket,degree_zero,mul_zero]
  simp only [List.length_ofFn]
  omega

theorem vacuum_sign (a : Roster (physicalPlus n) m) (y : Roster P k) :
    0 ≤ (⟪a.ket,y.ket⟫_ℂ).re ∧ (⟪a.ket,y.ket⟫_ℂ).re ≤ 1 ∧ (⟪a.ket,y.ket⟫_ℂ).im = 0 := by
  rw [bare_sign _ _ a.orth,Complex.ofReal_re,Complex.ofReal_im]
  exact ⟨norm_nonneg _,(norm_inner_le_norm _ _).trans_eq (by rw [roster_norm,roster_norm,one_mul]),rfl⟩

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.bare_positive
#print axioms XuGap.MagneticGrid.sector_zero
#print axioms XuGap.MagneticGrid.vacuum_sign

end
/- END ORIGINAL BareWeights.lean -/

/- BEGIN ORIGINAL MagneticSource/BareKernel.lean SHA256 84294bab5b318111f1835048eaf1aa730a0df92d252d70007c1de95dad016f8f -/
section

/-!
# Excluding an opposite zero even in the correct occupation degree
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
variable {n : ℕ}
variable {m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {b l r : List (Fields n)}
variable {f g : Site n → ℝ}
variable {a : Roster (physicalPlus n) m} {y : Roster P k}

theorem roster_full (y : Roster P k) {u : Fields n} (h : u ∈ P) :
    insertField u y.ket = 0 := by
  replace h : u ∈ span ℂ (Set.range y.v) := y.full.symm.le h
  induction h using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨i,rfl⟩ := hv
    exact filled_duplicate _ _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
  | zero =>
    simpa using insert_scale 0 (0:Fields n) y.ket
  | add v w _ _ hv hw => rw [insert_add,hv,hw,add_zero]
  | smul t v _ hv => rw [insert_scale,hv,smul_zero]

theorem roster_empty (a : Roster P m) {u : Fields n} (h : u ∈ Pᗮ) :
    eraseField u a.ket = 0 := by
  apply filled_erase
  intro v hv
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
  exact (mem_orthogonal' _ _).mp h _ (a.full.le (subset_span (Set.mem_range_self i)))

theorem filled_both {u : Fields n} (hu : u ≠ 0) {v w : State n}
    (p : eraseField u v = 0) (q : insertField u w = 0) :
    ⟪v,w⟫_ℂ = 0 := by
  have e := congrArg (fun z => ⟪v,z⟫_ℂ) (field_car u u w)
  simp only [q,map_zero,zero_add,←erase_adjoint,p,inner_zero_left,inner_smul_right] at e
  exact (mul_eq_zero.mp e.symm).resolve_left (inner_self_ne_zero.mpr hu)

theorem pair_full (u : Fields n) (v : State n) (h : insertField u v = 0)
    (i : RootColor n) : insertField u (plusPair i v) = 0 := by
  unfold plusPair
  rw [eq_neg_of_add_eq_zero_left (insert_car u _ _),
    eq_neg_of_add_eq_zero_left (insert_car u _ _),h,map_zero,neg_zero,map_zero,neg_zero]

theorem opposite_zero (a : Roster (physicalPlus n) m) (y : Roster P k)
    (u : Fields n) (hu : u ≠ 0) (h : u ∈ P) (z : u ∈ (physicalPlus n)ᗮ)
    (f g : Site n → ℝ) (c : ℝ) :
    ⟪a.ket,y.ket⟫_ℂ = 0 ∧ barePair a.ket y.ket f g c = 0 := by
  have e := roster_empty a z
  have r := roster_full y h
  refine ⟨filled_both hu e r,?_⟩
  unfold barePair
  rw [sum_eq_zero,mul_zero]
  intro i _
  apply sum_eq_zero
  intro j _
  rw [double_mass,filled_both hu e (pair_full _ _ (pair_full _ _ r j) i),mul_zero]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.roster_full
#print axioms XuGap.MagneticGrid.roster_empty
#print axioms XuGap.MagneticGrid.filled_both
#print axioms XuGap.MagneticGrid.pair_full
#print axioms XuGap.MagneticGrid.opposite_zero

end
/- END ORIGINAL BareKernel.lean -/

/- BEGIN ORIGINAL MagneticSource/BareSector.lean SHA256 0a9ea420d4b6dd009d76256597f98912ae84bb2b1d97a0c70bb7c279bd6c8bf7 -/
section

/-!
# Support on the pure four-column sector without an index assumption
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
variable {n : ℕ}
variable {m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {b l r : List (Fields n)}
variable {f g : Site n → ℝ}
variable {a : Roster (physicalPlus n) m} {y : Roster P k}

theorem pair_sector (a : Roster (physicalPlus n) m) (y : Roster P k) {c : ℝ}
    (nz : barePair a.ket y.ket f g c ≠ 0) :
    finrank ℂ P + 4 = 6*n^4 ∧ Function.Injective (plusRead (physicalPlus n) P) ∧
    finrank ℂ ↥(Pᗮ ⊓ physicalPlus n) = 4 ∧
    (P ⊓ (physicalPlus n)ᗮ : Submodule ℂ (Fields n)) = ⊥ ∧ ⟪a.ket,y.ket⟫_ℂ = 0 := by
  have size : finrank ℂ P + 4 = 6*n^4 :=
    by_contra fun h => nz (sector_zero a y h f g c)
  have e : P ⊓ (physicalPlus n)ᗮ = ⊥ := by
    apply eq_bot_iff.mpr
    rintro u ⟨h,h'⟩
    rw [mem_bot]
    by_contra hu
    exact nz (opposite_zero a y u hu h h' f g c).2
  have j : Function.Injective (plusRead (physicalPlus n) P) := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro v hv
    have q : (v:Fields n) ∈ (physicalPlus n)ᗮ :=
      orthogonalProjection_eq_zero_iff.mp (Subtype.ext hv)
    have d : (v:Fields n) ∈ P ⊓ (physicalPlus n)ᗮ := ⟨v.prop,q⟩
    rw [e,mem_bot] at d
    exact Subtype.ext d
  refine ⟨size,j,?_,e,?_⟩
  · have x := finrank_add_inf_finrank_orthogonal (read_into (physicalPlus n) P)
    rw [read_complement,physicalPlus_rank] at x
    have b := (plusRead (physicalPlus n) P).finrank_range_add_finrank_ker
    rw [LinearMap.ker_eq_bot.mpr j,finrank_bot] at b
    rw [add_zero] at b
    rw [b] at x
    exact Nat.add_left_cancel (x.trans size.symm)
  · apply degree_zero
    rw [List.length_ofFn,List.length_ofFn,←roster_size a,←roster_size y,physicalPlus_rank]
    omega

theorem bare_bound (a : Roster (physicalPlus n) m) (y : Roster P k)
    (p : unitTest f) (q : unitTest g) (c : ℝ) :
    ‖barePair a.ket y.ket f g c‖ ≤ c^2*(3*(n:ℝ)^4)^2 := by
  rw [barePair,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (sq_nonneg _)
  have e : (∑ _i : RootColor n, ∑ _j : RootColor n, (1:ℝ)) = (3*(n:ℝ)^4)^2 := by
    simp [RootColor,Site,Fintype.card_prod]
    ring
  rw [←e]
  apply sum_le_sum
  intro i _
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  rw [double_mass,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
      Real.norm_eq_abs]
  exact mul_le_one₀ (mul_le_one₀ (p _) (abs_nonneg _) (q _)) (norm_nonneg _) (entry_bound a y i j)

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.pair_sector
#print axioms XuGap.MagneticGrid.bare_bound

end
/- END ORIGINAL BareSector.lean -/

/- BEGIN ORIGINAL MagneticSource/BareSeries.lean SHA256 df1f69c020e5c0bcb0ce90a59608c12e28ad36681b052da79d8c8a404a3f120e -/
section

/-!
# The donor polarity series preserves the quaternionic structure
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
variable {n : ℕ}
open XuGap.ActualFiniteSU2OverlapU01 (spinJ liftSpin gammaSpin gradingSpin chir adjColor
  advance polarity slack signCoeff wilsonX wilsonH wilsonLap wilsonDiff shift spinSeam)
open XuGap.ActualNativeQuaternionicMatrix
open Matrix
open scoped ComplexConjugate
variable {I : Type} [Fintype I] [DecidableEq I]
variable {J A B : Matrix I I ℂ}

theorem real_pow (h : jReal J A) (k : ℕ) : jReal J (A^k) := by
  induction k with
  | zero => rw [pow_zero]; exact jReal_one _
  | succ k ih => rw [pow_succ]; exact jReal_mul _ _ _ ih h

omit [DecidableEq I] in
theorem real_zero (J : Matrix I I ℂ) : jReal J 0 := by
  simp [jReal]

omit [DecidableEq I] in
theorem real_sum {α : Type*} (s : Finset α) (f : α → Matrix I I ℂ)
    (h : ∀ i, jReal J (f i)) : jReal J (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact real_zero _
  | @insert i s hi ih => rw [sum_insert hi]; exact jReal_add _ _ _ (h i) ih

omit [DecidableEq I] in
theorem real_series (f : ℕ → Matrix I I ℂ) (h : ∀ i, jReal J (f i)) :
    jReal J (∑' i, f i) := by
  by_cases hs : Summable f
  · have l : Continuous (fun M : Matrix I I ℂ => M * J) := by fun_prop
    have r : Continuous (fun M : Matrix I I ℂ => J * M.map star) := by
      have p : Continuous (fun M : Matrix I I ℂ => M.map star) :=
        continuous_pi fun i => continuous_pi fun j =>
          continuous_star.comp ((continuous_apply j).comp (continuous_apply i))
      exact continuous_const.mul p
    exact (isClosed_eq l r).mem_of_tendsto hs.hasSum (Filter.Eventually.of_forall fun s =>
      real_sum s f h)
  rw [tsum_eq_zero_of_not_summable hs]
  exact real_zero _

omit [DecidableEq I] in
theorem real_scaled (h : jReal J A) (z : ℂ) (r : star z = z) :
    jReal J (z • A) := by
  have e : (z.re:ℂ) = z := by
    apply Complex.ext
    · rfl
    · have q := congrArg Complex.im r
      simp [Complex.star_def] at q
      simp
      linarith
  rw [←e]
  exact jReal_real_smul _ _ _ h

theorem real_polar {M K : Op n} (h : jReal K M) : jReal K (polarity M) := by
  have w : jReal K (slack M) :=
    jReal_sub _ _ _ (jReal_one _) (real_scaled (real_pow h 2) _ (by norm_num))
  exact jReal_mul _ _ _ (real_scaled h _ (by norm_num))
    (real_series _ fun i => jReal_real_smul _ _ (signCoeff i) (real_pow w i))

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.real_pow
#print axioms XuGap.MagneticGrid.real_zero
#print axioms XuGap.MagneticGrid.real_sum
#print axioms XuGap.MagneticGrid.real_series
#print axioms XuGap.MagneticGrid.real_scaled
#print axioms XuGap.MagneticGrid.real_polar

end
/- END ORIGINAL BareSeries.lean -/

/- BEGIN ORIGINAL MagneticSource/BareSpin.lean SHA256 0fa5c9741f4cf18d68d84330973d966d6d08e2fc8e2101deb65655e247213b8c -/
section

/-!
# Charge commutation at the original Wilson spin indices
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
variable {n : ℕ}
open XuGap.ActualFiniteSU2OverlapU01 (spinJ liftSpin gammaSpin gradingSpin chir adjColor
  advance polarity slack signCoeff wilsonX wilsonH wilsonLap wilsonDiff shift spinSeam)
open XuGap.ActualNativeQuaternionicMatrix
open Matrix
open scoped ComplexConjugate
variable {I : Type} [Fintype I] [DecidableEq I]
variable {J A B : Matrix I I ℂ}

def spinAct (n : ℕ) : Op n := liftSpin spinJ

theorem spin_transpose (n : ℕ) : (spinAct n)ᵀ = -spinAct n := by
  have e : spinJᵀ = -spinJ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [spinJ]
  ext i j
  rw [transpose_apply,neg_apply,spinAct,liftSpin,liftSpin]
  by_cases h : i.1 = j.1 ∧ i.2.2 = j.2.2
  · rw [if_pos ⟨h.1.symm,h.2.symm⟩,if_pos h]
    exact congrFun (congrFun e i.2.1) j.2.1
  rw [if_neg h,if_neg (fun u => h ⟨u.1.symm,u.2.symm⟩),neg_zero]

theorem right_spin (D : Op n) (L : Matrix (Fin 4) (Fin 4) ℂ) (i j : Slot n) :
    (D * (liftSpin L : Op n)) i j = ∑ r, D i (j.1,r,j.2.2) * L r j.2.1 := by
  simp [Matrix.mul_apply,Slot,Fintype.sum_prod_type,liftSpin,ite_and]

theorem left_spin (D : Op n) (L : Matrix (Fin 4) (Fin 4) ℂ) (i j : Slot n) :
    ((liftSpin L : Op n) * D) i j = ∑ r, L i.2.1 r * D (i.1,r,i.2.2) j := by
  simp [Matrix.mul_apply,Slot,Fintype.sum_prod_type,liftSpin,ite_and]

theorem real_lift (n : ℕ) (D : Matrix (Fin 4) (Fin 4) ℂ) (h : jReal spinJ D) :
    jReal (spinAct n) (liftSpin D) := by
  unfold jReal spinAct
  ext i j
  rw [right_spin,left_spin]
  by_cases e : i.1 = j.1 ∧ i.2.2 = j.2.2
  · simp only [liftSpin,Matrix.map_apply,if_pos e]
    exact congrFun (congrFun h i.2.1) j.2.1
  simp [liftSpin,e]

theorem real_grading : jReal spinJ gradingSpin := by
  unfold jReal
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [spinJ,gradingSpin,
    Matrix.mul_apply,Fin.sum_univ_four] <;> simp only [show (2:Fin 4) = Fin.succ (Fin.succ 0) from rfl,
      show (3:Fin 4) = Fin.succ (Fin.succ (Fin.succ 0)) from rfl,
      show (2:Fin 3) = Fin.succ (Fin.succ 0) from rfl,Matrix.cons_val_succ,
      Matrix.cons_val_zero] <;> norm_num

theorem real_clifford (μ : Fin 4) : jReal spinJ (gammaSpin μ) := by
  unfold jReal
  ext i j
  fin_cases μ <;> fin_cases i <;> fin_cases j <;> norm_num [spinJ,gammaSpin,
    Matrix.mul_apply,Fin.sum_univ_four] <;> simp only [show (2:Fin 4) = Fin.succ (Fin.succ 0) from rfl,
      show (3:Fin 4) = Fin.succ (Fin.succ (Fin.succ 0)) from rfl,
      show (2:Fin 3) = Fin.succ (Fin.succ 0) from rfl,Matrix.cons_val_succ,
      Matrix.cons_val_zero] <;> norm_num

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.spin_transpose
#print axioms XuGap.MagneticGrid.right_spin
#print axioms XuGap.MagneticGrid.left_spin
#print axioms XuGap.MagneticGrid.real_lift
#print axioms XuGap.MagneticGrid.real_grading
#print axioms XuGap.MagneticGrid.real_clifford

end
/- END ORIGINAL BareSpin.lean -/

/- BEGIN ORIGINAL MagneticSource/BareWilson.lean SHA256 339d19ad14832dec7a889e8f0279cc7cf8b54ea1899f985f584da066c8aa7afb -/
section

/-!
# Wilson shifts on both spin prescriptions, with the magnetic seam on P
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
variable {n : ℕ}
open XuGap.ActualFiniteSU2OverlapU01 (spinJ liftSpin gammaSpin gradingSpin chir adjColor
  advance polarity slack signCoeff wilsonX wilsonH wilsonLap wilsonDiff shift spinSeam)
open XuGap.ActualNativeQuaternionicMatrix
open Matrix
open scoped ComplexConjugate
variable {I : Type} [Fintype I] [DecidableEq I]
variable {J A B : Matrix I I ℂ}
variable [NeZero n]

def fineShift (U : Config n) (w : Site n → Fin 4 → ℝ) (μ : Fin 4) : Op n :=
  fun i j => if j.1 = advance i.1 μ ∧ i.2.1=j.2.1 then
    (w i.1 μ:ℂ) * (adjColor (U (i.1,μ)) i.2.2 j.2.2 : ℂ) else 0

theorem fine_real (U : Config n) (w : Site n → Fin 4 → ℝ) (μ : Fin 4) :
    jReal (spinAct n) (fineShift U w μ) := by
  unfold jReal spinAct
  ext i j
  rw [right_spin,left_spin]
  by_cases e : j.1 = advance i.1 μ
  · simp [fineShift,e,ite_mul,mul_ite,Complex.star_def,apply_ite (starRingEnd ℂ)]
    ring
  simp [fineShift,e]

def fineKernel (U : Config n) (w : Site n → Fin 4 → ℝ) : Op n :=
  chir * (-1 + ∑ μ, (1 - (1/2:ℂ) • (fineShift U w μ + star (fineShift U w μ)) +
    liftSpin (gammaSpin μ) * ((1/2:ℂ) • (fineShift U w μ - star (fineShift U w μ)))))

theorem kernel_real (U : Config n) (w : Site n → Fin 4 → ℝ) :
    jReal (spinAct n) (fineKernel U w) := by
  refine jReal_mul _ _ _ (real_lift _ _ real_grading)
    (jReal_add _ _ _ (by simpa using jReal_sub (spinAct n) _ _ (real_zero _) (jReal_one _)) ?_)
  refine real_sum _ _ fun μ => ?_
  have a := fine_real U w μ
  have b := jReal_adjoint _ _ (spin_transpose _) a
  exact jReal_add _ _ _ (jReal_sub _ _ _ (jReal_one _)
    (real_scaled (jReal_add _ _ _ a b) _ (by norm_num)))
    (jReal_mul _ _ _ (real_lift _ _ (real_clifford μ))
    (real_scaled (jReal_sub _ _ _ a b) _ (by norm_num)))

def antiphase (x : Site n) (μ : Fin 4) : ℝ := (spinSeam x μ).re

theorem antishift (U : Config n) (μ : Fin 4) : fineShift U antiphase μ = shift U μ := by
  ext i j
  unfold fineShift shift antiphase spinSeam
  split_ifs <;> simp

theorem anti_kernel (U : Config n) : fineKernel U antiphase = wilsonH U := by
  simp only [fineKernel,wilsonH,wilsonX,wilsonLap,wilsonDiff,antishift]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.fine_real
#print axioms XuGap.MagneticGrid.kernel_real
#print axioms XuGap.MagneticGrid.antishift
#print axioms XuGap.MagneticGrid.anti_kernel

end
/- END ORIGINAL BareWilson.lean -/

/- BEGIN ORIGINAL MagneticSource/BareOccupation.lean SHA256 c27e136c2dc6975d5879f2c7ba02d429c88b1de0e7de177e1db1d689c4a1e20c -/
section

/-!
# Occupied subspaces of the microscopic periodic and antiperiodic Wilson kernels
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
variable {n : ℕ}
open XuGap.ActualFiniteSU2OverlapU01 (spinJ liftSpin gammaSpin gradingSpin chir adjColor
  advance polarity slack signCoeff wilsonX wilsonH wilsonLap wilsonDiff shift spinSeam)
open XuGap.ActualNativeQuaternionicMatrix
open Matrix
open scoped ComplexConjugate
variable {I : Type} [Fintype I] [DecidableEq I]
variable {J A B : Matrix I I ℂ}

theorem spin_action (u : Fields n) :
    flatten n (gridJ physicalJ u) = -(spinAct n *ᵥ star (flatten n u)) := by
  funext i
  change gridJ physicalJ u i.1 i.2.2 i.2.1 = _
  rw [gridJ_apply,PiLp.neg_apply,PiLp.neg_apply]
  simp [spinAct,mulVec,dotProduct,Slot,Fintype.sum_prod_type,liftSpin,ite_and]
  rfl

theorem commutes_on_fields {M : Op n} (e : jReal (spinAct n) M) (u : Fields n) :
    onFields M (gridJ physicalJ u) = gridJ physicalJ (onFields M u) := by
  have a : star (M *ᵥ flatten n u) = M.map star *ᵥ star (flatten n u) :=
    funext (RingHom.map_mulVec (starRingEnd ℂ) M (flatten n u))
  apply (flatten n).injective
  unfold jReal at e
  rw [flatten_onFields,spin_action,spin_action,flatten_onFields,a,mulVec_neg,
    mulVec_mulVec,mulVec_mulVec,e]

theorem invariant_range {M : Op n} (e : jReal (spinAct n) M) :
    ∀ u ∈ occupied M, gridJ physicalJ u ∈ occupied M := by
  rintro _ ⟨u,rfl⟩
  exact ⟨_,commutes_on_fields e u⟩

variable [NeZero n]

def fineOccupied (U : Config n) (w : Site n → Fin 4 → ℝ) : Op n :=
  (1/2:ℂ) • (1 + polarity (fineKernel U w))

theorem fine_invariant (U : Config n) (w : Site n → Fin 4 → ℝ) :
    ∀ u ∈ occupied (fineOccupied U w), gridJ physicalJ u ∈ occupied (fineOccupied U w) :=
  invariant_range (real_scaled (jReal_add _ _ _ (jReal_one _) (real_polar (kernel_real U w)))
    _ (by norm_num))

def periodicSpace (U : Config n) := occupied (fineOccupied (seam U) 1)

theorem periodic_order (U : Config n) : ∃ k, Nonempty (Roster (periodicSpace U) k) :=
  roster_exists _ (fine_invariant _ _)

theorem physical_order (U : Config n) :
    ∃ k, Nonempty (Roster (occupied ((1/2:ℂ) • (1 + polarity (wilsonH U)))) k) := by
  rw [←anti_kernel]
  exact roster_exists _ (fine_invariant U antiphase)

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.spin_action
#print axioms XuGap.MagneticGrid.commutes_on_fields
#print axioms XuGap.MagneticGrid.invariant_range
#print axioms XuGap.MagneticGrid.fine_invariant
#print axioms XuGap.MagneticGrid.periodic_order
#print axioms XuGap.MagneticGrid.physical_order

end
/- END ORIGINAL BareOccupation.lean -/

/- BEGIN ORIGINAL MagneticSource/BareContinuity.lean SHA256 40be3461398ca293edd9173a3012181d6685cb8f403d8e4a15fe77a456e8f49c -/
section

/-!
# Continuity of the finite wedge and its measured entries
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
variable {n : ℕ}
open XuGap.ActualFiniteSU2OverlapU01 (spinJ liftSpin gammaSpin gradingSpin chir adjColor
  advance polarity slack signCoeff wilsonX wilsonH wilsonLap wilsonDiff shift spinSeam)
open XuGap.ActualNativeQuaternionicMatrix
open Matrix
open scoped ComplexConjugate
variable {I : Type} [Fintype I] [DecidableEq I]
variable {J A B : Matrix I I ℂ}
open MeasureTheory Filter Topology
variable {α : Type} [MeasurableSpace α] {m k : ℕ}

theorem continuous_insert {E : Type} [TopologicalSpace E] {v : E → Fields n} {f : E → State n}
    (a : Continuous v) (b : Continuous f) :
    Continuous (fun z => insertField (v z) (f z)) := by
  let R : Fields n →ₗ[ℂ] State n →ₗ[ℂ] State n :=
    { toFun := insertField
      map_add' := fun u w => LinearMap.ext (insert_add u w)
      map_smul' := fun c w => LinearMap.ext (insert_scale c w) }
  let T : Fields n →ₗ[ℂ] State n →L[ℂ] State n :=
    (LinearMap.toContinuousLinearMap : (State n →ₗ[ℂ] State n) ≃ₗ[ℂ]
      (State n →L[ℂ] State n)).toLinearMap.comp R
  exact (T.continuous_of_finiteDimensional.comp a).clm_apply b

theorem continuous_filled (m : ℕ) :
    Continuous (fun v : Fin m → Fields n => filled (List.ofFn v)) := by
  induction m with
  | zero =>
    simp only [List.ofFn_zero]
    exact continuous_const
  | succ m ih =>
    simp only [List.ofFn_succ,filled]
    exact continuous_insert (continuous_apply _) (ih.comp (continuous_pi fun i => continuous_apply _))

theorem continuous_pair (i : RootColor n) : Continuous (plusPair i) :=
  continuous_insert continuous_const (continuous_insert continuous_const continuous_id)

theorem continuous_marked (u : State n) (f g : Site n → ℝ) (c : ℝ) :
    Continuous (fun v => barePair u v f g c) := by
  simp only [barePair,double_mass]
  refine continuous_const.mul (continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ => ?_)
  exact continuous_const.mul (continuous_const.inner ((continuous_pair i).comp (continuous_pair j)))

theorem continuous_partner (n : ℕ) : Continuous (gridJ physicalJ : Fields n → Fields n) := by
  apply Isometry.continuous
  apply Isometry.of_dist_eq
  intro v w
  rw [dist_eq_norm,dist_eq_norm,←field_sub,fieldJ_norm]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.continuous_insert
#print axioms XuGap.MagneticGrid.continuous_filled
#print axioms XuGap.MagneticGrid.continuous_pair
#print axioms XuGap.MagneticGrid.continuous_marked
#print axioms XuGap.MagneticGrid.continuous_partner

end
/- END ORIGINAL BareContinuity.lean -/

/- BEGIN ORIGINAL MagneticSource/BareGraph.lean SHA256 de7561a9f148acec0af4474ec1ff297e08994d97d14caa2ea81e3f2369c886a5 -/
section

/-!
# Polynomial equations for a spanning orthonormal frame at variable rank
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
variable {n : ℕ}
open XuGap.ActualFiniteSU2OverlapU01 (spinJ liftSpin gammaSpin gradingSpin chir adjColor
  advance polarity slack signCoeff wilsonX wilsonH wilsonLap wilsonDiff shift spinSeam)
open XuGap.ActualNativeQuaternionicMatrix
open Matrix
open scoped ComplexConjugate
variable {I : Type} [Fintype I] [DecidableEq I]
variable {J A B : Matrix I I ℂ}
open MeasureTheory Filter Topology
variable {α : Type} [MeasurableSpace α] {m k : ℕ}

abbrev Entries (n : ℕ) := Slot n → Slot n → ℂ
abbrev GraphData (n k : ℕ) := Entries n × (Fin (2*k) → Fields n) × (Fin (2*k) → Fields n)

def onArray (M : Entries n) : Fields n →ₗ[ℂ] Fields n := onFields (Matrix.of M)

theorem continuous_array {E : Type} [TopologicalSpace E] {M : E → Entries n}
    {u : E → Fields n} (a : Continuous M) (b : Continuous u) :
    Continuous (fun z => onArray (M z) (u z)) := by
  have c : Continuous (fun z => Matrix.of (M z)) := a
  exact (flatten n).symm.toLinearMap.continuous_of_finiteDimensional.comp
    (c.matrix_mulVec ((flatten n).toLinearMap.continuous_of_finiteDimensional.comp b))

def onFrame {d : ℕ} (v : Fin d → Fields n) (u : Fields n) :=
  ∑ i, ⟪v i,u⟫_ℂ • v i

theorem frame_mem {d : ℕ} (v : Fin d → Fields n) (u : Fields n) :
    onFrame v u ∈ span ℂ (Set.range v) :=
  Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (subset_span (Set.mem_range_self i)))

theorem frame_fixed {d : ℕ} (v : Fin d → Fields n) (h : Orthonormal ℂ v)
    (u : Fields n) (q : u ∈ span ℂ (Set.range v)) : onFrame v u = u := by
  induction q using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i,rfl⟩ := hy
    simp [onFrame,orthonormal_iff_ite.mp h,ite_smul]
  | zero => simp [onFrame]
  | add u v _ _ a b =>
    simp only [onFrame,inner_add_right,add_smul,sum_add_distrib] at *
    rw [a,b]
  | smul c t _ e =>
    simp only [onFrame,inner_smul_right,MulAction.mul_smul,←Finset.smul_sum] at *
    rw [e]

def inGraph (d : GraphData n k) : Prop :=
  (∀ i j, ⟪d.2.1 i,d.2.1 j⟫_ℂ = if i=j then 1 else 0) ∧
  (∀ i, d.2.1 (adjacent k (i,1)) = gridJ physicalJ (d.2.1 (adjacent k (i,0)))) ∧
  (∀ i, onArray d.1 (d.2.2 i) = d.2.1 i) ∧
  (∀ u, onFrame d.2.1 (onArray d.1 u) = onArray d.1 u)

theorem graph_roster (M : Entries n) (v : Fin (2*k) → Fields n) :
    (∃ w, inGraph (M,v,w)) ↔ ∃ y : Roster (LinearMap.range (onArray M)) k, v = y.v := by
  constructor
  · rintro ⟨w,h,a,q,e⟩
    refine ⟨⟨⟨v,a⟩,orthonormal_iff_ite.mpr h,?_⟩,rfl⟩
    apply le_antisymm
    · apply span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact ⟨w i,q i⟩
    rintro _ ⟨u,rfl⟩
    exact (show onFrame v (onArray M u) = onArray M u from e u) ▸ frame_mem v (onArray M u)
  rintro ⟨y,rfl⟩
  have g (i : Fin (2*k)) : ∃ u, onArray M u = y.v i :=
    y.full.le (subset_span (Set.mem_range_self i))
  choose w h using g
  exact ⟨w,orthonormal_iff_ite.mp y.orth,y.pair,h,fun u =>
    frame_fixed y.v y.orth _ (y.full.symm.le (LinearMap.mem_range_self _ u))⟩

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.continuous_array
#print axioms XuGap.MagneticGrid.frame_mem
#print axioms XuGap.MagneticGrid.frame_fixed
#print axioms XuGap.MagneticGrid.graph_roster

end
/- END ORIGINAL BareGraph.lean -/

/- BEGIN ORIGINAL MagneticSource/BareClosed.lean SHA256 d915e30eb2388d35ac46421da974189e4a2c1497ae3d8a764ce7c8abf5552b70 -/
section

/-!
# A countable union of compact images for each scalar reading
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
variable {n : ℕ}
open XuGap.ActualFiniteSU2OverlapU01 (spinJ liftSpin gammaSpin gradingSpin chir adjColor
  advance polarity slack signCoeff wilsonX wilsonH wilsonLap wilsonDiff shift spinSeam)
open XuGap.ActualNativeQuaternionicMatrix
open Matrix
open scoped ComplexConjugate
variable {I : Type} [Fintype I] [DecidableEq I]
variable {J A B : Matrix I I ℂ}
set_option synthInstance.maxHeartbeats 180000
open MeasureTheory Filter Topology
variable {α : Type} [MeasurableSpace α] {m k : ℕ}

theorem closed_frame (n k : ℕ) : IsClosed {d : GraphData n k | inGraph d} := by
  have p (i : Fin (2*k)) : Continuous (fun d : GraphData n k => d.2.1 i) :=
    (continuous_apply _).comp (continuous_fst.comp continuous_snd)
  have q (i : Fin (2*k)) : Continuous (fun d : GraphData n k => d.2.2 i) :=
    (continuous_apply _).comp (continuous_snd.comp continuous_snd)
  have h (u : Fields n) : Continuous (fun d : GraphData n k => onArray d.1 u) :=
    continuous_array continuous_fst continuous_const
  simp only [inGraph,Set.setOf_and,Set.setOf_forall]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
  · exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_eq ((p i).inner (p j)) continuous_const
  · exact isClosed_iInter fun i => isClosed_eq (p _) ((continuous_partner _).comp (p _))
  · exact isClosed_iInter fun i => isClosed_eq (continuous_array continuous_fst (q i)) (p i)
  · exact isClosed_iInter fun u => isClosed_eq (continuous_finset_sum _ fun i _ =>
      ((p i).inner (h u)).smul (p i)) (h u)

theorem closed_image {X Y : Type} [TopologicalSpace X] [SigmaCompactSpace X]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {s : Set X} (a : IsClosed s) {F : X → Y} (b : Continuous F) :
    MeasurableSet (F '' s) := by
  obtain ⟨K,h,e⟩ := IsSigmaCompact.image b
    (isSigmaCompact_iff_sigmaCompactSpace.mpr a.sigmaCompactSpace)
  rw [←e]
  exact MeasurableSet.iUnion fun i => (h i).isClosed.measurableSet

def observed (k : ℕ) (F : State n → ℝ) (S : Set ℝ) : Set (Entries n) :=
  Prod.fst '' ({d : GraphData n k | inGraph d} ∩
    (fun d => F (filled (List.ofFn d.2.1))) ⁻¹' S)

theorem observed_borel (k : ℕ) {F : State n → ℝ} (c : Continuous F)
    {S : Set ℝ} (s : IsClosed S) : MeasurableSet (observed k F S) := by
  have base (Y : Type) [TopologicalSpace Y] [SigmaCompactSpace Y] :
      SigmaCompactSpace (Entries n × (Fin (2*k) → Y) × (Fin (2*k) → Y)) := by
    infer_instance
  letI : SigmaCompactSpace (GraphData n k) := base (Fields n)
  exact closed_image ((closed_frame n k).inter (s.preimage
    (c.comp ((continuous_filled _).comp (continuous_fst.comp continuous_snd))))) continuous_fst

theorem observed_iff (k : ℕ) (F : State n → ℝ) (S : Set ℝ) (M : Entries n) :
    M ∈ observed k F S ↔ ∃ y : Roster (LinearMap.range (onArray M)) k, F y.ket ∈ S := by
  constructor
  · rintro ⟨⟨A,v,w⟩,⟨h,e⟩,rfl⟩
    obtain ⟨y,rfl⟩ := (graph_roster A v).mp ⟨w,h⟩
    exact ⟨y,e⟩
  rintro ⟨y,e⟩
  obtain ⟨w,h⟩ := (graph_roster M y.v).mpr ⟨y,rfl⟩
  exact ⟨(M,y.v,w),⟨h,e⟩,rfl⟩

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.closed_frame
#print axioms XuGap.MagneticGrid.closed_image
#print axioms XuGap.MagneticGrid.observed_borel
#print axioms XuGap.MagneticGrid.observed_iff

end
/- END ORIGINAL BareClosed.lean -/

/- BEGIN ORIGINAL MagneticSource/BareBorel.lean SHA256 8a381e7f1af4a49bfa07171735481f2836e08f057b64d5a0aa6f5340188351fd -/
section

/-!
# Measurability with no choice of a continuous rank or orientation
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
variable {n : ℕ}
open XuGap.ActualFiniteSU2OverlapU01 (spinJ liftSpin gammaSpin gradingSpin chir adjColor
  advance polarity slack signCoeff wilsonX wilsonH wilsonLap wilsonDiff shift spinSeam)
open XuGap.ActualNativeQuaternionicMatrix
open Matrix
open scoped ComplexConjugate
variable {I : Type} [Fintype I] [DecidableEq I]
variable {J A B : Matrix I I ℂ}
open MeasureTheory Filter Topology
variable {α : Type} [MeasurableSpace α] {m k : ℕ}
set_option synthInstance.maxHeartbeats 180000

theorem measured_ket {A : α → Entries n} (e : Measurable A)
    (t : α → State n) (a : ∀ z, ∃ k, ∃ y : Roster (LinearMap.range (onArray (A z))) k,
      t z = y.ket) {F : State n → ℝ} (h : Continuous F) :
    Measurable (fun z => F (t z)) := by
  apply measurable_of_isClosed
  intro S s
  have q : (fun z => F (t z)) ⁻¹' S = A ⁻¹' (⋃ k, observed k F S) := by
    ext z
    obtain ⟨m,y,p⟩ := a z
    simp only [Set.mem_preimage,Set.mem_iUnion,observed_iff,p]
    constructor
    · exact fun c => ⟨m,y,c⟩
    rintro ⟨k,b,c⟩
    rwa [roster_unique y b] at c
  rw [q]
  exact e (MeasurableSet.iUnion fun k => observed_borel _ h s)

theorem borel_sum {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [PolishSpace E] (f : ℕ → α → E) (h : ∀ j, Measurable (f j)) :
    Measurable (fun z => ∑' j, f j z) := by
  classical
  let V := {z | Summable (fun j => f j z)}
  have m (s : Finset ℕ) : Measurable (fun z => ∑ j ∈ s, f j z) :=
    Finset.measurable_sum _ fun j _ => h j
  have b : MeasurableSet V := measurableSet_exists_tendsto (l:=atTop) m
  apply measurable_of_tendsto_metrizable' (atTop : Filter (Finset ℕ))
    (fun s => (m s).indicator b)
  apply tendsto_pi_nhds.mpr
  intro z
  by_cases q : z ∈ V
  · simp only [Set.indicator_of_mem q]
    exact (show Summable (fun j => f j z) from q).hasSum
  · simp only [Set.indicator_of_not_mem q,
      tsum_eq_zero_of_not_summable (show ¬ Summable (fun j => f j z) from q)]
    exact tendsto_const_nhds

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.measured_ket
#print axioms XuGap.MagneticGrid.borel_sum

end
/- END ORIGINAL BareBorel.lean -/

/- BEGIN ORIGINAL MagneticSource/BareLinks.lean SHA256 c110ed3194e8a81f835aaf64da6fdd6cf7bbcced72bec7212739a87308bf2c99 -/
section

/-!
# Continuity before summing the Wilson series
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
variable {n : ℕ}
open XuGap.ActualFiniteSU2OverlapU01 (spinJ liftSpin gammaSpin gradingSpin chir adjColor
  advance polarity slack signCoeff wilsonX wilsonH wilsonLap wilsonDiff shift spinSeam)
open XuGap.ActualNativeQuaternionicMatrix
open Matrix
open scoped ComplexConjugate
variable {I : Type} [Fintype I] [DecidableEq I]
variable {J A B : Matrix I I ℂ}
open MeasureTheory Filter Topology
variable {α : Type} [MeasurableSpace α] {m k : ℕ}
set_option synthInstance.maxHeartbeats 180000
open XuGap.ActualFiniteSU2OverlapU01 (SU2 Link Mat2 fundamental colorBasis traceReal collar
  cutoffBump gaugeHaar linkMeasure plaquetteWeight)

theorem continuous_link : Continuous fundamental :=
  continuous_subtype_val.comp continuous_subtype_val

theorem continuous_seam (n : ℕ) : Continuous (seam (n:=n)) := by
  apply continuous_pi
  intro i
  exact (continuous_apply i).mul continuous_const

theorem continuous_color (i j : Fin 3) : Continuous (fun u : SU2 => adjColor u i j) := by
  apply continuous_const.mul
  exact Complex.continuous_re.comp (((continuous_const.matrix_mul continuous_link).matrix_mul
    continuous_const).matrix_mul continuous_link.matrix_conjTranspose).matrix_trace

variable [NeZero n]

theorem continuous_shift (w : Site n → Fin 4 → ℝ) (μ : Fin 4) :
    Continuous (fun U : Config n => fineShift U w μ) := by
  apply continuous_matrix
  intro i j
  unfold fineShift
  split
  · exact continuous_const.mul (Complex.continuous_ofReal.comp
      ((continuous_color _ _).comp (continuous_apply _)))
  · exact continuous_const

theorem continuous_kernel (w : Site n → Fin 4 → ℝ) :
    Continuous (fun U : Config n => fineKernel U w) := by
  refine continuous_const.matrix_mul (continuous_const.add (continuous_finset_sum _ fun μ _ => ?_))
  have c := continuous_shift w μ
  exact (continuous_const.sub (continuous_const.smul (c.add c.star))).add
    (continuous_const.matrix_mul (continuous_const.smul (c.sub c.star)))

omit [NeZero n] in
theorem summand_continuous (n k : ℕ) :
    Continuous (fun M : Op n => (signCoeff k:ℂ) • (slack M)^k) := by
  exact continuous_const.smul ((continuous_const.sub
    (continuous_const.smul (continuous_id.pow 2))).pow k)

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.continuous_link
#print axioms XuGap.MagneticGrid.continuous_seam
#print axioms XuGap.MagneticGrid.continuous_color
#print axioms XuGap.MagneticGrid.continuous_shift
#print axioms XuGap.MagneticGrid.continuous_kernel
#print axioms XuGap.MagneticGrid.summand_continuous

end
/- END ORIGINAL BareLinks.lean -/

/- BEGIN ORIGINAL MagneticSource/BareMatrix.lean SHA256 d9496864cb8a51c3c5f55afcbec5ca451a5b4c852eaa91e7ffc9f0ba4b6c0c88 -/
section

/-!
# Borel overlap and occupation on the entire configuration space
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
variable {n : ℕ}
open XuGap.ActualFiniteSU2OverlapU01 (spinJ liftSpin gammaSpin gradingSpin chir adjColor
  advance polarity slack signCoeff wilsonX wilsonH wilsonLap wilsonDiff shift spinSeam)
open XuGap.ActualNativeQuaternionicMatrix
open Matrix
open scoped ComplexConjugate
variable {I : Type} [Fintype I] [DecidableEq I]
variable {J A B : Matrix I I ℂ}
open MeasureTheory Filter Topology
variable {α : Type} [MeasurableSpace α] {m k : ℕ}
set_option synthInstance.maxHeartbeats 180000
open XuGap.ActualFiniteSU2OverlapU01 (SU2 Link Mat2 fundamental colorBasis traceReal collar
  cutoffBump gaugeHaar linkMeasure plaquetteWeight)

def bareEntries (M : Op n) : Entries n := M

theorem sum_borel (n : ℕ) :
    Measurable (fun M : Entries n =>
      bareEntries (∑' k, (signCoeff k:ℂ) • (slack (Matrix.of M))^k)) := by
  have b (I : Type) [Fintype I] : PolishSpace (I → I → ℂ) := by
    constructor
  letI : PolishSpace (Entries n) := b (Slot n)
  let f := fun k (M : Entries n) => bareEntries ((signCoeff k:ℂ) • (slack (Matrix.of M))^k)
  have h (k : ℕ) : Measurable (f k) :=
    (show Continuous (f k) from summand_continuous n k).measurable
  exact borel_sum f h

theorem periodic_borel (n : ℕ) [NeZero n] :
    Measurable (fun U : Config n => bareEntries (fineOccupied (seam U) 1)) := by
  have c : Continuous (fun U : Config n => bareEntries (fineKernel (seam U) 1)) :=
    (continuous_kernel _).comp (continuous_seam n)
  have e := (sum_borel n).comp c.measurable
  apply measurable_pi_lambda
  intro i
  apply measurable_pi_lambda
  intro j
  simp only [bareEntries,fineOccupied,polarity,smul_apply,add_apply,mul_apply,smul_eq_mul]
  refine measurable_const.mul (measurable_const.add (Finset.measurable_sum _ fun r _ => ?_))
  exact (measurable_const.mul ((measurable_pi_apply r).comp
    ((measurable_pi_apply i).comp c.measurable))).mul
      ((measurable_pi_apply j).comp ((measurable_pi_apply r).comp e))

def plusKet (n : ℕ) := ((roster_exists (physicalPlus n) pair_plus).choose_spec.some).ket

def fineKet (U : Config n) [NeZero n] := ((periodic_order U).choose_spec.some).ket

theorem plus_choice (n : ℕ) : ∃ m, ∃ y : Roster (physicalPlus n) m, plusKet n = y.ket :=
  ⟨_,(roster_exists (physicalPlus n) pair_plus).choose_spec.some,rfl⟩

theorem fine_choice (U : Config n) [NeZero n] :
    ∃ k, ∃ y : Roster (periodicSpace U) k, fineKet U = y.ket :=
  ⟨_,(periodic_order U).choose_spec.some,rfl⟩

theorem measurable_reading [NeZero n] (F : State n → ℝ) (c : Continuous F) :
    Measurable (fun U : Config n => F (fineKet U)) :=
  measured_ket (periodic_borel n) _ (fun z => fine_choice z) c

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.sum_borel
#print axioms XuGap.MagneticGrid.periodic_borel
#print axioms XuGap.MagneticGrid.plus_choice
#print axioms XuGap.MagneticGrid.fine_choice
#print axioms XuGap.MagneticGrid.measurable_reading

end
/- END ORIGINAL BareMatrix.lean -/

/- BEGIN ORIGINAL MagneticSource/BareCollar.lean SHA256 4d16cb0b1350c7fb98cf501964993c5eb041373caab77d8f4dd55e88f0f24ee5 -/
section

/-!
# The unmodified collar is measurable and takes values in the unit interval
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
variable {n : ℕ}
open XuGap.ActualFiniteSU2OverlapU01 (spinJ liftSpin gammaSpin gradingSpin chir adjColor
  advance polarity slack signCoeff wilsonX wilsonH wilsonLap wilsonDiff shift spinSeam)
open XuGap.ActualNativeQuaternionicMatrix
open Matrix
open scoped ComplexConjugate
variable {I : Type} [Fintype I] [DecidableEq I]
variable {J A B : Matrix I I ℂ}
open MeasureTheory Filter Topology
variable {α : Type} [MeasurableSpace α] {m k : ℕ}
set_option synthInstance.maxHeartbeats 180000
open XuGap.ActualFiniteSU2OverlapU01 (SU2 Link Mat2 fundamental colorBasis traceReal collar
  cutoffBump gaugeHaar linkMeasure plaquetteWeight)

theorem bump_unit (M : Mat2) : 0 ≤ cutoffBump M ∧ cutoffBump M ≤ 1 := by
  unfold cutoffBump
  split
  next h =>
    refine ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr ?_⟩
    simp only [inv_neg,neg_nonpos]
    exact inv_nonneg.mpr (sub_nonneg.mpr h.le)
  · norm_num

theorem collar_unit (M : Mat2) : 0 ≤ collar M ∧ collar M ≤ 1 := by
  refine ⟨integral_nonneg fun u => mul_nonneg (bump_unit _).1 (bump_unit _).1,?_⟩
  let q := fun v : SU2 => cutoffBump (fundamental v) * cutoffBump (star M * fundamental v)
  change ∫ v, q v ∂gaugeHaar ≤ 1
  by_cases h : Integrable q gaugeHaar
  · have e : ∀ u, q u ≤ 1 :=
      fun u => mul_le_one₀ (bump_unit _).2 (bump_unit _).1 (bump_unit _).2
    simpa using integral_mono h (integrable_const (1:ℝ)) e
  rw [integral_undef h]
  norm_num

theorem bump_meas {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {L : X → Mat2} (c : Continuous L) :
    Measurable (fun x => cutoffBump (L x)) := by
  have e : Measurable (fun x => (240:ℝ)^2*(2-traceReal (L x))) :=
    (continuous_const.mul (continuous_const.sub
      (Complex.continuous_re.comp c.matrix_trace))).measurable
  exact Measurable.ite (measurableSet_lt e measurable_const)
    ((measurable_const.sub e).inv.neg.exp) measurable_const

theorem collar_meas {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {L : X → Mat2} (c : Continuous L) :
    Measurable (fun x => collar (L x)) := by
  have a : Continuous (fun v : X × SU2 => fundamental v.2) := continuous_link.comp continuous_snd
  have b : Continuous (fun v : X × SU2 => star (L v.1) * fundamental v.2) :=
    (c.comp continuous_fst).star.matrix_mul a
  exact ((bump_meas a).mul (bump_meas b)).stronglyMeasurable.integral_prod_right.measurable

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.bump_unit
#print axioms XuGap.MagneticGrid.collar_unit
#print axioms XuGap.MagneticGrid.bump_meas
#print axioms XuGap.MagneticGrid.collar_meas

end
/- END ORIGINAL BareCollar.lean -/

/- BEGIN ORIGINAL MagneticSource/BareSquare.lean SHA256 8953eee7c895946ed2cc218e8d62ad789afb81bdb85442b6445c32f3aee3f3e3 -/
section

/-!
# The actual twisted plaquette with the central sign removed from the action
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
variable {n : ℕ}
open XuGap.ActualFiniteSU2OverlapU01 (spinJ liftSpin gammaSpin gradingSpin chir adjColor
  advance polarity slack signCoeff wilsonX wilsonH wilsonLap wilsonDiff shift spinSeam)
open XuGap.ActualNativeQuaternionicMatrix
open Matrix
open scoped ComplexConjugate
variable {I : Type} [Fintype I] [DecidableEq I]
variable {J A B : Matrix I I ℂ}
open MeasureTheory Filter Topology
variable {α : Type} [MeasurableSpace α] {m k : ℕ}
set_option synthInstance.maxHeartbeats 180000
open XuGap.ActualFiniteSU2OverlapU01 (SU2 Link Mat2 fundamental colorBasis traceReal collar
  cutoffBump gaugeHaar linkMeasure plaquetteWeight)
open XuGap.NativePTransitions947 (Mat U gamma)
open XuGap.NativePSU2947 (SU SU_mul SU_inv gamma_SU)
open XuGap.ActualU1GaugeAdmissionU01 (fundamental_trace_le)
variable [NeZero n]

theorem cover_special (A : Config n) (x : Site n) (i j : Fin 4) :
    SU (coverSquare A x i j) := by
  refine SU_mul (SU_mul (SU_mul (special_link _) ?_) (SU_inv ?_)) (SU_inv (special_link _))
  · exact SU_mul (SU_mul (gamma_SU _) (special_link _)) (SU_inv (gamma_SU _))
  · exact SU_mul (SU_mul (gamma_SU _) (special_link _)) (SU_inv (gamma_SU _))

theorem continuous_square (x : Site n) (i j : Fin 4) :
    Continuous (fun A : Config n => (coverSquare A x i j:Mat)) := by
  have e (y : Site n) (d : Fin 4) :
      Continuous (fun A : Config n => fundamental (A (y,d))) :=
    continuous_link.comp (continuous_apply _)
  have val (u : SU2) : (unitaryLink u : Mat) = fundamental u := rfl
  have starval (u : SU2) : ((unitaryLink u)⁻¹:U).val = star (fundamental u) := rfl
  simp only [coverSquare,_root_.mul_inv_rev,inv_inv,Units.val_mul,val,starval]
  simp only [←mul_assoc (gamma (wind x j):Mat)]
  exact (((e _ _).matrix_mul ((continuous_const.matrix_mul (e _ _)).matrix_mul
    continuous_const)).matrix_mul ((continuous_const.matrix_mul (e _ _).star).matrix_mul
      continuous_const)).matrix_mul (e _ _).star

theorem cover_price (A : Config n) (x : Site n) (i j : Fin 4) (β : ℝ) (p : 0 ≤ β) :
    0 ≤ plaquetteWeight β (coverSquare A x i j:Mat) ∧
    plaquetteWeight β (coverSquare A x i j:Mat) ≤ Real.exp β := by
  have b := fundamental_trace_le (special _ (cover_special A x i j))
  change traceReal (coverSquare A x i j:Mat) ≤ 2 at b
  have h := collar_unit (coverSquare A x i j:Mat)
  refine ⟨mul_nonneg (Real.exp_pos _).le h.1,?_⟩
  unfold plaquetteWeight
  refine (mul_le_of_le_one_right (Real.exp_pos _).le h.2).trans (Real.exp_le_exp.mpr ?_)
  nlinarith

theorem cover_meas (x : Site n) (i j : Fin 4) (β : ℝ) :
    Measurable (fun A : Config n => plaquetteWeight β (coverSquare A x i j:Mat)) := by
  have a := continuous_square x i j
  exact (continuous_const.mul (Complex.continuous_re.comp a.matrix_trace)).measurable.exp.mul
    (collar_meas a)

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.cover_special
#print axioms XuGap.MagneticGrid.continuous_square
#print axioms XuGap.MagneticGrid.cover_price
#print axioms XuGap.MagneticGrid.cover_meas

end
/- END ORIGINAL BareSquare.lean -/

/- BEGIN ORIGINAL MagneticSource/BareGauge.lean SHA256 a04c9ebf0cad0d1a41c809eed732b9d49969a2000bfbad63a4248790dea3a4e5 -/
section

/-!
# The product Haar law with the original collar on every increasing plane
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
variable {n : ℕ}
open XuGap.ActualFiniteSU2OverlapU01 (spinJ liftSpin gammaSpin gradingSpin chir adjColor
  advance polarity slack signCoeff wilsonX wilsonH wilsonLap wilsonDiff shift spinSeam)
open XuGap.ActualNativeQuaternionicMatrix
open Matrix
open scoped ComplexConjugate
variable {I : Type} [Fintype I] [DecidableEq I]
variable {J A B : Matrix I I ℂ}
open MeasureTheory Filter Topology
variable {α : Type} [MeasurableSpace α] {m k : ℕ}
set_option synthInstance.maxHeartbeats 180000
open XuGap.ActualFiniteSU2OverlapU01 (SU2 Link Mat2 fundamental colorBasis traceReal collar
  cutoffBump gaugeHaar linkMeasure plaquetteWeight)
open XuGap.NativePTransitions947 (Mat U gamma)
open XuGap.NativePSU2947 (SU SU_mul SU_inv gamma_SU)
open XuGap.ActualU1GaugeAdmissionU01 (fundamental_trace_le)
variable [NeZero n]

def planeWeight (β : ℝ) (A : Config n) (x : Site n) (i j : Fin 4) :=
  if i < j then plaquetteWeight β (coverSquare A x i j:Mat) else 1

def twistedGauge (β : ℝ) (A : Config n) :=
  ∏ x : Site n, ∏ i : Fin 4, ∏ j : Fin 4, planeWeight β A x i j

theorem measurable_twisted (β : ℝ) : Measurable (twistedGauge (n:=n) β) := by
  refine Finset.measurable_prod _ fun x _ => Finset.measurable_prod _ fun i _ =>
    Finset.measurable_prod _ fun j _ => ?_
  by_cases e : i<j
  · simp only [planeWeight,if_pos e]
    exact cover_meas _ _ _ _
  simp only [planeWeight,if_neg e]
  exact measurable_const

theorem gauge_positive (β : ℝ) (A : Config n) : 0 ≤ twistedGauge β A := by
  refine prod_nonneg fun x _ => prod_nonneg fun i _ => prod_nonneg fun j _ => ?_
  unfold planeWeight
  split
  · exact mul_nonneg (Real.exp_pos _).le (collar_unit _).1
  exact zero_le_one

theorem gauge_ceiling (β : ℝ) (p : 0 ≤ β) (A : Config n) :
    twistedGauge β A ≤ (Real.exp β)^(6*n^4) := by
  let q (i j : Fin 4) := if i<j then Real.exp β else 1
  have h (x : Site n) (i j : Fin 4) : 0 ≤ planeWeight β A x i j ∧ planeWeight β A x i j ≤ q i j := by
    unfold planeWeight q
    split
    · exact cover_price _ _ _ _ _ p
    exact ⟨zero_le_one,le_rfl⟩
  have u (x : Site n) : (∏ i : Fin 4, ∏ j : Fin 4, planeWeight β A x i j) ≤
      (∏ i : Fin 4, ∏ j : Fin 4, q i j) :=
    prod_le_prod (fun i _ => prod_nonneg fun j _ => (h x i j).1)
      (fun i _ => prod_le_prod (fun j _ => (h x i j).1) (fun j _ => (h x i j).2))
  have e : (∏ i : Fin 4, ∏ j : Fin 4, q i j) = (Real.exp β)^6 := by
    simp [q,Fin.prod_univ_four]
    ring
  refine (prod_le_prod (fun x _ => prod_nonneg fun i _ => prod_nonneg fun j _ =>
    (h x i j).1) (fun x _ => u x)).trans_eq ?_
  rw [e,prod_const,card_univ,←pow_mul]
  congr 1
  simp [Site]
  ring

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.measurable_twisted
#print axioms XuGap.MagneticGrid.gauge_positive
#print axioms XuGap.MagneticGrid.gauge_ceiling

end
/- END ORIGINAL BareGauge.lean -/

/- BEGIN ORIGINAL MagneticSource/BareReadings.lean SHA256 7776fe74708a1b25ce06e3561c0c2d0af07711c43db60a4495df2a4693bc8119 -/
section

/-!
# Both microscopic densities before auxiliary transport
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
variable {n : ℕ}
open XuGap.ActualFiniteSU2OverlapU01 (spinJ liftSpin gammaSpin gradingSpin chir adjColor
  advance polarity slack signCoeff wilsonX wilsonH wilsonLap wilsonDiff shift spinSeam)
open XuGap.ActualNativeQuaternionicMatrix
open Matrix
open scoped ComplexConjugate
variable {I : Type} [Fintype I] [DecidableEq I]
variable {J A B : Matrix I I ℂ}
open MeasureTheory Filter Topology
variable {α : Type} [MeasurableSpace α] {m k : ℕ}
set_option synthInstance.maxHeartbeats 180000
open XuGap.ActualFiniteSU2OverlapU01 (SU2 Link Mat2 fundamental colorBasis traceReal collar
  cutoffBump gaugeHaar linkMeasure plaquetteWeight)
open XuGap.NativePTransitions947 (Mat U gamma)
open XuGap.NativePSU2947 (SU SU_mul SU_inv gamma_SU)
open XuGap.ActualU1GaugeAdmissionU01 (fundamental_trace_le)
variable [NeZero n]

def emptyRead (A : Config n) := (⟪plusKet n,fineKet A⟫_ℂ).re

def doubleRead (K : ℕ) (c : ℝ) (A : Config n) :=
  (barePair (plusKet n) (fineKet A) (gridProbe n 0 K) (gridProbe n Real.pi K) c).re

theorem empty_meas (n : ℕ) [NeZero n] : Measurable (emptyRead (n:=n)) :=
  measurable_reading (fun v => (⟪plusKet n,v⟫_ℂ).re)
    (Complex.continuous_re.comp (continuous_const.inner continuous_id))

theorem double_meas (K : ℕ) (c : ℝ) : Measurable (doubleRead (n:=n) K c) :=
  measurable_reading (fun v => (barePair (plusKet n) v (gridProbe n 0 K)
    (gridProbe n Real.pi K) c).re) (Complex.continuous_re.comp (continuous_marked _ _ _ _))

theorem empty_bound (A : Config n) : 0 ≤ emptyRead A ∧ emptyRead A ≤ 1 := by
  obtain ⟨_,a,e⟩ := plus_choice n
  obtain ⟨_,y,d⟩ := fine_choice A
  rw [emptyRead,e,d]
  exact ⟨(vacuum_sign a y).1,(vacuum_sign a y).2.1⟩

theorem double_bound (K : ℕ) (c : ℝ) (A : Config n) :
    0 ≤ doubleRead K c A ∧ doubleRead K c A ≤ c^2*(3*(n:ℝ)^4)^2 := by
  obtain ⟨_,a,e⟩ := plus_choice n
  obtain ⟨_,y,d⟩ := fine_choice A
  rw [doubleRead,e,d]
  exact ⟨(bare_positive a y (fun x => (profile_unit _).1) (fun x => (profile_unit _).1) c).1,
    (Complex.re_le_norm _).trans (bare_bound a y (probe_unit _ _ _) (probe_unit _ _ _) c)⟩

theorem fine_support (K : ℕ) (c : ℝ) (A : Config n) (nz : doubleRead K c A ≠ 0) :
    finrank ℂ (periodicSpace A) + 4 = 6*n^4 ∧
    Function.Injective (plusRead (physicalPlus n) (periodicSpace A)) ∧
    finrank ℂ ↥((periodicSpace A)ᗮ ⊓ physicalPlus n) = 4 ∧
    periodicSpace A ⊓ (physicalPlus n)ᗮ = ⊥ ∧ emptyRead A = 0 := by
  obtain ⟨_,a,e⟩ := plus_choice n
  obtain ⟨_,y,d⟩ := fine_choice A
  rw [doubleRead,e,d] at nz
  rw [emptyRead,e,d]
  obtain ⟨s,u,t,r,h⟩ := pair_sector a y
    (f:=gridProbe n 0 K) (g:=gridProbe n Real.pi K) (c:=c)
    (fun h => nz (by rw [h,Complex.zero_re]))
  exact ⟨s,u,t,r,by rw [h,Complex.zero_re]⟩

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.empty_meas
#print axioms XuGap.MagneticGrid.double_meas
#print axioms XuGap.MagneticGrid.empty_bound
#print axioms XuGap.MagneticGrid.double_bound
#print axioms XuGap.MagneticGrid.fine_support

end
/- END ORIGINAL BareReadings.lean -/

/- BEGIN ORIGINAL MagneticSource/BareParameters.lean SHA256 be25baa9aba47f55fca182bbc7da4bd5277095c82937b38104b0f8216eae620c -/
section

/-!
# Original cutoff, running mass-line eigenvalues and common compensation
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
variable {n : ℕ}
open XuGap.ActualFiniteSU2OverlapU01 (spinJ liftSpin gammaSpin gradingSpin chir adjColor
  advance polarity slack signCoeff wilsonX wilsonH wilsonLap wilsonDiff shift spinSeam)
open XuGap.ActualNativeQuaternionicMatrix
open Matrix
open scoped ComplexConjugate
variable {I : Type} [Fintype I] [DecidableEq I]
variable {J A B : Matrix I I ℂ}
open MeasureTheory Filter Topology
variable {α : Type} [MeasurableSpace α] {m k : ℕ}
set_option synthInstance.maxHeartbeats 180000
open XuGap.ActualFiniteSU2OverlapU01 (SU2 Link Mat2 fundamental colorBasis traceReal collar
  cutoffBump gaugeHaar linkMeasure plaquetteWeight)
variable {S : MagneticScales} {K : ℕ}
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩

structure Micro (S : MagneticScales) where
  k : ℕ
  N : ℕ
  positive : 0 < k
  depth : 0 < N
  β : ℝ
  nonneg : 0 ≤ β
  eigenvalue : Fin N → ℝ
  wave : ∀ j, 0 < eigenvalue j
  u : ℝ

def Micro.L (a : Micro S) := 3^a.k
def Micro.side (a : Micro S) := S.n*a.L^a.N
def Micro.spacing (a : Micro S) := S.a/(a.L:ℝ)^a.N
def Micro.running (a : Micro S) := (a.L:ℝ)^(3*a.N) / ∏ j, a.eigenvalue j
def Micro.mass (a : Micro S) := a.spacing^4*S.h⁻¹^2*a.running

theorem micro_side (a : Micro S) : 0 < a.side := by
  unfold Micro.side Micro.L
  have p := S.hn
  positivity

theorem micro_period (a : Micro S) : (a.side:ℝ)*a.spacing = S.period := by
  have e : 0 < a.L := by unfold Micro.L; positivity
  rw [Micro.spacing,Micro.side,MagneticScales.period,Nat.cast_mul,Nat.cast_pow]
  field_simp
  ring

theorem micro_mass (a : Micro S) :
    a.mass = S.a^4*S.h⁻¹^2/((a.L:ℝ)^a.N * ∏ j, a.eigenvalue j) ∧ 0 < a.mass := by
  have e : 0 < a.L := by unfold Micro.L; positivity
  have l : 0 < ∏ j, a.eigenvalue j := prod_pos fun i _ => a.wave i
  have q := S.ha
  have z := S.hh
  refine ⟨?_,?_⟩
  · rw [Micro.mass,Micro.spacing,Micro.running,mul_comm 3,pow_mul]
    field_simp
    ring
  · unfold Micro.mass Micro.running Micro.spacing
    positivity

theorem running_identity (a : Micro S) :
    (∏ j, ((a.L:ℝ)^3)⁻¹ * a.eigenvalue j) * a.running = 1 := by
  have e : 0 < a.L := by unfold Micro.L; positivity
  have l : 0 < ∏ j, a.eigenvalue j := prod_pos fun i _ => a.wave i
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,inv_pow,←pow_mul,Micro.running]
  field_simp

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.micro_side
#print axioms XuGap.MagneticGrid.micro_period
#print axioms XuGap.MagneticGrid.micro_mass
#print axioms XuGap.MagneticGrid.running_identity

end
/- END ORIGINAL BareParameters.lean -/

/- BEGIN ORIGINAL MagneticSource/BareLaw.lean SHA256 354e9dbe0fad8c27f2f4bf577b011eccad571e31cdf93503e404e6ecaf1c56aa -/
section

/-!
# Integrable unsquared occupation densities, including zeros of the unmarked one
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
variable {n : ℕ}
open XuGap.ActualFiniteSU2OverlapU01 (spinJ liftSpin gammaSpin gradingSpin chir adjColor
  advance polarity slack signCoeff wilsonX wilsonH wilsonLap wilsonDiff shift spinSeam)
open XuGap.ActualNativeQuaternionicMatrix
open Matrix
open scoped ComplexConjugate
variable {I : Type} [Fintype I] [DecidableEq I]
variable {J A B : Matrix I I ℂ}
open MeasureTheory Filter Topology
variable {α : Type} [MeasurableSpace α] {m k : ℕ}
set_option synthInstance.maxHeartbeats 180000
open XuGap.ActualFiniteSU2OverlapU01 (SU2 Link Mat2 fundamental colorBasis traceReal collar
  cutoffBump gaugeHaar linkMeasure plaquetteWeight)
variable {S : MagneticScales} {K : ℕ}
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
local instance (a : Micro S) : NeZero a.side := ⟨(micro_side a).ne'⟩
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance

structure Column (a : Micro S) where
  test : Config a.side → ℝ
  scale : ℝ
  meas : Measurable test
  bound : ∀ A, 0 ≤ test A ∧ test A ≤ scale

def Micro.vac (a : Micro S) : Column a :=
  ⟨emptyRead,1,empty_meas _,empty_bound⟩

def Micro.pair (a : Micro S) (K : ℕ) : Column a :=
  ⟨doubleRead K a.mass,_,double_meas _ _,double_bound _ _⟩

def Column.density {a : Micro S} (y : Column a) (U : Config a.side) :=
  twistedGauge a.β U * y.test U

def Column.integral {a : Micro S} (y : Column a) :=
  ∫ U, y.density U ∂linkMeasure a.side

def Column.compensated {a : Micro S} (y : Column a) :=
  Real.exp (-a.u) * y.integral

variable {a : Micro S} (y : Column a)

theorem density_nonneg (U : Config a.side) : 0 ≤ y.density U :=
  mul_nonneg (gauge_positive _ _) (y.bound _).1

theorem density_bound (U : Config a.side) :
    y.density U ≤ Real.exp a.β ^ (6*a.side^4)*y.scale :=
  mul_le_mul (gauge_ceiling _ a.nonneg U) (y.bound U).2 (y.bound U).1 (by positivity)

theorem density_meas : Measurable y.density :=
  (measurable_twisted _).mul y.meas

theorem density_integrable : Integrable y.density (linkMeasure a.side) := by
  refine (integrable_const (Real.exp a.β ^ (6*a.side^4)*y.scale)).mono'
    (density_meas y).aestronglyMeasurable ?_
  exact Eventually.of_forall fun U => by
    rw [Real.norm_eq_abs,abs_of_nonneg (density_nonneg y U)]
    exact density_bound y U

theorem density_disjoint (a : Micro S) (K : ℕ) (U : Config a.side) :
    a.vac.density U * (a.pair K).density U = 0 := by
  change twistedGauge _ _ * emptyRead U * (twistedGauge _ _ * doubleRead K a.mass U) = 0
  by_cases z : doubleRead K a.mass U = 0
  · rw [z,mul_zero,mul_zero]
  rw [(fine_support K a.mass U z).2.2.2.2,mul_zero,zero_mul]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.density_nonneg
#print axioms XuGap.MagneticGrid.density_bound
#print axioms XuGap.MagneticGrid.density_meas
#print axioms XuGap.MagneticGrid.density_integrable
#print axioms XuGap.MagneticGrid.density_disjoint

end
/- END ORIGINAL BareLaw.lean -/

/- BEGIN ORIGINAL MagneticSource/BareBond.lean SHA256 a0914c19c9ddf2c553299f586f042e25206a1fcff5ecfb2ab3f3a2083e6c33a9 -/
section

/-!
# Positive intermediate likelihoods and full Fubini before taking any limit
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
variable {n : ℕ}
open XuGap.ActualFiniteSU2OverlapU01 (spinJ liftSpin gammaSpin gradingSpin chir adjColor
  advance polarity slack signCoeff wilsonX wilsonH wilsonLap wilsonDiff shift spinSeam)
open XuGap.ActualNativeQuaternionicMatrix
open Matrix
open scoped ComplexConjugate
variable {I : Type} [Fintype I] [DecidableEq I]
variable {J A B : Matrix I I ℂ}
open MeasureTheory Filter Topology
variable {α : Type} [MeasurableSpace α] {m k : ℕ}
set_option synthInstance.maxHeartbeats 180000
open XuGap.ActualFiniteSU2OverlapU01 (SU2 Link Mat2 fundamental colorBasis traceReal collar
  cutoffBump gaugeHaar linkMeasure plaquetteWeight)
variable {S : MagneticScales} {K : ℕ}
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
local instance (a : Micro S) : NeZero a.side := ⟨(micro_side a).ne'⟩
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance

structure Bond (n m : ℕ) where
  read : Config n → Config m → ℝ
  meas : Measurable (Function.uncurry read)
  pos : ∀ U V, 0 ≤ read U V
  unit : ∀ U, ∫ V, read U V ∂linkMeasure m = 1

variable (w : Bond n m) {f : Config n → ℝ}

def Bond.out (w : Bond n m) (f : Config n → ℝ) (V : Config m) :=
  ∫ U, f U * w.read U V ∂linkMeasure n

theorem bond_meas (U : Config n) : Measurable (w.read U) :=
  w.meas.comp (measurable_const.prodMk measurable_id)

theorem bond_integrable (U : Config n) : Integrable (w.read U) (linkMeasure m) := by
  by_contra h
  have a := w.unit U
  rw [integral_undef h] at a
  exact zero_ne_one a

theorem joint_integrable (h : Measurable f) (i : Integrable f (linkMeasure n)) :
    Integrable (Function.uncurry fun U V => f U * w.read U V)
      ((linkMeasure n).prod (linkMeasure m)) := by
  apply (integrable_prod_iff ((h.comp measurable_fst).mul w.meas).aestronglyMeasurable).mpr
  refine ⟨Eventually.of_forall fun U => (bond_integrable w U).const_mul (f U),?_⟩
  have e (U : Config n) :
      (∫ V, ‖f U * w.read U V‖ ∂linkMeasure m) = ‖f U‖ := by
    simp_rw [norm_mul,Real.norm_eq_abs (w.read U _),abs_of_nonneg (w.pos U _)]
    rw [integral_const_mul,w.unit,mul_one]
  change Integrable (fun U => ∫ V, ‖f U * w.read U V‖ ∂linkMeasure m) (linkMeasure n)
  simp_rw [e]
  exact i.norm

theorem out_meas (h : Measurable f) : Measurable (w.out f) :=
  (((h.comp measurable_fst).mul w.meas).stronglyMeasurable.integral_prod_left
    (μ:=linkMeasure n)).measurable

theorem out_pos (h : ∀ U, 0 ≤ f U) (V : Config m) : 0 ≤ w.out f V :=
  integral_nonneg fun U => mul_nonneg (h U) (w.pos U V)

theorem out_integrable (h : Measurable f) (i : Integrable f (linkMeasure n)) :
    Integrable (w.out f) (linkMeasure m) := (joint_integrable w h i).integral_prod_right

theorem out_mass (h : Measurable f) (i : Integrable f (linkMeasure n)) :
    (∫ V, w.out f V ∂linkMeasure m) = ∫ U, f U ∂linkMeasure n := by
  unfold Bond.out
  rw [←integral_integral_swap (joint_integrable w h i)]
  simp_rw [integral_const_mul,w.unit,mul_one]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.bond_meas
#print axioms XuGap.MagneticGrid.bond_integrable
#print axioms XuGap.MagneticGrid.joint_integrable
#print axioms XuGap.MagneticGrid.out_meas
#print axioms XuGap.MagneticGrid.out_pos
#print axioms XuGap.MagneticGrid.out_integrable
#print axioms XuGap.MagneticGrid.out_mass

end
/- END ORIGINAL BareBond.lean -/

/- BEGIN ORIGINAL MagneticSource/BareChain.lean SHA256 6cbe48170211956a445b2587d79088b7179f15c687ca87af894d4365fe2c4fa4 -/
section

/-!
# One sequence of auxiliary gauge laws for both marked and empty words
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
variable {n : ℕ}
open XuGap.ActualFiniteSU2OverlapU01 (spinJ liftSpin gammaSpin gradingSpin chir adjColor
  advance polarity slack signCoeff wilsonX wilsonH wilsonLap wilsonDiff shift spinSeam)
open XuGap.ActualNativeQuaternionicMatrix
open Matrix
open scoped ComplexConjugate
variable {I : Type} [Fintype I] [DecidableEq I]
variable {J A B : Matrix I I ℂ}
open MeasureTheory Filter Topology
variable {α : Type} [MeasurableSpace α] {m k : ℕ}
set_option synthInstance.maxHeartbeats 180000
open XuGap.ActualFiniteSU2OverlapU01 (SU2 Link Mat2 fundamental colorBasis traceReal collar
  cutoffBump gaugeHaar linkMeasure plaquetteWeight)
variable {S : MagneticScales} {K : ℕ}
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
local instance (a : Micro S) : NeZero a.side := ⟨(micro_side a).ne'⟩
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance

inductive Chain : ℕ → ℕ → Type
  | stay (n : ℕ) : Chain n n
  | step {n m k : ℕ} : Chain n m → Bond m k → Chain n k

def Chain.out : {n m : ℕ} → Chain n m → (Config n → ℝ) → (Config m → ℝ)
  | _,_,.stay _,f => f
  | _,_,.step z w,f => w.out (Chain.out z f)

variable {a : Micro S} (z : Chain a.side S.n)

theorem chain_positive (t : Chain n m) (f : Config n → ℝ) (p : ∀ U, 0 ≤ f U) :
    ∀ V, 0 ≤ t.out f V := by
  induction t with
  | stay => rw [Chain.out]; exact p
  | step _ w ih => rw [Chain.out]; exact out_pos w ih

theorem chain_integral (t : Chain n m) (f : Config n → ℝ) (h : Measurable f)
    (i : Integrable f (linkMeasure n)) :
    Measurable (t.out f) ∧ Integrable (t.out f) (linkMeasure m) ∧
    (∫ V, t.out f V ∂linkMeasure m) = ∫ U, f U ∂linkMeasure n := by
  induction t with
  | stay => rw [Chain.out]; exact ⟨h,i,rfl⟩
  | step _ w ih =>
    rw [Chain.out]
    obtain ⟨q,b,d⟩ := ih
    exact ⟨out_meas w q,out_integrable w q b,(out_mass w q b).trans d⟩

def atTerminal (z : Chain a.side S.n) (y : Column a) (V : Config S.n) :=
  Real.exp (-a.u) * z.out y.density V

theorem terminal_sign (y : Column a) (V : Config S.n) : 0 ≤ atTerminal z y V :=
  mul_nonneg (Real.exp_pos _).le (chain_positive z _ (density_nonneg y) V)

theorem terminal_integrable (y : Column a) :
    Integrable (atTerminal z y) (linkMeasure S.n) :=
  (chain_integral z _ (density_meas y) (density_integrable y)).2.1.const_mul (Real.exp (-a.u))

theorem terminal_original (y : Column a) :
    (∫ V, atTerminal z y V ∂linkMeasure S.n) = y.compensated := by
  unfold atTerminal
  rw [integral_const_mul,(chain_integral z _ (density_meas y) (density_integrable y)).2.2]
  rfl

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.chain_positive
#print axioms XuGap.MagneticGrid.chain_integral
#print axioms XuGap.MagneticGrid.terminal_sign
#print axioms XuGap.MagneticGrid.terminal_integrable
#print axioms XuGap.MagneticGrid.terminal_original

end
/- END ORIGINAL BareChain.lean -/

