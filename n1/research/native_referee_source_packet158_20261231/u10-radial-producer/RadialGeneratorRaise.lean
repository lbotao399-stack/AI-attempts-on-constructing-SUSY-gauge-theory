import RadialRawFiltration

/-! The concrete generator correction raises factor count at fixed
half-weight. This is the last finite filtration input to E-bijective. -/
noncomputable section
open scoped BigOperators
open LatticeGap LatticeDag.Symmetry
namespace LinearJets.RadialRaw

def Bound (w c : ℕ) (A : Jets) : Prop :=
  ∀ ds, A ds ∈ countDim (w+2*ds.length) c

def CBound (w c : ℕ) (A : ColourJets) : Prop := ∀ a, Bound w c (A a)

theorem bound_leibniz {w z c e : ℕ} (A B : Jets)
    (hA : Bound w c A) (hB : Bound z e B) (ds : Dirs) :
    leibniz ds A B ∈ countDim (w+z+2*ds.length) (c+e) := by
  induction ds generalizing w z c e A B with
  | nil =>
    simpa [leibniz] using countDim_mul (hA []) (hB [])
  | cons μ ds ih =>
    have hA' : Bound (w+2) c (fun t => A (t++[μ])) := by
      intro t
      convert hA (t++[μ]) using 1 <;> simp <;> omega
    have hB' : Bound (z+2) e (fun t => B (t++[μ])) := by
      intro t
      convert hB (t++[μ]) using 1 <;> simp <;> omega
    have a := ih (fun t => A (t++[μ])) B hA' hB
    have b := ih A (fun t => B (t++[μ])) hA hB'
    have a' : leibniz ds (fun t => A (t++[μ])) B ∈
        countDim (w+z+2*(μ::ds).length) (c+e) := by
      convert a using 1 <;> simp <;> omega
    have b' : leibniz ds A (fun t => B (t++[μ])) ∈
        countDim (w+z+2*(μ::ds).length) (c+e) := by
      convert b using 1 <;> simp <;> omega
    exact Submodule.add_mem _ a' b'

theorem bound_product {w z c e : ℕ} {A B : Jets}
    (hA : Bound w c A) (hB : Bound z e B) :
    Bound (w+z) (c+e) (jetsMul A B) := by
  intro ds
  simpa [jetsMul] using bound_leibniz A B hA hB ds.reverse

theorem cbound_mono_count {w c e : ℕ} {A : ColourJets}
    (h : e ≤ c) (hA : CBound w c A) : CBound w e A :=
  fun a ds => countDim_mono le_rfl h (hA a ds)

theorem cbound_add {w c : ℕ} {A B : ColourJets}
    (hA : CBound w c A) (hB : CBound w c B) : CBound w c (A+B) :=
  fun a ds => Submodule.add_mem _ (hA a ds) (hB a ds)

theorem cbound_sub {w c : ℕ} {A B : ColourJets}
    (hA : CBound w c A) (hB : CBound w c B) : CBound w c (A-B) :=
  fun a ds => Submodule.sub_mem _ (hA a ds) (hB a ds)

theorem cbound_cross {w z c e : ℕ} {A B : ColourJets}
    (hA : CBound w c A) (hB : CBound z e B) :
    CBound (w+z) (c+e) (cross A B) := by
  intro a ds
  fin_cases a
  · exact Submodule.sub_mem _ (bound_product (hA 1) (hB 2) ds)
      (bound_product (hA 2) (hB 1) ds)
  · exact Submodule.sub_mem _ (bound_product (hA 2) (hB 0) ds)
      (bound_product (hA 0) (hB 2) ds)
  · exact Submodule.sub_mem _ (bound_product (hA 0) (hB 1) ds)
      (bound_product (hA 1) (hB 0) ds)

theorem cbound_B (ρ σ : Fin 4) : CBound 4 1 (B ρ σ) := by
  intro a ds
  change FreeAlgebra.ι ℂ (.curv ds ρ σ,a) ∈ _
  rw [← word_one]
  exact countDim_word [(.curv ds ρ σ,a)] (by simp [wordWeight,Letter.weight]) (by simp)

theorem cbound_X (α : Fin 4) : CBound 3 1 (X α) := by
  intro a ds
  change FreeAlgebra.ι ℂ (.gluino ds α,a) ∈ _
  rw [← word_one]
  exact countDim_word [(.gluino ds α,a)] (by simp [wordWeight,Letter.weight]) (by simp)

theorem cbound_potential (μ : Fin 4) : CBound 2 1 (potential μ) := by
  intro a ds
  unfold potential
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro i _
  have hlen : (ds.take i.val ++ ds.drop (i.val+1)).length + 1 = ds.length := by
    simp [List.length_take,List.length_drop,Nat.min_eq_left (Nat.le_of_lt i.isLt)]
    omega
  have t := cbound_B (ds.get i) μ a (ds.take i.val ++ ds.drop (i.val+1))
  convert t using 1 <;> omega

theorem cbound_F (ρ σ : Fin 4) : CBound 4 1 (F ρ σ) :=
  cbound_add (cbound_B ρ σ)
    (cbound_mono_count (by decide : 1 ≤ 2) (cbound_cross (cbound_potential ρ) (cbound_potential σ)))

theorem cbound_F_error (ρ σ : Fin 4) : CBound 4 2 (F ρ σ-B ρ σ) := by
  change CBound 4 2 (B ρ σ + cross (potential ρ) (potential σ) - B ρ σ)
  rw [add_sub_cancel_left]
  exact cbound_cross (cbound_potential ρ) (cbound_potential σ)

theorem cbound_d (μ : Fin 4) {w c : ℕ} {A : ColourJets}
    (h : CBound w c A) : CBound (w+2) c (d μ A) := by
  intro a ds
  change A a (ds++[μ]) ∈ _
  convert h a (ds++[μ]) using 1 <;> simp <;> omega

theorem cbound_D (μ : Fin 4) {w c : ℕ} {A : ColourJets}
    (h : CBound w c A) : CBound (w+2) c (D μ A) := by
  have t := cbound_mono_count (by omega : c ≤ 1+c) (cbound_cross (cbound_potential μ) h)
  unfold D
  exact cbound_add (cbound_d μ h) (by simpa [add_comm] using t)

theorem cbound_covs {w c : ℕ} {A : ColourJets} (h : CBound w c A) (ds : Dirs) :
    CBound (w+2*ds.length) c (covs ds A) := by
  induction ds with
  | nil => simpa [covs] using h
  | cons μ ds ih =>
    change CBound (w+2*(μ::ds).length) c (D μ (covs ds A))
    convert cbound_D μ ih using 1 <;> simp <;> omega

def ordinary (ds : Dirs) (A : ColourJets) : ColourJets := ds.foldr d A

theorem ordinary_eval (ds : Dirs) (A : ColourJets) (a : Fin 3) (t : Dirs) :
    ordinary ds A a t = A a (t++ds) := by
  induction ds generalizing t with
  | nil => simp [ordinary]
  | cons μ ds ih =>
    change ordinary ds A a (t++[μ]) = A a (t++μ::ds)
    rw [ih,List.append_assoc]
    rfl

theorem covs_error {w : ℕ} {A A0 : ColourJets} (hA : CBound w 1 A)
    (hE : CBound w 2 (A-A0)) (ds : Dirs) :
    CBound (w+2*ds.length) 2 (covs ds A-ordinary ds A0) := by
  induction ds with
  | nil => simpa [covs,ordinary] using hE
  | cons μ ds ih =>
    have a := cbound_d μ ih
    have b := cbound_cross (cbound_potential μ) (cbound_covs hA ds)
    have eq : covs (μ::ds) A-ordinary (μ::ds) A0 =
        d μ (covs ds A-ordinary ds A0) + cross (potential μ) (covs ds A) := by
      funext i t
      change (covs ds A i (t++[μ]) + cross (potential μ) (covs ds A) i t) -
        ordinary ds A0 i (t++[μ]) =
        (covs ds A i (t++[μ])-ordinary ds A0 i (t++[μ])) +
          cross (potential μ) (covs ds A) i t
      abel
    rw [eq]
    have a' : CBound (w+2*(μ::ds).length) 2 (d μ (covs ds A-ordinary ds A0)) := by
      convert a using 1 <;> simp <;> omega
    have b' : CBound (w+2*(μ::ds).length) 2 (cross (potential μ) (covs ds A)) := by
      convert b using 1 <;> simp <;> omega
    exact cbound_add a' b'

theorem generator_raise : GeneratorRaise := by
  intro p
  rcases p with ⟨(⟨ds,ρ,σ⟩|⟨ds,α⟩),a⟩
  · have t := covs_error (cbound_F ρ σ) (cbound_F_error ρ σ) ds a []
    rw [show (covs ds (F ρ σ)-ordinary ds (B ρ σ)) a [] =
        covs ds (F ρ σ) a []-ordinary ds (B ρ σ) a [] from rfl,ordinary_eval] at t
    simp only [List.nil_append,List.length_nil,mul_zero,add_zero,B] at t
    change FreeAlgebra.ι ℂ (.curv ds ρ σ,a)-covs ds (F ρ σ) a [] ∈ _
    simpa [neg_sub,Letter.weight] using Submodule.neg_mem _ t
  · have z : CBound 3 2 (X α-X α) := by intro a ds; simp
    have t := covs_error (cbound_X α) z ds a []
    rw [show (covs ds (X α)-ordinary ds (X α)) a [] =
        covs ds (X α) a []-ordinary ds (X α) a [] from rfl,ordinary_eval] at t
    simp only [List.nil_append,List.length_nil,mul_zero,add_zero,X] at t
    change FreeAlgebra.ι ℂ (.gluino ds α,a)-covs ds (X α) a [] ∈ _
    simpa [neg_sub,Letter.weight] using Submodule.neg_mem _ t

theorem radial_expand_bijective : Function.Bijective expandL :=
  expand_bijective_of_raise generator_raise

#print axioms LinearJets.RadialRaw.bound_leibniz
#print axioms LinearJets.RadialRaw.cbound_potential
#print axioms LinearJets.RadialRaw.covs_error
#print axioms LinearJets.RadialRaw.generator_raise
#print axioms LinearJets.RadialRaw.radial_expand_bijective
end LinearJets.RadialRaw
