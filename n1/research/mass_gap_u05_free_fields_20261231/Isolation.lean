import TensorJets.Result

/-! # Separating profiles of one new label at a time -/

noncomputable section
namespace FieldBasis
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000

open Filter Topology Function LatticeGap
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.Symmetry
open scoped ContDiff
variable {n : ℕ} {P Q : Raw} {μ ν : Fin 4}
open GoT hiding eps
open LatticeDag LatticeDag.OneMap DerivativeFields TotalJets
variable {tr : Trajectory} {R : Renormalization tr} {F : Fam} {γ : List (Fin 4)}
variable {V W : Label} {i N : ℕ} {m k : ℕ}
variable {q : ℕ → Module.End ℂ Label} {J : ℕ → Renormalization tr}
variable {b : Raw →ₗ[ℂ] Label}
open TensorJets

/-! An explicit admissible massless trajectory for use in algebraic separation -/

/-- Only the coefficient table at a single cutoff will be used. -/
def exampleTr : Trajectory where
  a N := ((N:ℝ)+2)⁻¹
  a_pos _ := by positivity
  a_lim := (tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  side i := 2 * ((i:ℝ)+1)
  side_lim := (tendsto_atTop_add_const_right atTop (1:ℝ)
    tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num)
  lattice i N := ⟨2 * ((i+1)*(N+2)), by
    have p : 0 < (i+1)*(N+2) := by positivity
    omega, even_two.mul_right _⟩
  lattice_side := by
    intro i N
    dsimp
    push_cast
    field_simp
    rw [mul_assoc]
  β _ N := (3/Real.pi^2) * Real.log ((N:ℝ)+2)
  β_nonneg := by
    intro i N
    exact mul_nonneg (by positivity) (Real.log_nonneg (by linarith [(Nat.cast_nonneg (α := ℝ) N)]))
  β_run := by
    intro i
    apply tendsto_const_nhds.congr'
    filter_upwards with N
    have p : 0 < Real.log ((N:ℝ)+2) :=
      Real.log_pos (by linarith [(Nat.cast_nonneg (α := ℝ) N)])
    simp [p.ne']
  m _ _ := 0
  m_nonneg _ _ := le_rfl
  m_lim := by intro i K; simp

/-! A coefficient prescription that isolates one level of independent inputs -/

theorem zero_seed (tr : Trajectory) :
    ∃ R : Renormalization tr, OneMap.Covariant R ∧ fam R = 0 := by
  have a : IsRen tr 0 := fun _ _ _ => zero_good _ _
  obtain ⟨R,e⟩ := a.exists_ren
  refine ⟨R,⟨fun μ V => ?_,fun V => ?_⟩,e⟩ <;> simp [e]

/-- The identifying test may be chosen to vanish on all but one independent level. -/
theorem isolate (tr : Trajectory) (sp : Splits q) (m : ℕ) :
    ∃ R : Renormalization tr, Compatible R ∧
      (∀ V : fresh m (q m), ∃ P, fam R V.val = plainFam P ∧ V.val.val = classicalZero.mkQ P) ∧
      ∀ n, n ≠ m → ∀ V : fresh n (q n), fam R V.val = 0 := by
  obtain ⟨A,g⟩ := normalize tr sp
  obtain ⟨B,s,e⟩ := zero_seed tr
  let K : ℕ → Renormalization tr := fun n => if n = m+1 then A else B
  have t : Seeds K := by
    intro n
    dsimp [K]
    split
    · exact g.covariant
    exact s
  obtain ⟨R,⟨h,_,u⟩,_⟩ := complete_seeds sp t
  refine ⟨R,h,fun V => ?_,fun n d V => ?_⟩
  · rw [u.new m V.val V.property.1 V.property.2,show K (m+1) = A by simp [K]]
    exact g.inputs m V.val V.property.1 V.property.2
  rw [u.new n V.val V.property.1 V.property.2,show K (n+1) = B by simp [K,d],e]
  rfl

/-! Sorted profiles at a fixed cutoff identify ordered total derivatives -/

abbrev IndexList := { γ : List (Fin 4) // γ.Sorted (· ≤ ·) }

theorem put_head {a : Fin 4} (h : (a::γ).Sorted (· ≤ ·)) :
    put (a+1) γ = a::γ := by
  change List.orderedInsert (· ≤ ·) (a + 1 - 1) γ = _
  rw [add_sub_cancel_right]
  cases γ with
  | nil => rfl
  | cons c l => exact List.orderedInsert_of_le _ _ ((List.pairwise_cons.mp h).1 c (by simp))

theorem minus_D (a : Fin 4) (γ : List (Fin 4)) (V : Label) :
    reverseD (a::γ) V = -D (a+1) (reverseD γ V) := by
  rw [reverseD_cons,D,add_sub_cancel_right]

theorem reverse_level (γ : List (Fin 4)) (v : V ∈ Label.dim n) :
    reverseD γ V ∈ Label.dim (n+2*γ.length) := by
  induction γ with
  | nil => simpa [reverseD] using v
  | cons a l ih =>
    rw [minus_D,List.length_cons,show n+2*(l.length+1) = n+2*l.length+2 by omega]
    exact neg_mem (D_level _ _ _ ih)

theorem reverse_table (c : Compatible R) (h : γ.Sorted (· ≤ ·))
    (e : fam R V i N = Finsupp.single [] P) :
    fam R (reverseD γ V) i N = Finsupp.single γ P := by
  induction γ with
  | nil => exact e
  | cons a l ih =>
    have p (μ : Fin 4) (F : Fam) : -(S μ F) = push μ F := by
      funext r t
      change -((-1:ℂ) • (F r t).embDomain (put μ)) = _
      rw [neg_one_smul,neg_neg]
      rfl
    rw [minus_D,map_neg,c,p]
    change (fam R (reverseD l V) i N).embDomain (put (a+1)) = _
    rw [ih (List.pairwise_cons.mp h).2,Finsupp.embDomain_single,put_head h]

/-! Reading one level and one derivative list on the whole label space -/

def entry (R : Renormalization tr) (b : Raw →ₗ[ℂ] Label) (γ : IndexList) :
    Module.End ℂ Label :=
  b ∘ₗ Finsupp.lapply γ.val ∘ₗ R.ren 0 0

theorem entry_at (c : Compatible R) (r : Represents b) (e : fam R V = plainFam P)
    (g : V.val = classicalZero.mkQ P) (x y : IndexList) :
    entry R b x (reverseD y.val V) = if y = x then V else 0 := by
  have a : fam R V 0 0 = Finsupp.single [] P := by rw [e,plainFam_apply]
  change b (fam R (reverseD y.val V) 0 0 x.val) = _
  rw [reverse_table c y.property a,Finsupp.single_apply]
  by_cases u : y = x
  · subst y
    simp [r _ _ g]
  rw [if_neg (mt Subtype.ext u),if_neg u,map_zero]

theorem entry_zero (c : Compatible R) (e : fam R V = 0) (b : Raw →ₗ[ℂ] Label)
    (x y : IndexList) : entry R b x (reverseD y.val V) = 0 := by
  have a : fam R V 0 0 = Finsupp.single [] (0:Raw) := by rw [e]; simp
  change b (fam R (reverseD y.val V) 0 0 x.val) = _
  rw [reverse_table c y.property a]
  simp

theorem separated (sp : Splits q) (m : ℕ) (x : IndexList) :
    ∃ L : Module.End ℂ Label,
      (∀ y : IndexList, ∀ V : fresh m (q m),
        L (reverseD y.val V.val) = if y = x then V.val else 0) ∧
      ∀ n, n ≠ m → ∀ y : IndexList, ∀ V : fresh n (q n), L (reverseD y.val V.val) = 0 := by
  obtain ⟨R,c,f,h⟩ := isolate exampleTr sp m
  obtain ⟨b,r⟩ := retraction
  refine ⟨entry R b x,fun y V => ?_,fun n d y V => entry_zero c (h n d V) _ _ _⟩
  obtain ⟨P,e,g⟩ := f V
  exact entry_at c r e g x y

#print axioms FieldBasis.exampleTr
#print axioms FieldBasis.zero_seed
#print axioms FieldBasis.isolate
#print axioms FieldBasis.IndexList
#print axioms FieldBasis.put_head
#print axioms FieldBasis.minus_D
#print axioms FieldBasis.reverse_level
#print axioms FieldBasis.reverse_table
#print axioms FieldBasis.entry
#print axioms FieldBasis.entry_at
#print axioms FieldBasis.entry_zero
#print axioms FieldBasis.separated

end FieldBasis
end
