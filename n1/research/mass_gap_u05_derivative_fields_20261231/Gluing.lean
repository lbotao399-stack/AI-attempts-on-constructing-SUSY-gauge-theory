import DerivativeFields.Reflections
import OneChoice.Split
import LatticeMove.Reflected

/-! # One covariant schedule for all levels -/

noncomputable section
namespace DerivativeFields
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000

open Filter Topology Function MeasureTheory GoT LatticeGap
open LatticeDag LatticeDag.FieldNodes LatticeDag.Ordered LatticeDag.OneMap
variable {tr : Trajectory} {R : Renormalization tr} {k n : ℕ} {μ : Fin 4}
variable {G : Points} {o : Ops} {V : Label}
open scoped ContDiff
open LatticeGap.Xi LatticeDag.Xi
variable {f : Fin k → Test} {x : Fin k → E4} {j : Fin k}
variable {P : Programme} {E : Euclid P} {R' : Renormalization P.tr}
variable {s : Selection P.R} {D : Module.End ℂ Label}
open XuGap.ActualFiniteSU2OverlapU01
variable {F : Fam} {i N : ℕ} {γ : List (Fin 4)}
variable {A : Submodule ℂ Fam} {B : ℕ → Submodule ℂ Fam}
open LatticeDag.Symmetry
variable {a b : Fin 4}
open OneChoice
variable {J : ℕ → Renormalization tr} {q : ℕ → Module.End ℂ Label}
variable {M : ℕ → Label →ₗ[ℂ] Fam}

/-! What is needed from one prescription per level, all on the same finite lattices. -/

/-- Stability of an ambient family. The null submodule uses the original field and
every compactly supported separated word of this family. -/
structure Stable (A : Submodule ℂ Fam) : Prop where
  parity : ∀ F ∈ A, fpar F ∈ A
  axes : ∀ a, ∀ F ∈ A, frefl a F ∈ A
  derivatives : ∀ μ, ∀ F ∈ A, vertical μ F ∈ A

theorem Stable.p (h : Stable A) (tr : Trajectory) :
    ∀ F ∈ OneMap.null tr A, fpar F ∈ OneMap.null tr A := null_par h.parity

theorem Stable.r (h : Stable A) (tr : Trajectory) (a : Fin 4) :
    ∀ F ∈ OneMap.null tr A, frefl a F ∈ OneMap.null tr A :=
  null_refl (LatticeMove.reflectedIntegral tr) h.axes a

theorem Stable.d (h : Stable A) (μ : Fin 4) :
    ∀ F ∈ OneMap.null tr A, vertical μ F ∈ OneMap.null tr A :=
  fun _ hF => vertical_null hF (h.derivatives μ _ hF.1)

/-- The older-field comparison has only the direction in `OneMap.exists_covariant`.
The derivative of an entry at level n is represented two levels later. This
quantifies over finite lattice fields and the original null submodule. -/
structure Levels (J : ℕ → Renormalization tr) (A : Submodule ℂ Fam) : Prop extends Stable A where
  fields : ∀ n, ∀ V ∈ Label.dim n, fam (J n) V ∈ A
  parity_mod : ∀ n, ∀ V ∈ Label.dim n,
    fam (J n) (lpar V) - fpar (fam (J n) V) ∈ OneMap.null tr A
  axes_mod : ∀ n a, ∀ V ∈ Label.dim n,
    fam (J n) (lrefl a V) - frefl a (fam (J n) V) ∈ OneMap.null tr A
  older : ∀ n, ∀ V ∈ Label.dim n, ∃ W ∈ Label.dim n,
    fam (J (n+1)) V - fam (J n) W ∈ OneMap.null tr A
  higher : ∀ μ n, ∀ V ∈ Label.dim n, ∃ W ∈ Label.dim (n+2),
    fam (J (n+2)) W - vertical μ (fam (J n) V) ∈ OneMap.null tr A

/-! Choice of exact finite symmetries at each degree. -/

structure Bands (q : ℕ → Module.End ℂ Label) : Prop extends Steps Label.dim q where
  parity : ∀ n V, q n (lpar V) = lpar (q n V)
  axes : ∀ n a V, q n (lrefl a V) = lrefl a (q n V)

theorem bands_exist : ∃ q, Bands q := by
  choose p hp hr hl using exists_proj
  exact ⟨p, ⟨⟨fun _ _ h => dim_mono h, exists_dim, fun n => (hp n).1,
    fun n => (hp n).2⟩, hl, hr⟩⟩

theorem Bands.part_parity (h : Bands q) (n : ℕ) (V : Label) :
    part q n (lpar V) = lpar (part q n V) := by
  cases n <;> simp [part, h.parity]

theorem Bands.part_axes (h : Bands q) (n : ℕ) (a : Fin 4) (V : Label) :
    part q n (lrefl a V) = lrefl a (part q n V) := by
  cases n <;> simp [part, h.axes]

structure Aligned (J : ℕ → Renormalization tr) (A : Submodule ℂ Fam)
    (M : ℕ → Label →ₗ[ℂ] Fam) : Prop where
  ren : ∀ n, IsRen tr (M n)
  agrees : ∀ n, ∀ V ∈ Label.dim n, M n V - fam (J n) V ∈ OneMap.null tr A
  parity : ∀ n V, M n (lpar V) = fpar (M n V)
  axes : ∀ n a V, M n (lrefl a V) = frefl a (M n V)

theorem Levels.aligned (h : Levels J A) : ∃ M, Aligned J A M := by
  choose M hm hr hp using fun n => exists_sym n (J n) (OneMap.null tr A)
    (h.r tr) (h.p tr) (h.axes_mod n) (h.parity_mod n)
  exact ⟨M, fun n => (hm n).1, fun n => (hm n).2, hp, hr⟩

/-! All degrees share one finite renormalization. The level projections never use a vacuum expectation. -/

theorem good_sum {X : Type} (F : X → Fam) (s : Finset X) (h : ∀ x ∈ s, OneMap.Good tr n (F x)) :
    OneMap.Good tr n (∑ x ∈ s, F x) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨fun i N γ => ?_, fun γ l ε hε => ⟨0, fun i N => ?_⟩⟩
    · exact zero_mem _
    simp [coeff]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun x hx =>
      h x (Finset.mem_insert_of_mem hx))

theorem Bands.ren (u : Bands q) (g : Aligned J A M) :
    IsRen tr (u.toSteps.glue M) := by
  intro n V hn
  rw [u.toSteps.glue_eq M hn]
  apply good_sum
  intro k hk
  exact g.ren k n _ (dim_mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    (u.toSteps.part_mem k V))

theorem Bands.covariant (u : Bands q) (g : Aligned J A M)
    (e : fam R = u.toSteps.glue M) : Covariant R := by
  constructor
  · intro a V
    obtain ⟨n, hn⟩ := exists_dim V
    rw [e, u.toSteps.glue_eq M hn, u.toSteps.glue_eq M (lrefl_dim a hn), map_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [u.part_axes, g.axes]
  intro V
  obtain ⟨n, hn⟩ := exists_dim V
  rw [e, u.toSteps.glue_eq M hn, u.toSteps.glue_eq M (lpar_dim hn), map_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [u.part_parity, g.parity]

theorem Bands.inside (u : Bands q) (h : Levels J A) (g : Aligned J A M)
    (e : fam R = u.toSteps.glue M) (V : Label) : fam R V ∈ A := by
  obtain ⟨n, hn⟩ := exists_dim V
  rw [e, u.toSteps.glue_eq M hn]
  apply A.sum_mem
  intro k _
  have hk := u.toSteps.part_mem k V
  simpa using add_mem (g.agrees k _ hk).1 (h.fields k _ hk)

/-! The lower comparison in one direction suffices even without commuting projections. -/

def seen (R : Renormalization tr) (A : Submodule ℂ Fam) (n : ℕ) :=
  (Label.dim n).map (fam R) ⊔ OneMap.null tr A

theorem seen_mono (R : Renormalization tr) (A : Submodule ℂ Fam) : Monotone (seen R A) :=
  fun _ _ he => sup_le_sup_right (Submodule.map_mono (dim_mono he)) _

theorem seen_label (R : Renormalization tr) (A : Submodule ℂ Fam) (h : V ∈ Label.dim n) :
    fam R V ∈ seen R A n := Submodule.mem_sup_left ⟨V,h,rfl⟩

theorem seen_mod {X Y : Fam} (e : X - Y ∈ OneMap.null tr A) (a : X ∈ seen R A n) :
    Y ∈ seen R A n := by
  have m : X - Y ∈ seen R A n := Submodule.mem_sup_right e
  simpa using sub_mem a m

/-- The glued value of V subtracts the old part at the new scale. Every
lower term lies in the old range plus nulls by induction. -/
theorem Bands.covers (u : Bands q) (h : Levels J A) (g : Aligned J A M)
    (e : fam R = u.toSteps.glue M) (n : ℕ) :
    ∀ V ∈ Label.dim n, M n V ∈ seen R A n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V hV
    have hv := seen_label R A hV
    rw [e, u.toSteps.glue_eq M hV, Finset.sum_range_succ] at hv
    have rest : ∑ k ∈ Finset.range n, M k (part q k V) ∈ seen R A n := by
      apply Submodule.sum_mem
      intro k hk
      have l := Finset.mem_range.mp hk
      exact seen_mono R A l.le (ih k l _ (u.toSteps.part_mem k V))
    have top := sub_mem hv rest
    rw [add_sub_cancel_left] at top
    cases n with
    | zero =>
      simpa only [part, u.toSteps.id _ _ hV] using top
    | succ n =>
      have hq := u.toSteps.mem n V
      obtain ⟨W, hw, hz⟩ := h.older n _ hq
      have t := seen_mod (g.agrees n _ hw) (ih n n.lt_succ_self _ hw)
      have a := seen_mono R A n.le_succ t
      have b := seen_mod (show fam (J n) W - fam (J (n+1)) (q n V) ∈ _ by
        rw [← neg_sub]; exact neg_mem hz) a
      have c : M (n + 1) (q n V) - fam (J (n+1)) (q n V) ∈ seen R A (n+1) :=
        Submodule.mem_sup_right (g.agrees _ _ (dim_mono n.le_succ hq))
      rw [part, LinearMap.sub_apply, u.toSteps.id _ _ hV, map_sub] at top
      simpa using add_mem top (show M (n+1) (q n V) ∈ seen R A (n+1) by
        simpa using add_mem c b)

/-! The single finite prescription retains every stage and the derivative profile of every label. -/

theorem Bands.original (u : Bands q) (h : Levels J A) (g : Aligned J A M)
    (e : fam R = u.toSteps.glue M) (n : ℕ) (V : Label) (hV : V ∈ Label.dim n) :
    fam (J n) V ∈ seen R A n :=
  seen_mod (g.agrees n V hV) (u.covers h g e n V hV)

theorem Bands.next (u : Bands q) (h : Levels J A) (g : Aligned J A M)
    (e : fam R = u.toSteps.glue M) (μ : Fin 4) (n : ℕ) (V : Label) (hV : V ∈ Label.dim n) :
    vertical μ (M n V) ∈ seen R A (n+2) := by
  obtain ⟨W, hw, hz⟩ := h.higher μ n V hV
  have t := seen_mod hz (u.original h g e _ W hw)
  have b := h.d μ _ (g.agrees n V hV)
  rw [map_sub] at b
  have r : vertical μ (M n V) - vertical μ (fam (J n) V) ∈ seen R A (n+2) :=
    Submodule.mem_sup_right b
  simpa using add_mem r t

theorem Bands.tower (u : Bands q) (h : Levels J A) (g : Aligned J A M)
    (e : fam R = u.toSteps.glue M) : Tower R A (seen R A) := by
  refine ⟨fun n => ?_, fun _ _ hv => seen_label R A hv, ?_, fun _ => le_rfl⟩
  · apply sup_le _ (show OneMap.null tr A ≤ A from fun _ hx => hx.1)
    rintro _ ⟨V, -, rfl⟩
    exact u.inside h g e V
  intro μ n F hF
  obtain ⟨_, ⟨V, hV, rfl⟩, z, hz, rfl⟩ := Submodule.mem_sup.mp hF
  rw [map_add]
  refine add_mem ?_ (Submodule.mem_sup_right (h.d μ _ hz))
  rw [e, u.toSteps.glue_eq M hV, map_sum]
  apply Submodule.sum_mem
  intro k hk
  exact seen_mono R A (Nat.add_le_add_right (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) 2)
    (u.next h g e μ k _ (u.toSteps.part_mem k V))

/-! A single covariant prescription with four signed derivative lifts. -/

structure Coherent (J : ℕ → Renormalization tr) (A : Submodule ℂ Fam)
    (R : Renormalization tr) : Prop where
  cov : Covariant R
  includes_levels : ∀ n, ∀ V ∈ Label.dim n, fam (J n) V ∈ seen R A n
  covers : Tower R A (seen R A)

theorem Levels.choose (h : Levels J A) : ∃ R, Coherent J A R := by
  obtain ⟨q,u⟩ := bands_exist
  obtain ⟨M,g⟩ := h.aligned
  obtain ⟨R,e⟩ := (u.ren g).exists_ren
  exact ⟨R, u.covariant g e, u.original h g e, u.tower h g e⟩

theorem Levels.operators (h : Levels J A) (c : Coherent J A R) :
    ∃ D : Fin 4 → Module.End ℂ Label,
      (∀ μ, Raises (D μ)) ∧ (∀ μ, Tied R A μ (D μ)) ∧ (∀ μ, Axial μ (D μ)) := by
  have aux (μ : Fin 4) : ∃ D, (Raises D ∧ Tied R A μ D) ∧ Axial μ D := by
    obtain ⟨L, hd, ht⟩ := c.covers.lift μ
    exact average hd ht c.cov (h.p tr) (h.r tr)
  choose D hd ha using aux
  exact ⟨D, fun μ => (hd μ).1, fun μ => (hd μ).2, ha⟩

/-- The choice is prior to any selection, ordered prescription, or point kernel. -/
theorem build_schedule (h : Levels J A) :
    ∃ R : Renormalization tr, ∃ D : Fin 4 → Module.End ℂ Label, Coherent J A R ∧
      (∀ μ, Raises (D μ)) ∧ (∀ μ, Tied R A μ (D μ)) ∧ (∀ μ, Axial μ (D μ)) := by
  obtain ⟨R,c⟩ := h.choose
  obtain ⟨D, hd, ht, ha⟩ := h.operators c
  exact ⟨R, D, c, hd, ht, ha⟩

#print axioms DerivativeFields.Stable
#print axioms DerivativeFields.Stable.p
#print axioms DerivativeFields.Stable.r
#print axioms DerivativeFields.Stable.d
#print axioms DerivativeFields.Levels
#print axioms DerivativeFields.Bands
#print axioms DerivativeFields.bands_exist
#print axioms DerivativeFields.Bands.part_parity
#print axioms DerivativeFields.Bands.part_axes
#print axioms DerivativeFields.Aligned
#print axioms DerivativeFields.Levels.aligned
#print axioms DerivativeFields.good_sum
#print axioms DerivativeFields.Bands.ren
#print axioms DerivativeFields.Bands.covariant
#print axioms DerivativeFields.Bands.inside
#print axioms DerivativeFields.seen
#print axioms DerivativeFields.seen_mono
#print axioms DerivativeFields.seen_label
#print axioms DerivativeFields.seen_mod
#print axioms DerivativeFields.Bands.covers
#print axioms DerivativeFields.Bands.original
#print axioms DerivativeFields.Bands.next
#print axioms DerivativeFields.Bands.tower
#print axioms DerivativeFields.Coherent
#print axioms DerivativeFields.Levels.choose
#print axioms DerivativeFields.Levels.operators
#print axioms DerivativeFields.build_schedule

end DerivativeFields
end
