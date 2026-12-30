import Paper.Target

/-! Actual Paper.Target finite gauge and antiperiodic shift ingredients.
Unlike the existing U01 translation proof, all types here are the literal
Paper definitions (coarse gluino lattice and doubled fine gauge lattice).
The unit-step spin sign is the actual seam, so no untwisted substitution
of a bare periodic fermion shift occurs. -/
set_option autoImplicit false
noncomputable section
open Paper Matrix MeasureTheory
open scoped BigOperators
namespace Step17Prep.Finite

variable {N : ℕ+}

def siteTranslation (d : Paper.Lattice N) : Paper.Lattice N ≃ Paper.Lattice N where
  toFun x := x+d
  invFun x := x-d
  left_inv := by intro x; exact add_sub_cancel_right x d
  right_inv := by intro x; exact sub_add_cancel x d

@[simp] theorem siteTranslation_apply (d x : Paper.Lattice N) : siteTranslation d x = x+d := rfl

def linkTranslation (d : Paper.Lattice N) : (Paper.Lattice N × Fin 4) ≃ (Paper.Lattice N × Fin 4) :=
  Equiv.prodCongr (siteTranslation d) (Equiv.refl _)

def translateGauge (d : Paper.Lattice N) (U : GaugeField N) : GaugeField N :=
  fun e => U (e.1+d,e.2)

@[simp] theorem translateGauge_apply (d : Paper.Lattice N) (U : GaugeField N) (x : Paper.Lattice N) (i : Fin 4) :
    translateGauge d U (x,i) = U (x+d,i) := rfl

/-- The original periodic product-Haar measure, with every link retained. -/
theorem translateGauge_preserving (d : Paper.Lattice N) :
    MeasurePreserving (translateGauge d) (gaugeMeasure N) (gaugeMeasure N) := by
  classical
  have hp := measurePreserving_piCongrLeft (α := fun _ : Paper.Lattice N × Fin 4 => SU2)
    (fun _ => haar) (linkTranslation d).symm
  convert hp using 1
  · funext U e
    rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
    simp
    rfl
  all_goals rfl

/-- Plaquette action translates with its physical base point and orientations. -/
theorem plaquette_translate (d : Paper.Lattice N) (U : GaugeField N) (x : Paper.Lattice N) (i j : Fin 4) :
    plaquette (translateGauge d U) x i j = plaquette U (x+d) i j := by
  unfold plaquette
  simp only [translateGauge_apply]
  rw [add_right_comm x (unitStep i) d, add_right_comm x (unitStep j) d]

/-- Exact literal Wilson cutoff and action covariance, no regularity assumption. -/
theorem wilsonWeight_translate (d : Paper.Lattice N) (U : GaugeField N) (β : ℝ) (c : SU2 → ℝ) :
    wilsonWeight β c (translateGauge d U) = wilsonWeight β c U := by
  classical
  unfold wilsonWeight
  let e := Equiv.prodCongr (siteTranslation d) (Equiv.refl (Fin 4 × Fin 4))
  let F : Paper.Lattice N × Fin 4 × Fin 4 → ℝ := fun p => if p.2.1 < p.2.2 then
    Real.exp (β/2 * (trace (plaquette U p.1 p.2.1 p.2.2).val).re) * c (plaquette U p.1 p.2.1 p.2.2) else 1
  calc
    _ = ∏ p, F (e p) := by
      apply Finset.prod_congr rfl
      intro p hp
      change _ = if p.2.1 < p.2.2 then
        Real.exp (β/2 * (trace (plaquette U (p.1+d) p.2.1 p.2.2).val).re) * c (plaquette U (p.1+d) p.2.1 p.2.2) else 1
      rw [plaquette_translate]
    _ = ∏ p, F p := Equiv.prod_comp e F
    _ = _ := rfl

/-- The physical doubled-lattice displacement is twice the coarse displacement
(mod 2N), not the same one-site shift on both lattices. -/
def fineDisplacement (d : Paper.Lattice N) : Paper.Lattice (N*2) :=
  fun i => ((2*(d i).val : ℕ) : ZMod (N*2 : ℕ+).val)

/-- The literal Target `fineSite` map intertwines translations. -/
theorem fineSite_translate (x d : Paper.Lattice N) :
    fineSite (x+d) = fineSite x + fineDisplacement d := by
  funext i
  simp only [fineSite, fineDisplacement, Pi.add_apply, ZMod.val_add]
  let M := (N*2 : ℕ+).val
  have hm : M = N.val*2 := rfl
  have h := Nat.mod_add_div ((x i).val + (d i).val) N.val
  have hc := congrArg (fun n : ℕ => (n : ZMod M)) h
  simp only [Nat.cast_add, Nat.cast_mul] at hc ⊢
  have hM : (2:ZMod M) * (N.val:ZMod M) = 0 := by
    rw [mul_comm, ← Nat.cast_ofNat, ← Nat.cast_mul, ← hm]
    simp
  calc
    _ = 2 * ((x i).val + (d i).val : ZMod M) + 1 := by
      linear_combination (2:ZMod M) * hc - ((x i).val + (d i).val) / N.val * hM
    _ = _ := by ring

/-- The exact coarse transport is the product of the same two fine links. -/
theorem fermionLinks_translate (d : Paper.Lattice N) (U : GaugeField (N*2)) :
    fermionLinks (translateGauge (fineDisplacement d) U) = translateGauge d (fermionLinks U) := by
  funext e
  obtain ⟨x,i⟩ := e
  change U (fineSite x + fineDisplacement d,i) * U (fineSite x + unitStep i + fineDisplacement d,i) =
    U (fineSite (x+d),i) * U (fineSite (x+d)+unitStep i,i)
  rw [fineSite_translate]
  rw [add_right_comm (fineSite x) (unitStep i) (fineDisplacement d)]

/-- Literal forward plaquette field strength, retaining its original orientation. -/
theorem fieldStrength_translate (d : Paper.Lattice N) (U : GaugeField (N*2))
    (x : Paper.Lattice N) (ρ σ : Fin 4) (c : Fin 3) :
    fieldStrength (translateGauge (fineDisplacement d) U) x ρ σ c =
      fieldStrength U (x+d) ρ σ c := by
  unfold fieldStrength
  rw [plaquette_translate, ← fineSite_translate]

/-- The actual antiperiodic sign on a directed edge in Paper.hopping. -/
def seam (cut x : Paper.Lattice N) (i : Fin 4) : ℂ := if x i = cut i then -1 else 1

@[simp] theorem seam_sq (cut x : Paper.Lattice N) (i : Fin 4) : seam cut x i * seam cut x i = 1 := by
  unfold seam; split <;> simp
@[simp] theorem seam_star (cut x : Paper.Lattice N) (i : Fin 4) : star (seam cut x i) = seam cut x i := by
  unfold seam; split <;> simp

/-- The sign for a single unit translation along axis μ is the actual
crossed-seam sign, not the plain periodic permutation of gluino sites. -/
theorem seam_unit_covariant (cut x : Paper.Lattice N) (i μ : Fin 4) :
    seam cut (x+unitStep μ) i = seam cut x μ * seam cut (x+unitStep i) μ * seam cut x i := by
  by_cases h : i = μ
  · subst i
    rw [mul_comm (seam cut x μ), mul_assoc, seam_sq, mul_one]
  · have h1 : seam cut (x+unitStep μ) i = seam cut x i := by simp [seam, unitStep, h]
    have h2 : seam cut (x+unitStep i) μ = seam cut x μ := by simp [seam, unitStep, Ne.symm h]
    rw [h1,h2,seam_sq,one_mul]

/-- The spin and colour slots are moved with their site and unchanged internally. -/
def componentTranslation (d : Paper.Lattice N) : Component N ≃ Component N :=
  Equiv.prodCongr (siteTranslation d) (Equiv.refl _)

@[simp] theorem componentTranslation_fst (d : Paper.Lattice N) (p : Component N) :
    (componentTranslation d p).1 = p.1+d := rfl
@[simp] theorem componentTranslation_snd (d : Paper.Lattice N) (p : Component N) :
    (componentTranslation d p).2 = p.2 := rfl

/-- Exact covariance of the *actual* Paper.hopping matrix under a unit shift,
including both crossed seam factors and the original adjoint links. -/
theorem hopping_unit_covariant (cut : Paper.Lattice N) (U : GaugeField N)
    (i μ : Fin 4) (p q : Component N) :
    hopping cut U i (componentTranslation (unitStep μ) p) (componentTranslation (unitStep μ) q) =
      seam cut p.1 μ * seam cut q.1 μ * hopping cut (translateGauge (unitStep μ) U) i p q := by
  change (if p.1 + unitStep μ + unitStep i = q.1 + unitStep μ then
      seam cut (p.1+unitStep μ) i * ((1 : Matrix (Fin 4) (Fin 4) ℂ) p.2.1 q.2.1 *
        adjoint (U (p.1+unitStep μ,i)) p.2.2 q.2.2) else 0) =
      seam cut p.1 μ * seam cut q.1 μ * (if p.1 + unitStep i = q.1 then
        seam cut p.1 i * ((1 : Matrix (Fin 4) (Fin 4) ℂ) p.2.1 q.2.1 *
          adjoint (U (p.1+unitStep μ,i)) p.2.2 q.2.2) else 0)
  have he : p.1 + unitStep μ + unitStep i = q.1 + unitStep μ ↔ p.1+unitStep i=q.1 := by
    rw [add_right_comm p.1 (unitStep μ) (unitStep i), add_right_cancel_iff]
  by_cases h : p.1 + unitStep i = q.1
  · simp only [if_pos (he.mpr h), if_pos h]
    rw [seam_unit_covariant, h]
    ring
  · simp only [if_neg (mt he.mp h), if_neg h, mul_zero]

#print axioms translateGauge_preserving
#print axioms plaquette_translate
#print axioms wilsonWeight_translate
#print axioms fineSite_translate
#print axioms fermionLinks_translate
#print axioms fieldStrength_translate
#print axioms seam_unit_covariant
#print axioms hopping_unit_covariant
end Step17Prep.Finite
