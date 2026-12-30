import Paper.Functional
namespace Paper
open Matrix Complex
noncomputable section
variable {N : ℕ+}

/-- Actual coordinate permutation from physical axes to their images. -/
def permuteSite (e : Equiv.Perm (Fin 4)) (x : Lattice N) : Lattice N :=
  fun i => x (e.symm i)

def permuteSiteEquiv (e : Equiv.Perm (Fin 4)) : Equiv.Perm (Lattice N) where
  toFun := permuteSite e
  invFun := permuteSite e.symm
  left_inv := by intro x; funext i; simp [permuteSite]
  right_inv := by intro x; funext i; simp [permuteSite]

theorem permuteSite_step (e : Equiv.Perm (Fin 4)) (x : Lattice N) (i : Fin 4) :
    permuteSite e (x+unitStep i)=permuteSite e x+unitStep (e i) := by
  funext j
  have h : e.symm j=i ↔ j=e i := by
    constructor
    · intro h; rw [← h,e.apply_symm_apply]
    · intro h; rw [h,e.symm_apply_apply]
  simp [permuteSite,unitStep,Pi.single_apply,h]

def permuteStoredLink (e : Equiv.Perm (Fin 4)) : Equiv.Perm (Lattice N×Fin 4) :=
  Equiv.prodCongr (permuteSiteEquiv e) e

def permuteGauge (e : Equiv.Perm (Fin 4)) (U : GaugeField N) : GaugeField N :=
  fun p => U (permuteSite e p.1,e p.2)

def permuteComponent (e : Equiv.Perm (Fin 4)) : Equiv.Perm (Component N) :=
  Equiv.prodCongr (permuteSiteEquiv e) (Equiv.refl _)

/-- Actual antiperiodic sign is transported along with the cut (constant
center cuts are fixed). No sign from orientation, since axes stay positive. -/
theorem actual_ap_permuted_hop (e : Equiv.Perm (Fin 4)) (cut : Lattice N)
    (U : GaugeField N) (i : Fin 4) (p q : Component N) :
    hopping cut (permuteGauge e U) i p q =
      hopping (permuteSite e cut) U (e i) (permuteComponent e p) (permuteComponent e q) := by
  have he : permuteSite e p.1+unitStep (e i)=permuteSite e q.1 ↔ p.1+unitStep i=q.1 := by
    rw [←permuteSite_step]
    change (permuteSiteEquiv (N:=N) e) (p.1+unitStep i) = (permuteSiteEquiv (N:=N) e) q.1 ↔ _
    exact (permuteSiteEquiv e).injective.eq_iff
  simp [hopping,permuteGauge,permuteComponent,permuteSiteEquiv,he,permuteSite,Prod.map]

theorem permuteSite_constantCut (e : Equiv.Perm (Fin 4)) (d : ZMod N.val) :
    permuteSite e (fun _=>d)=fun _=>d := rfl

/-- Literal fine odd root, including all four +1 offsets. -/
theorem permuteSite_fineSite (e : Equiv.Perm (Fin 4)) (x : Lattice N) :
    permuteSite e (fineSite x)=fineSite (permuteSite e x) := rfl

/-- The positive two-hop product actually used in the author's overlap law. -/
theorem actual_fermionLinks_permutation (e : Equiv.Perm (Fin 4)) (U : GaugeField (N*2)) :
    fermionLinks (permuteGauge e U)=permuteGauge e (fermionLinks U) := by
  funext p
  rcases p with ⟨x,i⟩
  simp [fermionLinks,permuteGauge,permuteSite_step,permuteSite_fineSite]

/-- An oriented face is transported with its actual two axes; if they
reverse their order, the following swap lemma gives the inverse at the same base. -/
theorem actual_plaquette_permutation (e : Equiv.Perm (Fin 4)) (U : GaugeField N)
    (x : Lattice N) (i j : Fin 4) :
    plaquette (permuteGauge e U) x i j=plaquette U (permuteSite e x) (e i) (e j) := by
  simp [plaquette,permuteGauge,permuteSite_step]

theorem actual_plaquette_swap_axes (U : GaugeField N) (x : Lattice N) (i j : Fin 4) :
    plaquette U x j i=(plaquette U x i j)⁻¹ := by
  unfold plaquette
  group

#print axioms permuteSite_step
#print axioms actual_ap_permuted_hop
#print axioms permuteSite_constantCut
#print axioms permuteSite_fineSite
#print axioms actual_fermionLinks_permutation
#print axioms actual_plaquette_permutation
#print axioms actual_plaquette_swap_axes
end
end Paper
