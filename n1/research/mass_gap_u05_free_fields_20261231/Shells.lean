import FieldBasis.Spectators

/-! # Marked-spectator and empty-shell tests -/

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

/-! Ward identities on independent inputs suffice for a commuting operator -/

open LatticeGap.Xi (tests Word SepA partialT)
open LatticeDag.Xi LatticeDag.Ordered LatticeDag.FieldNodes
variable {P₀ : Programme} {A : Renormalization P₀.tr} {s : Selection P₀.R}
variable {C : Fin 4 → Label} {δ : Module.End ℂ Label}
variable {f g h : Test} {l u w : Word Label} {z : ℂ}


def fits (q : ℕ → Module.End ℂ Label) (A : Renormalization P₀.tr)
    (C : Fin 4 → Label) (V W : Label) : Prop :=
  ∀ s g, ∃ z, readingOn q A s C V W g z

theorem restricted (v : FluxIsVariation P₀ A C δ) (q : ℕ → Module.End ℂ Label)
    (V : Label) : fits q A C V (δ V) := by
  intro s g
  obtain ⟨z,p⟩ := v s V g
  exact ⟨z,fun h w _ => p h w⟩

theorem ward_of_core (sp : Splits q) (a : Compatible A) (d : Intertwines δ)
    (p : ∀ n j, fits q A C (origin q n j) (δ (origin q n j))) :
    FluxIsVariation P₀ A C δ := by
  intro s
  let Q (V : Label) := ∀ g, ∃ z, reading A s C V (δ V) g z
  suffices ∀ V, Q V from this
  refine elementary_induction sp (Q := Q) ?_ ?_ ?_ ?_ ?_
  · rintro _ ⟨n,j,rfl⟩ g
    obtain ⟨z,t⟩ := p n j s g
    exact ⟨z,(reading_iff sp a).mpr t⟩
  · intro g
    rw [map_zero]
    exact ⟨0,reading.zero _ _ _ _⟩
  · intro V W h k g
    obtain ⟨z,v⟩ := h g
    obtain ⟨r,w⟩ := k g
    rw [map_add]
    exact ⟨_,v.add w⟩
  · intro c V h g
    obtain ⟨z,v⟩ := h g
    rw [map_smul]
    exact ⟨_,v.mul c⟩
  intro μ V h g
  obtain ⟨z,v⟩ := h (dt μ g)
  rw [d]
  exact ⟨_,v.der a⟩

theorem core_iff (sp : Splits q) (a : Compatible A) (d : Intertwines δ) :
    FluxIsVariation P₀ A C δ ↔ ∀ n j, fits q A C (origin q n j) (δ (origin q n j)) :=
  ⟨fun h _ _ => restricted h q _,ward_of_core sp a d⟩

/-! Three measured differences on one shell -/

open LatticeGap.Xi (tests Word SepA partialT)
open LatticeDag.Xi LatticeDag.Ordered LatticeDag.FieldNodes
variable {P₀ : Programme} {A : Renormalization P₀.tr} {s : Selection P₀.R}
variable {C : Fin 4 → Label} {δ : Module.End ℂ Label}
variable {f g h : Test} {l u w : Word Label} {z : ℂ}

open Module
variable {d : ℕ} {U : Selection P₀.R → Test → ℂ}


/-- One local measurement, with a second cutoff function for the empty reading. -/
structure Shell (P : Programme) (q : ℕ → Module.End ℂ Label) where
  sel : Selection P.R
  test : Test
  mask : Test
  check : Test
  rest : Word Label
  basic : reduced q rest
  valid : Plateau test mask (tests rest)
  other : Plateau test check []

def baseline (A : Renormalization P₀.tr) (s : Selection P₀.R) (C : Fin 4 → Label)
    (V : Label) (g h : Test) (z : ℂ) : Prop :=
  Tiny fun i N => flux A s C V g h [] i N - z

def anchor (A : Renormalization P₀.tr) (s : Selection P₀.R) (C : Fin 4 → Label)
    (V : Label) (g : Test) (z : ℂ) : Prop :=
  ∀ h, Plateau g h [] → baseline A s C V g h z

def matched (A : Renormalization P₀.tr) (C : Fin 4 → Label) (V W : Label)
    (p : Shell P₀ q) : Prop :=
  ∃ z, baseline A p.sel C V p.test p.mask z ∧ baseline A p.sel C V p.test p.check z ∧
    Tiny fun i N => residual A p.sel C V W p.test p.mask z i N p.rest

def localTests (q : ℕ → Module.End ℂ Label) (A : Renormalization P₀.tr)
    (C : Fin 4 → Label) (V : Label) (d : ℕ) : Prop :=
  ∀ m ≤ finrank ℂ (Label.dim d) + 1, ∀ u : Fin m → Shell P₀ q,
    ∃ W : Label.dim d, ∀ j, matched A C V W.val (u j)

theorem fits.matched (a : fits q A C V W) (p : Shell P₀ q) :
    matched A C V W p := by
  obtain ⟨z,r⟩ := a p.sel p.test
  have k (f : Test) (e : Plateau p.test f []) : baseline A p.sel C V p.test f z := by
    refine (r f [] (by simp [reduced]) e).congr fun i N => ?_
    rw [residual,corrAO_nil (P := P₀),corrAO_single (P := P₀),mul_one,zero_add]
  exact ⟨z,k _ p.valid.nil,k _ p.other,r _ _ p.basic p.valid⟩

theorem localTests.once (a : localTests q A C V d) (p : Shell P₀ q) :
    ∃ W : Label.dim d, matched A C V W.val p := by
  obtain ⟨W,h⟩ := a 1 (by omega) (fun _ => p)
  exact ⟨W,h 0⟩

/-! The scalar in the Ward identity is already fixed by singleton measurements -/

open LatticeGap.Xi (tests Word SepA partialT)
open LatticeDag.Xi LatticeDag.Ordered LatticeDag.FieldNodes
variable {P₀ : Programme} {A : Renormalization P₀.tr} {s : Selection P₀.R}
variable {C : Fin 4 → Label} {δ : Module.End ℂ Label}
variable {f g h : Test} {l u w : Word Label} {z : ℂ}

open Module
variable {d : ℕ} {U : Selection P₀.R → Test → ℂ}


theorem baseline.agree {r : ℂ} (a : baseline A s C V g h z)
    (b : baseline A s C V g h r) : z = r :=
  empty_unique (F := fun i N => flux A s C V g h [] i N) a b

theorem localTests.anchor (a : localTests q A C V d) (s : Selection P₀.R) (g : Test) :
    ∃ z, FieldBasis.anchor A s C V g z := by
  by_cases e : ∃ h, Plateau g h []
  · obtain ⟨h,p⟩ := e
    have k (t : Test) (u : Plateau g t []) : ∃ z,
        baseline A s C V g h z ∧ baseline A s C V g t z := by
      let b : Shell P₀ q := ⟨s,g,h,t,[],by simp [reduced],p,u⟩
      obtain ⟨_,z,x,y,_⟩ := a.once b
      exact ⟨z,x,y⟩
    obtain ⟨z,x,_⟩ := k h p
    refine ⟨z,fun t u => ?_⟩
    obtain ⟨r,y,g⟩ := k t u
    rwa [x.agree y]
  exact ⟨0,fun t p => (e ⟨t,p⟩).elim⟩

def anchored (A : Renormalization P₀.tr) (C : Fin 4 → Label) (V : Label)
    (U : Selection P₀.R → Test → ℂ) : Prop :=
  ∀ s g, anchor A s C V g (U s g)

theorem localTests.anchored (a : localTests q A C V d) :
    ∃ U, FieldBasis.anchored A C V U := by
  choose U e using a.anchor
  exact ⟨U,e⟩

theorem matched_iff (a : anchored A C V U) (p : Shell P₀ q) :
    matched A C V W p ↔
    Tiny fun i N => residual A p.sel C V W p.test p.mask (U p.sel p.test) i N p.rest := by
  constructor
  · rintro ⟨z,b,_,r⟩
    rwa [← b.agree (a _ _ _ p.valid.nil)]
  exact fun t => ⟨_,a _ _ _ p.valid.nil,a _ _ _ p.other,t⟩

theorem fits_iff (a : anchored A C V U) :
    fits q A C V W ↔ ∀ p : Shell P₀ q, matched A C V W p := by
  refine ⟨fun e => e.matched,fun e s g => ⟨U s g,fun h w b t => ?_⟩⟩
  exact (matched_iff a ⟨s,g,h,h,w,b,t,t.nil⟩).mp (e _)

#print axioms FieldBasis.fits
#print axioms FieldBasis.restricted
#print axioms FieldBasis.ward_of_core
#print axioms FieldBasis.core_iff
#print axioms FieldBasis.Shell
#print axioms FieldBasis.baseline
#print axioms FieldBasis.anchor
#print axioms FieldBasis.matched
#print axioms FieldBasis.localTests
#print axioms FieldBasis.fits.matched
#print axioms FieldBasis.localTests.once
#print axioms FieldBasis.baseline.agree
#print axioms FieldBasis.localTests.anchor
#print axioms FieldBasis.anchored
#print axioms FieldBasis.localTests.anchored
#print axioms FieldBasis.matched_iff
#print axioms FieldBasis.fits_iff

end FieldBasis
end
