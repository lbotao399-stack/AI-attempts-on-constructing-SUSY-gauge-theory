import HistoryReadout

noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators ComplexConjugate
open MeasureTheory Filter Topology Module Submodule
open Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Config Op)
open XuGap.ActualNativeStationaryRows (RowTerm)
open XuGap.ActualNativePhysicalSignMatrix (FullIndex)
open XuGap.ActualNativeStationaryGraph (stationaryWeight)
open XuGap.ActualNativePhysicalSignDefect (nativeRate)
open XuGap.ActualMagneticGraphProjector (graphC)
open XuGap.ActualStationaryHistoryProvider948 (OriginalHistory)
open XuGap.ActualStationaryCountableNative948 (NativeRows)
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 5000
open XuGap.ActualNativeTorusWeight (Site torusShift torusShift_onto torusShift_add torusShift_zero)
open XuGap.ActualNativeHaarWeights (Index)
open XuGap.ActualMagneticSignedPaths (Step stepVector opposite)
open XuGap.ActualMagneticPathTransport (displacement)
open XuGap.ActualNativeTorusWeight (indexNatLength indexNatLength_cast)
open XuGap.ActualStationaryAxialChain948 (Corner Chain edge path)
open XuGap.ActualStationaryAxialChain948 (path_append edge_reverse same_endpoint_corners reachable)
open XuGap.NativeStationaryInheritanceWeight947

/-!
## Reattach a plaquette or period loop at the output root
-/
section
variable {n : ℕ} [NeZero n] {s : Selection} {A : Config n} {a M : ℝ}
variable {Λ Hist : Type*} {r : OriginalHistory Hist} {w : Hist}

variable {L m k : ℕ} [NeZero m]

variable {u x y : Site n} {z : Index}

variable {p : List Step}
variable {B : LinkValues n} {j : Fin 3}

variable {c R : ℝ}

variable {Q : Type} [Fintype Q] {D : ℝ}

def LoopSlot.atRoot (u : Site n) (p : LoopSlot n) :=
  let base := (neutralSite n).symm u
  let path := axialRoute u p.site
  match p with
  | .localSquare _ _ i j ne l => LoopSlot.localSquare base path i j ne l
  | .winding _ _ s l => LoopSlot.winding base path s l

theorem route_site (u x : Site n) :
    neutralSite n (endSite (axialRoute u x) ((neutralSite n).symm u)) = x := by
  have h := lifted_path u 0 (axialRoute u x)
  rw [lifted_zero,zero_add,route_disp] at h
  exact h

theorem LoopSlot.reroot (p : LoopSlot n) (u : Site n) :
    (p.atRoot u).site = p.site ∧ (p.atRoot u).long = p.long := by
  cases p <;> simp only [atRoot,site,route_site,long,and_self]

theorem LoopSlot.reread (p : LoopSlot n) (u : Site n) (B : LinkValues n) :
    (p.atRoot u).principal B = p.principal B := by
  cases p <;> simp only [atRoot,principal,site,route_site]

omit [NeZero n] in
theorem path_linear (f : Q → LinkValues n) (a : Q → ℂ) (j : Fin 3) (u : Site n) (p : List Step) :
    formPath (fun x i l => ∑ q, f q x i l * a q) j u p =
      ∑ q, formPath (f q) j u p * a q := by
  induction p generalizing u with
  | nil => simp [formPath]
  | cons s p g =>
    simp only [formPath,g,add_mul,Finset.sum_add_distrib,signedForm]
    split <;> simp [*,Finset.sum_neg_distrib]

omit [NeZero n] in
theorem path_value_le (B : LinkValues n)
    (b : ∀ x i j, ‖B x i j‖ ≤ D) (j : Fin 3) (u : Site n) (p : List Step) :
    ‖formPath B j u p‖ ≤ p.length*D := by
  induction p generalizing u with
  | nil => simp [formPath]
  | cons s p g =>
    rw [formPath,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm _ D]
    apply (norm_add_le _ _).trans
    apply add_le_add _ (g _)
    unfold signedForm
    split
    · apply b
    rw [norm_neg]
    apply b
end

/-!
## Exact coarse decomposition of a fine-period derivative
-/
section
variable {n : ℕ} [NeZero n] {s : Selection} {A : Config n} {a M : ℝ}
variable {Λ Hist : Type*} {r : OriginalHistory Hist} {w : Hist}

variable {L m k : ℕ} [NeZero m]

variable {u x y : Site n} {z : Index}

variable {p : List Step}
variable {B : LinkValues n} {j : Fin 3}

variable {c R : ℝ}

variable {Q : Type} [Fintype Q] {D : ℝ}

variable {E : historyLink n → LinkValues m}

def applyLinks (E : historyLink n → LinkValues m) (B : LinkValues n) : LinkValues m :=
  fun x i j => ∑ y, E y x i j * B y.1 y.2.1 y.2.2

abbrev periodChoices (n : ℕ) := historyLink n × historyLabel n

def periodCoeff (E : historyLink n → LinkValues m) (p : LoopSlot m) (u : Site n)
    (q : periodChoices n) :=
  p.principal (E q.1) * (axialColumn u q.1 q.2).1

def periodOutput (i : FullIndex n) (u : Site n) (q : periodChoices n) :=
  (axialColumn u q.1 q.2).2.atRoot i.1

theorem wind_apply (p : LoopSlot m) (h : p.long = true) (u : Site n) (i : FullIndex n)
    (E : historyLink n → LinkValues m) (B : LinkValues n) :
    ∑ q, periodCoeff E p u q * (periodOutput i u q).principal B =
      p.principal (applyLinks E (axialForm u B)) := by
  rw [Fintype.sum_prod_type]
  simp only [periodCoeff,periodOutput,LoopSlot.reread,mul_assoc,←Finset.mul_sum,axial_eval]
  cases p with
  | localSquare => cases h
  | winding x r s j =>
    simp only [LoopSlot.principal,applyLinks]
    exact (path_linear E (fun y => axialForm u B y.1 y.2.1 y.2.2) j _ _).symm

omit [NeZero n] in
theorem wind_row (b : ∀ y x i j, ‖E y x i j‖ ≤ D)
    (p : LoopSlot m) (h : p.long = true) (y : historyLink n) :
    ‖p.principal (E y)‖ ≤ m*D := by
  cases p with
  | localSquare => cases h
  | winding x r s j =>
    rw [LoopSlot.principal]
    exact (path_value_le _ (b y) j _ _).trans_eq (by rw [List.length_replicate])
end

/-!
## The complete seventh-power period bound from individual fine-link derivatives
-/
section
variable {n : ℕ} [NeZero n] {s : Selection} {A : Config n} {a M : ℝ}
variable {Λ Hist : Type*} {r : OriginalHistory Hist} {w : Hist}

variable {L m k : ℕ} [NeZero m]

variable {u x y : Site n} {z : Index}

variable {p : List Step}
variable {B : LinkValues n} {j : Fin 3}

variable {c R : ℝ}

variable {Q : Type} [Fintype Q] {D : ℝ}

variable {E : historyLink n → LinkValues m}

def periodPrice (L : ℕ) (D : ℝ) := 1632*L*D

theorem number_links (n : ℕ) [NeZero n] : Fintype.card (historyLink n) = n^4*12 := by
  simp [historyLink,Site,Fintype.card_fun,ZMod.card]

theorem wind_cost (e : m = L*n) (hD : 0 ≤ D) (b : ∀ y x i j, ‖E y x i j‖ ≤ D)
    (p : LoopSlot m) (h : p.long = true) (u : Site n) :
    ∑ q, ‖periodCoeff E p u q‖ ≤ periodPrice L D * (1+(n:ℝ))^7 := by
  rw [Fintype.sum_prod_type]
  have z (y : historyLink n) :
      ∑ q, ‖periodCoeff E p u (y,q)‖ ≤ m*D*(136*(1+(n:ℝ))^2) := by
    simp only [periodCoeff,norm_mul,←Finset.mul_sum]
    exact mul_le_mul (wind_row b p h y) ((axial_norm u y).trans
      (by have := box_side u y.1; gcongr)) (by positivity) (by positivity)
  apply (Finset.sum_le_sum fun y _ => z y).trans
  rw [Finset.sum_const,Finset.card_univ,number_links,nsmul_eq_mul,e]
  push_cast
  apply le_trans (b:=((1+(n:ℝ))^4*12) * (L*(1+(n:ℝ))*D*(136*(1+(n:ℝ))^2)))
  · have q : (n:ℝ) ≤ 1+(n:ℝ) := by simp
    gcongr
  exact le_of_eq (by unfold periodPrice; ring)
end

/-!
## Gradient cancellation for a full period in the reflected frame
-/
section
variable {n : ℕ} [NeZero n] {s : Selection} {A : Config n} {a M : ℝ}
variable {Λ Hist : Type*} {r : OriginalHistory Hist} {w : Hist}

variable {L m k : ℕ} [NeZero m]

variable {u x y : Site n} {z : Index}

variable {p : List Step}
variable {B : LinkValues n} {j : Fin 3}

variable {c R : ℝ}

variable {Q : Type} [Fintype Q] {D : ℝ}

variable {E : historyLink n → LinkValues m}

omit [NeZero n] in
theorem position_back (x : Site n) (i : Fin 4) :
    positionStep (positionStep x (i,false)) (i,true) = x := by
  rw [positionStep,positionStep,torusShift_add,←wind_step,←wind_step,←wind_plus]
  have h := XuGap.ActualMagneticSignedPaths.stepVector_opposite (i,false)
  change stepVector (i,false)+stepVector (i,true) = 0 at h
  rw [h]
  exact lifted_zero x

omit [NeZero n] in
theorem signed_gauge (φ : Site n → Fin 3 → ℂ) (B : LinkValues n) (j : Fin 3) (u : Site n)
    (s : Step) :
    signedForm (linkGauge B φ) j u s =
      signedForm B j u s + φ u j - φ (positionStep u s) j := by
  rcases s with ⟨i,_|_⟩
  · simp [signedForm,linkGauge,position_back]
    abel
  rfl

omit [NeZero n] in
theorem path_gauge (φ : Site n → Fin 3 → ℂ) (B : LinkValues n) (j : Fin 3)
    (u : Site n) (z : Index) (p : List Step) :
    formPath (linkGauge B φ) j (liftedSite u z) p =
      formPath B j (liftedSite u z) p + φ (liftedSite u z) j -
        φ (liftedSite u (z+displacement stepVector p)) j := by
  induction p generalizing z with
  | nil => simp [formPath,displacement]
  | cons s p h =>
    rw [formPath,formPath,signed_gauge,positionStep,←lifted_step,h,
      show displacement stepVector (s::p) = stepVector s + displacement stepVector p by
        simp [displacement],←add_assoc z]
    abel

omit [NeZero n] in
theorem period_gauge (φ : Site n → Fin 3 → ℂ) (B : LinkValues n) (j : Fin 3)
    (u : Site n) (s : Step) :
    formPath (linkGauge B φ) j u (List.replicate n s) =
      formPath B j u (List.replicate n s) := by
  have e := path_gauge φ B j u 0 (List.replicate n s)
  rw [show displacement stepVector (List.replicate n s) = n • stepVector s by
    simp [displacement],lifted_deck,lifted_zero,add_sub_cancel_right] at e
  exact e
end

/-!
## The coarse gauge used for a winding row cancels out of its fine response
-/
section
variable {n : ℕ} [NeZero n] {s : Selection} {A : Config n} {a M : ℝ}
variable {Λ Hist : Type*} {r : OriginalHistory Hist} {w : Hist}

variable {L m k : ℕ} [NeZero m]

variable {u x y : Site n} {z : Index}

variable {p : List Step}
variable {B : LinkValues n} {j : Fin 3}

variable {c R : ℝ}

variable {Q : Type} [Fintype Q] {D : ℝ}

variable {E : historyLink n → LinkValues m}

omit [NeZero n] in
theorem square_gauge (φ : Site n → Fin 3 → ℂ) (B : LinkValues n) (j : Fin 3)
    (u : Site n) (i k : Fin 4) :
    formSquare (linkGauge B φ) j u i k = formSquare B j u i k := by
  have t : positionStep (positionStep u (i,true)) (k,true) =
      positionStep (positionStep u (k,true)) (i,true) := by
    simp only [positionStep,torusShift_add,add_comm]
  simp only [formSquare,linkGauge,t]
  abel

theorem LoopSlot.gradient (φ : Site n → Fin 3 → ℂ) (B : LinkValues n) (p : LoopSlot n) :
    p.principal (linkGauge B φ) = p.principal B := by
  cases p <;> simp only [principal,period_gauge,square_gauge]

def linkCovariant (E : historyLink n → LinkValues m) :=
  ∀ B φ, ∃ ψ, applyLinks E (linkGauge B φ) = linkGauge (applyLinks E B) ψ

theorem winding_response (g : linkCovariant E) (p : LoopSlot m) (h : p.long = true)
    (u : Site n) (i : FullIndex n) (B : LinkValues n) :
    ∑ q, periodCoeff E p u q * (periodOutput i u q).principal B =
      p.principal (applyLinks E B) := by
  obtain ⟨ψ,v⟩ := g B (gaugePotential B u)
  rw [wind_apply p h,show axialForm u B = linkGauge B (gaugePotential B u) from rfl,
    v,LoopSlot.gradient]
end

/-!
## Adjoin the actual period choices to the ordinary curl labels
-/
section
variable {n : ℕ} [NeZero n] {s : Selection} {A : Config n} {a M : ℝ}
variable {Λ Hist : Type*} {r : OriginalHistory Hist} {w : Hist}

variable {L m k : ℕ} [NeZero m]

variable {u x y : Site n} {z : Index}

variable {p : List Step}
variable {B : LinkValues n} {j : Fin 3}

variable {c R : ℝ}

variable {Q : Type} [Fintype Q] {D : ℝ}

variable {E : historyLink n → LinkValues m}

variable (d : BlockRows m n k Q)

abbrev expandedChoices (n : ℕ) (Q : Type) := Q ⊕ periodChoices n

abbrev colorRestore (m n k : ℕ) (Q : Type) :=
  FullIndex n → FullIndex n → FullIndex m → FullIndex m → OrderedRow m k →
    (Fin k → Q) → List (ColorEntry n)

def BlockRows.complete (L : ℕ) (E : historyLink n → LinkValues m)
    (f : colorRestore m n k (expandedChoices n Q)) : BlockRows m n k (expandedChoices n Q) where
  shift := d.shift
  Ep := d.Ep
  Eh := d.Eh
  Ψ p := Sum.elim (fun q => if p.long then 0 else d.Ψ p q)
    (fun q => if p.long then periodCoeff E p (blockParent L n d.shift p.site) q else 0)
  output i p := Sum.elim (d.output i p) (periodOutput i (blockParent L n d.shift p.site))
  localize := by
    intro i p q e b
    cases q with
    | inl q => exact d.localize i p q e (by simpa [e] using b)
    | inr q => simp [e] at b
  restore := f

def BlockRows.resolves (E : historyLink n → LinkValues m) :=
  ∀ i p B, ∑ q, d.Ψ p q * (d.output i p q).principal B = p.principal (applyLinks E B)

theorem BlockRows.all_resolved (g : linkCovariant E)
    (ordinary : ∀ i p B, p.long = false →
      ∑ q, d.Ψ p q * (d.output i p q).principal B = p.principal (applyLinks E B))
    (L : ℕ) (f : colorRestore m n k (expandedChoices n Q)) :
    (d.complete L E f).resolves E := by
  intro i p B
  rw [Fintype.sum_sum_type]
  cases h : p.long with
  | false => simpa [complete,h] using ordinary i p B h
  | true => simpa [complete,h] using winding_response g p h (blockParent L n d.shift p.site) i B
end

/-!
## Eliminate the winding hypothesis from the primitive transfer
-/
section
variable {n : ℕ} [NeZero n] {s : Selection} {A : Config n} {a M : ℝ}
variable {Λ Hist : Type*} {r : OriginalHistory Hist} {w : Hist}

variable {L m k : ℕ} [NeZero m]

variable {u x y : Site n} {z : Index}

variable {p : List Step}
variable {B : LinkValues n} {j : Fin 3}

variable {c R : ℝ}

variable {Q : Type} [Fintype Q] {D : ℝ}

variable {E : historyLink n → LinkValues m}

variable (d : BlockRows m n k Q)

theorem BlockRows.complete_inputs (f : colorRestore m n k (expandedChoices n Q))
    {l : 0 < L} (h : m = L*n) {B C : ℝ}
    (hp : EndEnvelope l d.shift d.Ep c B) (hh : EndEnvelope l d.shift d.Eh c B)
    (q : d.expCurls L c C) (hD : 0 ≤ D) (b : ∀ y x i j, ‖E y x i j‖ ≤ D) :
    BlockInputs l (d.complete L E f) c B C (periodPrice L D) := by
  refine ⟨h,hp,hh,?_,?_⟩
  · intro i p z
    rw [Fintype.sum_sum_type]
    simpa [complete,z,disp] using q i p z
  intro p z
  rw [Fintype.sum_sum_type]
  simpa [complete,z] using wind_cost h hD b p z (blockParent L n d.shift p.site)

theorem BlockRows.unwound (f : colorRestore m n k (expandedChoices n Q))
    {l : 0 < L} (h : m = L*n) {B C : ℝ}
    (hp : EndEnvelope l d.shift d.Ep c B) (hh : EndEnvelope l d.shift d.Eh c B)
    (q : d.expCurls L c C) (hD : 0 ≤ D) (b : ∀ y x i j, ‖E y x i j‖ ≤ D)
    (w : 3 < L) (v : k ≤ 2) (hc : 0 < c) (ha : 0 < a) (r : a ≤ c)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (z : readyBlock L n k a c B C (periodPrice L D))
    {T : FullIndex m → FullIndex m → Λ → OrderedRow m k}
    (t : 0 ≤ M) (u : rowBudget T a M) :
    rowBudget ((d.complete L E f).transfer T) a ((1/2:ℝ)*M) :=
  (d.complete_inputs f h hp hh q hD b).contract _ w v hc ha r hB hC
    (by unfold periodPrice; positivity) z t u
end

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.route_site
#print axioms XuGap.MagneticGrid.LoopSlot.reroot
#print axioms XuGap.MagneticGrid.LoopSlot.reread
#print axioms XuGap.MagneticGrid.path_linear
#print axioms XuGap.MagneticGrid.path_value_le
#print axioms XuGap.MagneticGrid.wind_apply
#print axioms XuGap.MagneticGrid.wind_row
#print axioms XuGap.MagneticGrid.number_links
#print axioms XuGap.MagneticGrid.wind_cost
#print axioms XuGap.MagneticGrid.position_back
#print axioms XuGap.MagneticGrid.signed_gauge
#print axioms XuGap.MagneticGrid.path_gauge
#print axioms XuGap.MagneticGrid.period_gauge
#print axioms XuGap.MagneticGrid.square_gauge
#print axioms XuGap.MagneticGrid.LoopSlot.gradient
#print axioms XuGap.MagneticGrid.winding_response
#print axioms XuGap.MagneticGrid.BlockRows.all_resolved
#print axioms XuGap.MagneticGrid.BlockRows.complete_inputs
#print axioms XuGap.MagneticGrid.BlockRows.unwound
