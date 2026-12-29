import PeriodResponse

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
## Restore the full adjoint matrix on the free hole end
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

variable {i v : FullIndex n} {r₀ : OrderedRow m k} {l : 0 < L}
variable {x₀ y₀ : FullIndex m}

def resetColor (v : FullIndex n) (l : Fin 3) : FullIndex n := (v.1,l,v.2.2)

def attachColor (i v : FullIndex n) (l : Fin 3) : ColorEntry n :=
  ⟨(neutralSite n).symm i.1,axialRoute i.1 v.1,l,v.2.1⟩

def endDiagonal (E : Matrix (FullIndex m) (FullIndex n) ℂ) :=
  ∀ x v, x.2.1 ≠ v.2.1 → E x v = 0

def restoreEnd (E : Matrix (FullIndex m) (FullIndex n) ℂ) :
    Matrix (FullIndex m) (FullIndex n) ℂ :=
  fun y v => E y (resetColor v y.2.1)

omit [NeZero m] [NeZero n] in
theorem restore_delta {E : Matrix (FullIndex m) (FullIndex n) ℂ} (h : endDiagonal E)
    (y : FullIndex m) (v : FullIndex n) :
    restoreEnd E y v * (1 : Matrix (Fin 3) (Fin 3) ℂ) y.2.1 v.2.1 = E y v := by
  rw [Matrix.one_apply,restoreEnd]
  by_cases b : y.2.1 = v.2.1
  · rw [if_pos b,b,mul_one]
    rfl
  rw [if_neg b,mul_zero,h y v b]

omit [NeZero m] in
theorem restore_bounds {E : Matrix (FullIndex m) (FullIndex n) ℂ} {s : Index}
    (h : EndEnvelope l s E c D) : EndEnvelope l s (restoreEnd E) c D := by
  obtain ⟨f,u,b,w⟩ := h
  exact ⟨f,u,b,fun y v => w y (resetColor v y.2.1)⟩

def BlockRows.attach : BlockRows m n k Q where
  shift := d.shift
  Ep := d.Ep
  Eh := restoreEnd d.Eh
  Ψ := d.Ψ
  output i p q := (d.output i p q).atRoot i.1
  localize i p q h g := ((d.output i p q).reroot i.1).2.trans (d.localize i p q h g)
  restore i v _ y _ _ := [attachColor i v y.2.1]
end

/-!
## A restored row has the same two-end envelope and the exact inherited leading coefficient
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

variable {i v : FullIndex n} {r₀ : OrderedRow m k} {l : 0 < L}
variable {x₀ y₀ : FullIndex m}

theorem BlockRows.inputs_attach {B C : ℝ} (h : BlockInputs l d c B C D) :
    BlockInputs l d.attach c B C D := by
  refine ⟨h.side,h.particle,restore_bounds h.hole,?_,h.winding⟩
  intro i p e
  simpa only [attach,disp,LoopSlot.reroot] using h.curl i p e

def OrderedRow.lead (t : OrderedRow n k) (B : LinkValues n) :=
  t.periodic * ∏ l, (t.mark l).principal B

omit [NeZero m] [Fintype Q] in
theorem BlockRows.restored (h : endDiagonal d.Eh)
    (i v : FullIndex n) (x y : FullIndex m) (t : OrderedRow m k) (q : Fin k → Q) :
    (d.attach.move i v x y t q).periodic =
    star (d.Ep x i) * t.periodic * (∏ l, d.Ψ (t.mark l) (q l)) * d.Eh y v := by
  change (_ * restoreEnd d.Eh y v) *
    ([attachColor i v y.2.1].map (fun z => (1 : Matrix (Fin 3) (Fin 3) ℂ) z.i z.j)).prod = _
  rw [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,mul_assoc _ (restoreEnd _ _ _)]
  exact congrArg (fun z => star (d.Ep x i) * t.periodic * (∏ l, d.Ψ (t.mark l) (q l)) * z)
    (restore_delta h y v)

theorem BlockRows.inherited (h : endDiagonal d.Eh) (u : d.resolves E) (B : LinkValues n)
    (i v : FullIndex n) (x y : FullIndex m) (t : OrderedRow m k) :
    ∑ q, (d.attach.move i v x y t q).lead B =
      star (d.Ep x i) * t.lead (applyLinks E B) * d.Eh y v := by
  simp only [OrderedRow.lead,d.restored h]
  simp only [move,attach,LoopSlot.reread,←u i _ B,Fintype.prod_sum,Finset.prod_mul_distrib,
    Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring
end

/-!
## Absolute summability of the periodic leading polynomial at every link field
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

variable {i v : FullIndex n} {r₀ : OrderedRow m k} {l : 0 < L}
variable {x₀ y₀ : FullIndex m}

variable {T : FullIndex n → FullIndex n → Λ → OrderedRow n k}

theorem principal_bound (B : LinkValues n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : LoopSlot n, ‖p.principal B‖ ≤ C := by
  obtain ⟨a,h⟩ := (Set.finite_range (fun z : Site n × Fin 4 × Fin 4 × Fin 3 =>
    ‖formSquare B z.2.2.2 z.1 z.2.1 z.2.2.1‖)).bddAbove
  obtain ⟨b,w⟩ := (Set.finite_range (fun z : Site n × Step × Fin 3 =>
    ‖formPath B z.2.2 z.1 (List.replicate n z.2.1)‖)).bddAbove
  refine ⟨max 0 (max a b),le_max_left _ _,fun p => le_max_of_le_right ?_⟩
  cases p with
  | localSquare x p i j e l =>
    exact le_max_of_le_left (h ⟨(neutralSite _ (endSite p x),i,j,l),rfl⟩)
  | winding x p s l =>
    exact le_max_of_le_right (w ⟨(neutralSite _ (endSite p x),s,l),rfl⟩)

def leading (T : FullIndex n → FullIndex n → Λ → OrderedRow n k) (B : LinkValues n) :
    Matrix (FullIndex n) (FullIndex n) ℂ :=
  fun i v => ∑' l, (T i v l).lead B

theorem rowBudget.leading (b : rowBudget T a M) (ha : 0 ≤ a) (B : LinkValues n)
    (i v : FullIndex n) : Summable (fun l => (T i v l).lead B) := by
  obtain ⟨C,h,g⟩ := principal_bound B
  apply Summable.of_norm_bounded _ ((b.1 i v).mul_right (C^k))
  intro l
  rw [OrderedRow.lead,norm_mul,norm_prod]
  refine _root_.mul_le_mul ?_ ?_ (by positivity) ((T i v l).nonneg _ _ _)
  · exact (T i v l).frozen.trans (le_mul_of_one_le_right (norm_nonneg _)
      (one_le_mul_of_one_le_of_one_le (by simp)
        (Real.one_le_exp (by positivity))))
  exact (Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun _ _ => g _)).trans_eq (by simp)
end

/-!
## Actual matrix multiplication after summing all inherited labels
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

variable {i v : FullIndex n} {r₀ : OrderedRow m k} {l : 0 < L}
variable {x₀ y₀ : FullIndex m}

variable {T : FullIndex n → FullIndex n → Λ → OrderedRow n k}

theorem BlockRows.matrix_lead (h : endDiagonal d.Eh) (u : d.resolves E)
    {U : FullIndex m → FullIndex m → Λ → OrderedRow m k}
    (b : rowBudget (d.attach.transfer U) a M) (ha : 0 ≤ a) (B : LinkValues n) :
    leading (d.attach.transfer U) B = d.Epᴴ * leading U (applyLinks E B) * d.Eh := by
  ext i v
  have z := b.leading ha B i v
  change (∑' l, (d.attach.transfer U i v l).lead B) = _
  rw [z.tsum_prod,tsum_fintype,Fintype.sum_prod_type,Finset.sum_comm,Matrix.mul_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Matrix.mul_apply,Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [(z.prod_factor (x,y)).tsum_prod,Matrix.conjTranspose_apply]
  change (∑' l, ∑' q, (d.attach.move i v x y (U x y l) q).lead B) =
    star (d.Ep x i) * (∑' l, (U x y l).lead (applyLinks E B)) * d.Eh y v
  simp only [tsum_fintype,d.inherited h u,tsum_mul_right,tsum_mul_left]

theorem join_lead {Ξ : Type*} {U : FullIndex n → FullIndex n → Ξ → OrderedRow n k}
    (h : rowBudget (joinRows T U) a M) (ha : 0 ≤ a) (B : LinkValues n) :
    leading (joinRows T U) B = leading T B + leading U B := by
  ext i v
  have z := h.leading ha B i v
  exact Summable.tsum_sum (f:=fun l => (joinRows T U i v l).lead B)
    (z.comp_injective Sum.inl_injective) (z.comp_injective Sum.inr_injective)

theorem split_join {Ξ : Type*} {U : FullIndex n → FullIndex n → Ξ → OrderedRow n k}
    (h : rowBudget (joinRows T U) a M) :
    rowBudget T a M ∧ rowBudget U a M := by
  have p (i v) := (h.1 i v).comp_injective Sum.inl_injective
  have q (i v) := (h.1 i v).comp_injective Sum.inr_injective
  constructor
  · refine ⟨p,fun i => le_trans ?_ (h.2.1 i),fun v => le_trans ?_ (h.2.2 v)⟩
    all_goals
      apply Finset.sum_le_sum
      intros
      rw [Summable.tsum_sum (f:=fun z => (joinRows T U _ _ z).size a _ _) (p _ _) (q _ _)]
      exact le_add_of_nonneg_right (tsum_nonneg fun _ => OrderedRow.nonneg _ _ _ _)
  refine ⟨q,fun i => le_trans ?_ (h.2.1 i),fun v => le_trans ?_ (h.2.2 v)⟩
  all_goals
    apply Finset.sum_le_sum
    intros
    rw [Summable.tsum_sum (f:=fun z => (joinRows T U _ _ z).size a _ _) (p _ _) (q _ _)]
    exact le_add_of_nonneg_left (tsum_nonneg fun _ => OrderedRow.nonneg _ _ _ _)
end

/-!
## Endpoint color expansion for the generated unmatched coefficient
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

variable {i v : FullIndex n} {r₀ : OrderedRow m k} {l : 0 < L}
variable {x₀ y₀ : FullIndex m}

variable {T : FullIndex n → FullIndex n → Λ → OrderedRow n k}

variable {H : FullIndex n → FullIndex n → Λ → LinkJet n k}

def addColor (H : FullIndex n → FullIndex n → Λ → LinkJet n k)
    (i v : FullIndex n) (z : Fin 3 × Λ) : LinkJet n k :=
  { H i (resetColor v z.1) z.2 with restore := fun _ => [attachColor i v z.1] }

theorem addColor_read (H : FullIndex n → FullIndex n → Λ → LinkJet n k)
    (i v : FullIndex n) (y : Fin 3) (l : Λ) (B : LinkValues n) :
    ∑ q, (generated (addColor H) i v ((y,l),q)).lead B =
      if y = v.2.1 then (H i v l).eval (axialForm i.1 B) else 0 := by
  split
  · subst y
    apply Eq.trans _ ((H i v l).expansion i.1 B)
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [generated,addColor,LinkJet.emit,OrderedRow.lead,OrderedRow.bare,
      OrderedRow.periodic,attachColor,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,Matrix.one_apply_eq,mul_one,resetColor]
  next h =>
    simp [generated,addColor,LinkJet.emit,OrderedRow.lead,OrderedRow.periodic,
      attachColor,Matrix.one_apply,h]

def linkPolynomial (H : FullIndex n → FullIndex n → Λ → LinkJet n k) (B : LinkValues n) :
    Matrix (FullIndex n) (FullIndex n) ℂ :=
  fun i v => ∑' l, (H i v l).eval B

theorem addColor_leading (h : rowBudget (generated (addColor H)) a M) (ha : 0 ≤ a)
    (g : gaugeBlind H) (B : LinkValues n) :
    leading (generated (addColor H)) B = linkPolynomial H B := by
  ext i v
  have z := h.leading ha B i v
  change (∑' l, (generated (addColor H) i v l).lead B) = _
  rw [z.tsum_prod,z.prod.tsum_prod,tsum_fintype]
  apply Eq.trans _ (g i v B (gaugePotential B i.1))
  rw [Finset.sum_eq_single v.2.1]
  · simp only [tsum_fintype,addColor_read,↓reduceIte]
    rfl
  · intro y _ e
    simp only [tsum_fintype,addColor_read,e,↓reduceIte,tsum_zero]
  simp
end

/-!
## Pay the three possible endpoint colors once at creation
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

variable {i v : FullIndex n} {r₀ : OrderedRow m k} {l : 0 < L}
variable {x₀ y₀ : FullIndex m}

variable {T : FullIndex n → FullIndex n → Λ → OrderedRow n k}

variable {H : FullIndex n → FullIndex n → Λ → LinkJet n k}

theorem reset_sum (f : FullIndex n → ℝ) :
    ∑ v, ∑ y, f (resetColor v y) = 3 * ∑ v, f v := by
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Fintype.sum_prod_type,resetColor]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [Finset.sum_comm]
  norm_num

theorem linkBound.add_color (b : linkBound H c M) : linkBound (addColor H) c (3*M) := by
  classical
  intro i S
  let s := S.image Prod.snd
  let f (v : FullIndex n) := ∑ l ∈ s, (H i v l).cost c i v
  apply le_trans _ (show ∑ v, ∑ y, f (resetColor v y) ≤ 3*M from
    (reset_sum f).trans_le (mul_le_mul_of_nonneg_left (b i s) (by norm_num)))
  refine Finset.sum_le_sum fun v _ => ?_
  apply le_trans (b:=∑ z ∈ Finset.univ ×ˢ s, (addColor H i v z).cost c i v)
  · apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro z e
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_image.mpr ⟨z,e,rfl⟩⟩
    intro _ _ _
    unfold LinkJet.cost
    positivity
  rw [Finset.sum_product]
  exact le_rfl

def LinkPart.attach (p : LinkPart n k) : LinkPart n k where
  Label := Fin 3 × p.Label
  jets := addColor p.jets
end

/-!
## Unmatched and inherited polynomials in one matrix identity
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

variable {i v : FullIndex n} {r₀ : OrderedRow m k} {l : 0 < L}
variable {x₀ y₀ : FullIndex m}

variable {T : FullIndex n → FullIndex n → Λ → OrderedRow n k}

variable {H : FullIndex n → FullIndex n → Λ → LinkJet n k}

theorem BlockRows.taylor (h : endDiagonal d.Eh) (e : d.resolves E)
    (r : GraphPart m k) (u : LinkPart n k)
    (b : rowBudget (d.attach.advance r u.attach).terms a M) (ha : 0 ≤ a)
    (g : gaugeBlind u.jets) (B : LinkValues n) :
    leading (d.attach.advance r u.attach).terms B =
      linkPolynomial u.jets B + d.Epᴴ * leading r.terms (applyLinks E B) * d.Eh := by
  change rowBudget (joinRows (generated (addColor u.jets)) (d.attach.transfer r.terms)) a M at b
  exact (join_lead b ha B).trans (congrArg₂ (·+·) (addColor_leading (split_join b).1 ha g B)
    (d.matrix_lead h e (split_join b).2 ha B))

def HistoryBlock.withColor (d : HistoryBlock m n) : HistoryBlock m n where
  Q := d.Q
  first := d.first.attach
  restore := d.second.attach.restore
  linear := d.linear.attach
  quadratic u v := (d.quadratic u v).attach

omit [NeZero m] in
theorem HistoryBlock.same_second (d : HistoryBlock m n) :
    d.withColor.second = d.second.attach := rfl

def Creation.before (g : Creation) := g.M/3

theorem LinkPart.pay (u : LinkPart n k) (g : Creation)
    (h : linkBound u.jets (21*g.c) g.before) :
    linkBound u.attach.jets (21*g.c) g.M := by
  have p := h.add_color
  rw [show 3*g.before=g.M by unfold Creation.before; ring] at p
  exact p
end

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.restore_delta
#print axioms XuGap.MagneticGrid.restore_bounds
#print axioms XuGap.MagneticGrid.BlockRows.inputs_attach
#print axioms XuGap.MagneticGrid.BlockRows.restored
#print axioms XuGap.MagneticGrid.BlockRows.inherited
#print axioms XuGap.MagneticGrid.principal_bound
#print axioms XuGap.MagneticGrid.rowBudget.leading
#print axioms XuGap.MagneticGrid.BlockRows.matrix_lead
#print axioms XuGap.MagneticGrid.join_lead
#print axioms XuGap.MagneticGrid.split_join
#print axioms XuGap.MagneticGrid.addColor_read
#print axioms XuGap.MagneticGrid.addColor_leading
#print axioms XuGap.MagneticGrid.reset_sum
#print axioms XuGap.MagneticGrid.linkBound.add_color
#print axioms XuGap.MagneticGrid.BlockRows.taylor
#print axioms XuGap.MagneticGrid.HistoryBlock.same_second
#print axioms XuGap.MagneticGrid.LinkPart.pay
