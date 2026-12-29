import PeriodicRadius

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
open XuGap.NativeStationaryInheritanceWeight947
open XuGap.NativeStationaryInheritanceSum947
open XuGap.NativeStationaryWindingReserve947

/-!
## One exact coefficient family with separate polarized slots and physical link strings
-/
section
variable {n : ℕ} [NeZero n] {s : Selection} {A : Config n} {a M : ℝ}
variable {Λ Hist : Type*} {r : OriginalHistory Hist} {w : Hist}

variable {L m k : ℕ} [NeZero m]

variable {Q : Type*} [Fintype Q]

structure OrderedRow (n k : ℕ) where
  coeff : ℂ
  transport : List (ColorEntry n)
  mark : Fin k → LoopSlot n

def OrderedRow.size (a : ℝ) (i j : FullIndex n) (t : OrderedRow n k) : ℝ :=
  ‖t.coeff‖ * rootedWeight a (chainRadius i.1 j.1 t.mark)

theorem OrderedRow.nonneg (a : ℝ) (i j : FullIndex n) (t : OrderedRow n k) :
    0 ≤ t.size a i j :=
  mul_nonneg (norm_nonneg _) (rootedWeight_nonneg _ _ (by positivity))

def OrderedRow.linear (i j : FullIndex n) (t : OrderedRow n 1) : RootedTerm n where
  coeff := t.coeff
  transport := t.transport
  first := t.mark 0
  second := none
  radius := chainRadius i.1 j.1 t.mark
  long h := chain_wind _ _ _ ⟨0,by simpa [hasWinding] using h⟩

def OrderedRow.quadratic (i j : FullIndex n) (t : OrderedRow n 2) : RootedTerm n where
  coeff := t.coeff
  transport := t.transport
  first := t.mark 0
  second := some (t.mark 1)
  radius := chainRadius i.1 j.1 t.mark
  long h := by
    apply chain_wind
    simp only [hasWinding,Option.map_some,Option.getD_some,Bool.or_eq_true] at h
    exact h.elim (fun u => ⟨0,u⟩) (fun u => ⟨1,u⟩)

def OrderedRow.periodic (t : OrderedRow n k) :=
  t.coeff * (t.transport.map (fun x => (1 : Matrix (Fin 3) (Fin 3) ℂ) x.i x.j)).prod

omit [NeZero n] in
theorem OrderedRow.frozen (t : OrderedRow n k) : ‖t.periodic‖ ≤ ‖t.coeff‖ := by
  rw [periodic,norm_mul]
  apply mul_le_of_le_one_right (norm_nonneg _)
  generalize t.transport = p
  induction p with
  | nil => simp
  | cons e l z =>
    rw [List.map_cons,List.prod_cons,norm_mul]
    apply (mul_le_of_le_one_right (norm_nonneg _) z).trans
    rw [Matrix.one_apply]
    split <;> simp

def rowBudget (T : FullIndex n → FullIndex n → Λ → OrderedRow n k) (a M : ℝ) : Prop :=
  (∀ i j, Summable (fun l => (T i j l).size a i j)) ∧
  (∀ i, ∑ j, ∑' l, (T i j l).size a i j ≤ M) ∧
  (∀ j, ∑ i, ∑' l, (T i j l).size a i j ≤ M)
end

/-!
## Absolute directed costs with disjoint labels and a single terminal decrease of rate
-/
section
variable {n : ℕ} [NeZero n] {s : Selection} {A : Config n} {a M : ℝ}
variable {Λ Hist : Type*} {r : OriginalHistory Hist} {w : Hist}

variable {L m k : ℕ} [NeZero m]

variable {Q : Type*} [Fintype Q]

variable {Ξ : Type*} {b N : ℝ}
variable {T : FullIndex n → FullIndex n → Λ → OrderedRow n k}
variable {U : FullIndex n → FullIndex n → Ξ → OrderedRow n k}

theorem rowBudget.enlarge (h : rowBudget T a M) (e : M ≤ N) : rowBudget T a N :=
  ⟨h.1,fun i => (h.2.1 i).trans e,fun j => (h.2.2 j).trans e⟩

theorem rowBudget.lower (h : rowBudget T a M) (e : b ≤ a) : rowBudget T b M := by
  have q (i j l) : (T i j l).size b i j ≤ (T i j l).size a i j := by
    unfold OrderedRow.size rootedWeight
    gcongr
  have s (i j) : Summable (fun l => (T i j l).size b i j) :=
    (h.1 i j).of_nonneg_of_le (fun _ => OrderedRow.nonneg _ _ _ _) (q i j)
  have t (i j) := (s i j).tsum_le_tsum (q i j) (h.1 i j)
  exact ⟨s,fun i => (Finset.sum_le_sum fun j _ => t i j).trans (h.2.1 i),
    fun j => (Finset.sum_le_sum fun i _ => t i j).trans (h.2.2 j)⟩

omit [NeZero n] in
def joinRows (T : FullIndex n → FullIndex n → Λ → OrderedRow n k)
    (U : FullIndex n → FullIndex n → Ξ → OrderedRow n k)
    (i j : FullIndex n) : Λ ⊕ Ξ → OrderedRow n k := Sum.elim (T i j) (U i j)

theorem rowBudget.join (h : rowBudget T a M) (g : rowBudget U a N) :
    rowBudget (joinRows T U) a (M+N) := by
  have e (i j) : ∑' l, (joinRows T U i j l).size a i j =
      (∑' l, (T i j l).size a i j) + ∑' l, (U i j l).size a i j :=
    Summable.tsum_sum (f:=fun l => (joinRows T U i j l).size a i j) (h.1 i j) (g.1 i j)
  refine ⟨fun i j => Summable.sum _ (h.1 i j) (g.1 i j),?_,?_⟩
  · intro i
    simp_rw [e,Finset.sum_add_distrib]
    exact add_le_add (h.2.1 i) (g.2.1 i)
  intro j
  simp_rw [e,Finset.sum_add_distrib]
  exact add_le_add (h.2.2 j) (g.2.2 j)

theorem rowBudget.zero {T : FullIndex n → FullIndex n → Empty → OrderedRow n k} :
    rowBudget T a 0 := by
  exact ⟨fun _ _ => (hasSum_fintype _).summable, by simp⟩
end

/-!
## From both weighted row orders to the exact countable graph on every magnetic patch
-/
section
variable {n : ℕ} [NeZero n] {s : Selection} {A : Config n} {a M : ℝ}
variable {Λ Hist : Type*} {r : OriginalHistory Hist} {w : Hist}

variable {L m k : ℕ} [NeZero m]

variable {Q : Type*} [Fintype Q]

variable {Ξ : Type*} {b N : ℝ}
variable {T : FullIndex n → FullIndex n → Λ → OrderedRow n k}
variable {U : FullIndex n → FullIndex n → Ξ → OrderedRow n k}

variable {R : FullIndex n → FullIndex n → Λ → OrderedRow n 1}
variable {S : FullIndex n → FullIndex n → Ξ → OrderedRow n 2}

def historyPolarized (R : FullIndex n → FullIndex n → Λ → OrderedRow n 1)
    (S : FullIndex n → FullIndex n → Ξ → OrderedRow n 2)
    (i j : FullIndex n) : Λ ⊕ Ξ → RootedTerm n :=
  Sum.elim (fun l => (R i j l).linear i j) (fun l => (S i j l).quadratic i j)

theorem polar_cost (p : rowBudget R a M) (q : rowBudget S a N)
    (i j : FullIndex n) (E : Finset (Λ ⊕ Ξ)) :
    ∑ l ∈ E, (historyPolarized R S i j l).cost a ≤
      (∑' l, (R i j l).size a i j) + ∑' l, (S i j l).size a i j := by
  let f := fun l => (historyPolarized R S i j l).cost a
  have h : Summable f := Summable.sum f (p.1 i j) (q.1 i j)
  exact (h.sum_le_tsum E (fun _ _ => rooted_nonneg _ _)).trans_eq
    (Summable.tsum_sum (f:=f) (p.1 i j) (q.1 i j))

def pairedExpansion (p : rowBudget R a M) (q : rowBudget S a N) :
    RootedExpansion n (Λ ⊕ Ξ) (M+N) a where
  t := historyPolarized R S
  span i j l := by
    cases l with
    | inl x => exact chain_join i j (R i j x).mark _ rfl
    | inr x => exact chain_join i j (S i j x).mark _ rfl
  left i E := by
    apply (Finset.sum_le_sum (fun j _ => polar_cost p q i j E)).trans
    rw [Finset.sum_add_distrib]
    exact add_le_add (p.2.1 i) (q.2.1 i)
  right j E := by
    apply (Finset.sum_le_sum (fun i _ => polar_cost p q i j E)).trans
    rw [Finset.sum_add_distrib]
    exact add_le_add (p.2.2 j) (q.2.2 j)

theorem history_paired_read (p : rowBudget R a M) (q : rowBudget S a N)
    (z : 0 < a) (A : Config n) (i j : FullIndex n) :
    (pairedExpansion p q).raw A i j =
      (∑' l, (((R i j l).linear i j).eval A).val) +
        ∑' l, (((S i j l).quadratic i j).eval A).val := by
  let f := fun l => ((historyPolarized R S i j l).eval A).val
  have h : Summable f := ((pairedExpansion p q).summable z A i j).of_norm
  exact Summable.tsum_sum (f:=f) (h.comp_injective Sum.inl_injective)
    (h.comp_injective Sum.inr_injective)
end

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.OrderedRow.nonneg
#print axioms XuGap.MagneticGrid.OrderedRow.frozen
#print axioms XuGap.MagneticGrid.rowBudget.enlarge
#print axioms XuGap.MagneticGrid.rowBudget.lower
#print axioms XuGap.MagneticGrid.rowBudget.join
#print axioms XuGap.MagneticGrid.rowBudget.zero
#print axioms XuGap.MagneticGrid.polar_cost
#print axioms XuGap.MagneticGrid.history_paired_read
