import AxialExpansion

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

/-!
## A common finite label set for all axial lists without a volume multiplicity
-/
section
variable {n : ℕ} [NeZero n] {s : Selection} {A : Config n} {a M : ℝ}
variable {Λ Hist : Type*} {r : OriginalHistory Hist} {w : Hist}

variable {L m k : ℕ} [NeZero m]

variable {u x y : Site n} {z : Index}

variable {p : List Step}
variable {B : LinkValues n} {j : Fin 3}

abbrev historyLink (n : ℕ) := Site n × Fin 4 × Fin 3

abbrev historyLabel (n : ℕ) := Fin (136*(1+n)^2)

def axialList (u : Site n) (x : historyLink n) :=
  (exact_axial u x.1 x.2.1 x.2.2).choose

def unfilled (u : Site n) : ℂ × LoopSlot n :=
  (0,.localSquare ((neutralSite n).symm u) [] 0 1 (by decide) 0)

def axialColumn (u : Site n) (x : historyLink n) (q : historyLabel n) :=
  if h : q.val < (axialList u x).length then
    (axialList u x).get ⟨q.val,h⟩ else unfilled u

theorem axial_count (u : Site n) (x : historyLink n) :
    (axialList u x).length ≤ 136*(1+boxDist u x.1)^2 :=
  (exact_axial _ _ _ _).choose_spec.1

theorem axial_extent (u : Site n) (x : historyLink n) (q : historyLabel n) :
    (axialColumn u x q).2.radius u ≤ 8*(1+boxDist u x.1) := by
  unfold axialColumn
  split
  · exact ((exact_axial u x.1 x.2.1 x.2.2).choose_spec.2.1 _ (List.get_mem _ _)).2
  simp [unfilled,LoopSlot.radius,LoopSlot.long,LoopSlot.site,endSite,box_self]

theorem axial_sums {V : Type*} [AddCommMonoid V] (u : Site n) (x : historyLink n)
    (f : ℂ × LoopSlot n → V) (e : f (unfilled u) = 0) :
    (∑ q, f (axialColumn u x q)) = ((axialList u x).map f).sum := by
  have h : (axialList u x).length ≤ 136*(1+n)^2 :=
    (axial_count u x).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.add_le_add_left (box_side _ _) _) _))
  rw [←List.ofFn_get (axialList u x),List.map_ofFn,List.sum_ofFn]
  symm
  apply Fintype.sum_of_injective (Fin.castLE h) (Fin.castLE_injective h)
  · intro q b
    have p : ¬q.val < (axialList u x).length := fun t => b ⟨⟨q.val,t⟩,rfl⟩
    rw [axialColumn,dif_neg p,e]
  intro i
  rw [axialColumn,dif_pos (show (Fin.castLE h i).val < _ from i.isLt)]
  rfl
end

/-!
## Link coefficients with their individual restored transport strings
-/
section
variable {n : ℕ} [NeZero n] {s : Selection} {A : Config n} {a M : ℝ}
variable {Λ Hist : Type*} {r : OriginalHistory Hist} {w : Hist}

variable {L m k : ℕ} [NeZero m]

variable {u x y : Site n} {z : Index}

variable {p : List Step}
variable {B : LinkValues n} {j : Fin 3}

open XuGap.NativeStationaryInheritanceWeight947
variable {c R : ℝ}

theorem axial_norm (u : Site n) (x : historyLink n) :
    (∑ q, ‖(axialColumn u x q).1‖) ≤ 136*(1+(boxDist u x.1:ℝ))^2 := by
  rw [axial_sums u x (fun v => ‖v.1‖) (by simp [unfilled]),
    ←List.ofFn_get (axialList u x),List.map_ofFn,List.sum_ofFn]
  apply le_trans _ (show ((axialList u x).length : ℝ) ≤ _ by exact_mod_cast axial_count u x)
  apply le_trans (b:=∑ _ : Fin (axialList u x).length, (1:ℝ))
  · exact Finset.sum_le_sum fun _ _ =>
      ((exact_axial u x.1 x.2.1 x.2.2).choose_spec.2.1 _ (List.get_mem _ _)).1
  simp

theorem axial_eval (u : Site n) (x : historyLink n) (B : LinkValues n) :
    (∑ q, (axialColumn u x q).1*(axialColumn u x q).2.principal B) =
      axialForm u B x.1 x.2.1 x.2.2 := by
  apply (axial_sums u x (slotValue B) (by simp [slotValue,unfilled])).trans
  exact (exact_axial u x.1 x.2.1 x.2.2).choose_spec.2.2 B

structure LinkJet (n k : ℕ) where
  coeff : ℂ
  mark : Fin k → historyLink n
  restore : (Fin k → historyLabel n) → List (ColorEntry n)

def LinkJet.emit (t : LinkJet n k) (u : Site n) (q : Fin k → historyLabel n) :
    OrderedRow n k where
  coeff := t.coeff * ∏ i, (axialColumn u (t.mark i) (q i)).1
  transport := t.restore q
  mark i := (axialColumn u (t.mark i) (q i)).2

def LinkJet.eval (t : LinkJet n k) (B : LinkValues n) :=
  t.coeff * ∏ i, B (t.mark i).1 (t.mark i).2.1 (t.mark i).2.2

def OrderedRow.bare (t : OrderedRow n k) (B : LinkValues n) :=
  t.coeff * ∏ i, (t.mark i).principal B

theorem LinkJet.expansion (t : LinkJet n k) (u : Site n) (B : LinkValues n) :
    ∑ q, (t.emit u q).bare B = t.eval (axialForm u B) := by
  simp only [OrderedRow.bare,emit,eval,←axial_eval u (t.mark _) B,mul_assoc,
    ←Finset.prod_mul_distrib,←Finset.mul_sum,Fintype.prod_sum]
end

/-!
## One exponential reserve for the entire axial substitution
-/
section
variable {n : ℕ} [NeZero n] {s : Selection} {A : Config n} {a M : ℝ}
variable {Λ Hist : Type*} {r : OriginalHistory Hist} {w : Hist}

variable {L m k : ℕ} [NeZero m]

variable {u x y : Site n} {z : Index}

variable {p : List Step}
variable {B : LinkValues n} {j : Fin 3}

open XuGap.NativeStationaryInheritanceWeight947
variable {c R : ℝ}

variable {i v : FullIndex n}
variable {t : LinkJet n k}

def LinkJet.radius (t : LinkJet n k) (i v : FullIndex n) : ℝ :=
  (boxDist i.1 v.1:ℝ) + ∑ l, (boxDist i.1 (t.mark l).1:ℝ)

def LinkJet.cost (c : ℝ) (i v : FullIndex n) (t : LinkJet n k) : ℝ :=
  ‖t.coeff‖ * Real.exp (c*t.radius i v)

def axialPrice (c : ℝ) := 136*(1+c⁻¹)^2*Real.exp (16*c)

theorem axial_price (hc : 0 < c) (u : Site n) (x : historyLink n) :
    (∑ q, ‖(axialColumn u x q).1‖ * Real.exp (2*c*((axialColumn u x q).2.radius u:ℝ))) ≤
      axialPrice c * Real.exp (20*c*(boxDist u x.1:ℝ)) := by
  let d := (boxDist u x.1:ℝ)
  have h : 0 ≤ d := by unfold d; positivity
  have e : 1+d ≤ (1+c⁻¹)*Real.exp (2*c*d) := by
    simpa [rootedWeight] using history_moment hc hc.le h (a:=0)
  apply le_trans (b:=(∑ q, ‖(axialColumn u x q).1‖) * Real.exp (2*c*(8*(1+d))))
  · rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun q _ => ?_
    have s : ((axialColumn u x q).2.radius u:ℝ) ≤ 8*(1+d) := by
      unfold d
      exact_mod_cast axial_extent u x q
    gcongr
  apply le_trans (mul_le_mul_of_nonneg_right ((axial_norm u x).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) e 2) (by norm_num)))
    (Real.exp_pos (2*c*(8*(1+d)))).le)
  rw [mul_pow,←Real.exp_nat_mul,axialPrice]
  change 136 * ((1+c⁻¹)^2*_) * _ ≤ _ * Real.exp (20*c*d)
  simp only [mul_assoc,←Real.exp_add]
  exact le_of_eq (by push_cast; ring_nf)
end

/-!
## All axial choices are summed before the old history labels
-/
section
variable {n : ℕ} [NeZero n] {s : Selection} {A : Config n} {a M : ℝ}
variable {Λ Hist : Type*} {r : OriginalHistory Hist} {w : Hist}

variable {L m k : ℕ} [NeZero m]

variable {u x y : Site n} {z : Index}

variable {p : List Step}
variable {B : LinkValues n} {j : Fin 3}

open XuGap.NativeStationaryInheritanceWeight947
variable {c R : ℝ}

variable {i v : FullIndex n}
variable {t : LinkJet n k}

def jetPrice (c : ℝ) (k : ℕ) := (1+c⁻¹) * axialPrice c ^ k

theorem jet_nonneg (hc : 0 < c) (k : ℕ) : 0 ≤ jetPrice c k := by
  unfold jetPrice axialPrice
  positivity

theorem LinkJet.sum_size (hc : 0 < c) (ha : a ≤ c) (i v : FullIndex n) (t : LinkJet n k) :
    ∑ q, (t.emit i.1 q).size a i v ≤ jetPrice c k * t.cost (20*c) i v := by
  let d := (boxDist i.1 v.1:ℝ)
  let f (l : Fin k) (q : historyLabel n) :=
    ‖(axialColumn i.1 (t.mark l) q).1‖ *
      Real.exp (2*c*((axialColumn i.1 (t.mark l) q).2.radius i.1:ℝ))
  have p (q : Fin k → historyLabel n) : (t.emit i.1 q).size a i v ≤
      ‖t.coeff‖*(1+c⁻¹)*Real.exp (2*c*d)*(∏ l, f l (q l)) := by
    apply le_trans (mul_le_mul_of_nonneg_left (history_moment hc ha (Nat.cast_nonneg _))
      (norm_nonneg (t.emit i.1 q).coeff))
    simp only [emit,chainRadius,Nat.cast_add,Nat.cast_sum,norm_mul,norm_prod,f,
      Finset.prod_mul_distrib,←Real.exp_sum,←Finset.mul_sum,d,mul_add (2*c),Real.exp_add]
    exact le_of_eq (by ring)
  apply (Finset.sum_le_sum fun q _ => p q).trans
  rw [←Finset.mul_sum,←Fintype.prod_sum]
  have e := Finset.prod_le_prod (s:=Finset.univ)
    (fun l _ => show 0 ≤ ∑ q, f l q by unfold f; positivity)
    (fun l _ => axial_price hc i.1 (t.mark l))
  apply (mul_le_mul_of_nonneg_left e (by positivity)).trans
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    ←Real.exp_sum,←Finset.mul_sum,cost,radius,mul_add (20*c),Real.exp_add,jetPrice]
  have he := Real.exp_le_exp.mpr (show 2*c*d ≤ 20*c*(boxDist i.1 v.1:ℝ) by
    unfold d
    gcongr
    norm_num)
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he
    (by positivity : 0 ≤ ‖t.coeff‖*(1+c⁻¹))) (by unfold axialPrice; positivity))
  exact le_of_eq (by ring)
end

/-!
## Summing the exponential tail on every periodic torus
-/
section
variable {n : ℕ} [NeZero n] {s : Selection} {A : Config n} {a M : ℝ}
variable {Λ Hist : Type*} {r : OriginalHistory Hist} {w : Hist}

variable {L m k : ℕ} [NeZero m]

variable {u x y : Site n} {z : Index}

variable {p : List Step}
variable {B : LinkValues n} {j : Fin 3}

open XuGap.NativeStationaryInheritanceWeight947
variable {c R : ℝ}

variable {i v : FullIndex n}
variable {t : LinkJet n k}

def lineTail (c : ℝ) (r : ℤ) := Real.exp (-c/4*(r.natAbs:ℝ))

theorem line_tail (hc : 0 < c) : Summable (lineTail c) := by
  have e := summable_geometric_of_lt_one (Real.exp_pos (-c/4)).le
    (Real.exp_lt_one_iff.mpr (show -c/4 < 0 by linarith))
  rw [summable_int_iff_summable_nat_and_neg]
  constructor <;> simpa [lineTail,←Real.exp_nat_mul,mul_comm] using e

theorem box_tail (hc : 0 < c) (u : Site n) :
    ∑ x, Real.exp (-c*(boxDist x u:ℝ)) ≤ (∑' z, lineTail c z)^4 := by
  choose z p r using fun x => box_rep u x
  let S : Finset ℤ := Finset.univ.image (fun v : Site n × Fin 4 => z v.1 v.2)
  let e : Site n → Fin 4 → S := fun x i => ⟨z x i,Finset.mem_image.mpr
    ⟨(x,i),Finset.mem_univ _,rfl⟩⟩
  have g : Function.Injective e := by
    intro x y h
    have d : z x = z y := funext fun i => congrArg Subtype.val (congrFun h i)
    rw [←p x,←p y,d]
  apply (sum_injective e g _ (fun v => ∏ i, lineTail c (v i))
    (fun _ => by unfold lineTail; positivity) _).trans
  · rw [←Fintype.prod_sum (fun (_ : Fin 4) (s : S) => lineTail c s),
      Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    have w : ∑ s : S, lineTail c s ≤ ∑' z, lineTail c z :=
      (Finset.sum_finset_coe (lineTail c) S).le.trans
        ((line_tail hc).sum_le_tsum S (fun _ _ => (Real.exp_pos _).le))
    exact pow_le_pow_left₀ (by unfold lineTail; positivity) w 4
  intro x
  rw [box_symm]
  apply le_trans (b:=∏ _ : Fin 4, Real.exp (-c/4*(boxDist u x:ℝ)))
  · rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,←Real.exp_nat_mul]
    exact le_of_eq (by push_cast; ring_nf)
  apply Finset.prod_le_prod (fun _ _ => (Real.exp_pos _).le)
  exact fun i _ => Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
    (by exact_mod_cast r x i) (by linarith))
end

/-!
## A countable generated link roster on the original torus
-/
section
variable {n : ℕ} [NeZero n] {s : Selection} {A : Config n} {a M : ℝ}
variable {Λ Hist : Type*} {r : OriginalHistory Hist} {w : Hist}

variable {L m k : ℕ} [NeZero m]

variable {u x y : Site n} {z : Index}

variable {p : List Step}
variable {B : LinkValues n} {j : Fin 3}

open XuGap.NativeStationaryInheritanceWeight947
variable {c R : ℝ}

variable {i v : FullIndex n}
variable {t : LinkJet n k}

variable {H : FullIndex n → FullIndex n → Λ → LinkJet n k}

def generated (H : FullIndex n → FullIndex n → Λ → LinkJet n k) (i v : FullIndex n)
    (z : Λ × (Fin k → historyLabel n)) : OrderedRow n k :=
  (H i v z.1).emit i.1 z.2

def linkBound (H : FullIndex n → FullIndex n → Λ → LinkJet n k) (c M : ℝ) :=
  ∀ i, ∀ S : Finset Λ, ∑ v, ∑ l ∈ S, (H i v l).cost c i v ≤ M

theorem linkBound.rows (h : linkBound H c M) (i : FullIndex n) :
    (∀ v, Summable (fun l => (H i v l).cost c i v)) ∧
      ∑ v, ∑' l, (H i v l).cost c i v ≤ M :=
  finite_sections (fun v l => (H i v l).cost c i v)
    (fun _ _ => by unfold LinkJet.cost; positivity) (h i)

theorem linkBound.entry (h : linkBound H c M) (i v : FullIndex n) :
    ∑' l, (H i v l).cost c i v ≤ M :=
  (Finset.single_le_sum (f:=fun y => ∑' l, (H i y l).cost c i y)
    (fun _ _ => tsum_nonneg (fun _ => by unfold LinkJet.cost; positivity))
    (Finset.mem_univ v)).trans (h.rows i).2

theorem LinkJet.reserve (hc : 0 < c) (ha : a ≤ c) (i v : FullIndex n) (t : LinkJet n k) :
    ∑ q, (t.emit i.1 q).size a i v ≤
      jetPrice c k * Real.exp (-c*(boxDist i.1 v.1:ℝ)) * t.cost (21*c) i v := by
  apply (t.sum_size hc ha i v).trans
  rw [cost,cost,mul_assoc (jetPrice c k),mul_left_comm (Real.exp _),←Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (jet_nonneg hc k)
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine Real.exp_le_exp.mpr ?_
  have b : (boxDist i.1 v.1:ℝ) ≤ t.radius i v := by
    unfold radius
    exact le_add_of_nonneg_right (by positivity)
  linarith [mul_le_mul_of_nonneg_left b hc.le]
end

/-!
## The generated coefficient sum in both endpoint orders
-/
section
variable {n : ℕ} [NeZero n] {s : Selection} {A : Config n} {a M : ℝ}
variable {Λ Hist : Type*} {r : OriginalHistory Hist} {w : Hist}

variable {L m k : ℕ} [NeZero m]

variable {u x y : Site n} {z : Index}

variable {p : List Step}
variable {B : LinkValues n} {j : Fin 3}

open XuGap.NativeStationaryInheritanceWeight947
variable {c R : ℝ}

variable {i v : FullIndex n}
variable {t : LinkJet n k}

variable {H : FullIndex n → FullIndex n → Λ → LinkJet n k}

theorem linkBound.decay (h : linkBound H (21*c) M) (hc : 0 < c) (ha : a ≤ c)
    (i v : FullIndex n) :
    Summable (fun z => (generated H i v z).size a i v) ∧
    ∑' z, (generated H i v z).size a i v ≤
      jetPrice c k * Real.exp (-c*(boxDist i.1 v.1:ℝ)) * M := by
  let g := fun z => (generated H i v z).size a i v
  let W := jetPrice c k * Real.exp (-c*(boxDist i.1 v.1:ℝ))
  have p : 0 ≤ W := mul_nonneg (jet_nonneg hc k) (Real.exp_pos _).le
  have e (l : Λ) : ∑' q, g (l,q) ≤ W * (H i v l).cost (21*c) i v :=
    (tsum_fintype _).le.trans ((H i v l).reserve hc ha i v)
  have t := ((h.rows i).1 v).mul_left W
  have z : 0 ≤ g := fun _ => OrderedRow.nonneg _ _ _ _
  have b := t.of_nonneg_of_le (fun _ => tsum_nonneg (fun _ => z _)) e
  have s : Summable g :=
    (summable_prod_of_nonneg z).mpr ⟨fun _ => (hasSum_fintype _).summable,b⟩
  refine ⟨s,?_⟩
  rw [s.tsum_prod]
  apply (b.tsum_le_tsum e t).trans
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (h.entry i v) p

def genPrice (c : ℝ) (k : ℕ) (M : ℝ) :=
  jetPrice c k * M * (12 * (∑' z, lineTail c z)^4)

theorem gen_nonneg (hc : 0 < c) (h : 0 ≤ M) (k : ℕ) : 0 ≤ genPrice c k M :=
  mul_nonneg (mul_nonneg (jet_nonneg hc k) h) (by positivity)

theorem gen_row (hc : 0 < c) (hm : 0 ≤ M) (k : ℕ) (u : Site n) :
    ∑ i : FullIndex n, jetPrice c k * Real.exp (-c*(boxDist i.1 u:ℝ)) * M ≤
      genPrice c k M := by
  rw [←Finset.sum_mul,←Finset.mul_sum,spin_color (fun x => Real.exp (-c*(boxDist x u:ℝ)))]
  apply le_trans _ (le_of_eq (show jetPrice c k * (12 * (∑' z, lineTail c z)^4) * M =
    genPrice c k M by unfold genPrice; ring))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (box_tail hc u) (by norm_num)) (jet_nonneg hc k)) hm
end

/-!
## From the forward primitive estimate to both curvature row bounds
-/
section
variable {n : ℕ} [NeZero n] {s : Selection} {A : Config n} {a M : ℝ}
variable {Λ Hist : Type*} {r : OriginalHistory Hist} {w : Hist}

variable {L m k : ℕ} [NeZero m]

variable {u x y : Site n} {z : Index}

variable {p : List Step}
variable {B : LinkValues n} {j : Fin 3}

open XuGap.NativeStationaryInheritanceWeight947
variable {c R : ℝ}

variable {i v : FullIndex n}
variable {t : LinkJet n k}

variable {H : FullIndex n → FullIndex n → Λ → LinkJet n k}

theorem linkBound.generate (h : linkBound H (21*c) M) (hc : 0 < c) (ha : a ≤ c)
    (hm : 0 ≤ M) : rowBudget (generated H) a (genPrice c k M) := by
  refine ⟨fun i v => (h.decay hc ha i v).1,?_,?_⟩
  · intro i
    apply le_trans _ (gen_row hc hm k i.1)
    refine Finset.sum_le_sum fun v _ => ?_
    rw [box_symm]
    exact (h.decay hc ha i v).2
  intro v
  exact (Finset.sum_le_sum fun i _ => (h.decay hc ha i v).2).trans (gen_row hc hm k v.1)

omit [NeZero n] in
def flatColor (t : OrderedRow n k) :=
  (t.transport.map (fun x => (1 : Matrix (Fin 3) (Fin 3) ℂ) x.i x.j)).prod

theorem LinkJet.identity (t : LinkJet n k) (u : Site n)
    (r : ∀ q, flatColor (t.emit u q) = 1) (B : LinkValues n) :
    ∑ q, (t.emit u q).periodic * ∏ l, ((t.emit u q).mark l).principal B =
      t.eval (axialForm u B) := by
  rw [←expansion]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [OrderedRow.bare,show (t.emit u q).periodic = (t.emit u q).coeff * flatColor (t.emit u q)
    from rfl,r,mul_one]

def linkGauge (B : LinkValues n) (φ : Site n → Fin 3 → ℂ) : LinkValues n :=
  fun x i j => B x i j + φ x j - φ (positionStep x (i,true)) j

def gaugeBlind (H : FullIndex n → FullIndex n → Λ → LinkJet n k) :=
  ∀ i v B φ, ∑' l, (H i v l).eval (linkGauge B φ) =
    ∑' l, (H i v l).eval B

theorem axial_agrees (h : gaugeBlind H) (i v : FullIndex n) (B : LinkValues n) :
    ∑' l, ∑ q, (generated H i v (l,q)).bare B = ∑' l, (H i v l).eval B := by
  simp only [generated,LinkJet.expansion]
  exact h i v B (gaugePotential B i.1)
end

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.axial_count
#print axioms XuGap.MagneticGrid.axial_extent
#print axioms XuGap.MagneticGrid.axial_sums
#print axioms XuGap.MagneticGrid.axial_norm
#print axioms XuGap.MagneticGrid.axial_eval
#print axioms XuGap.MagneticGrid.LinkJet.expansion
#print axioms XuGap.MagneticGrid.axial_price
#print axioms XuGap.MagneticGrid.jet_nonneg
#print axioms XuGap.MagneticGrid.LinkJet.sum_size
#print axioms XuGap.MagneticGrid.line_tail
#print axioms XuGap.MagneticGrid.box_tail
#print axioms XuGap.MagneticGrid.linkBound.rows
#print axioms XuGap.MagneticGrid.linkBound.entry
#print axioms XuGap.MagneticGrid.LinkJet.reserve
#print axioms XuGap.MagneticGrid.linkBound.decay
#print axioms XuGap.MagneticGrid.gen_nonneg
#print axioms XuGap.MagneticGrid.gen_row
#print axioms XuGap.MagneticGrid.linkBound.generate
#print axioms XuGap.MagneticGrid.LinkJet.identity
#print axioms XuGap.MagneticGrid.axial_agrees
