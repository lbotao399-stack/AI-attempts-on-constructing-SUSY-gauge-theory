import StationaryIntake
import ChosenTerminal
import LocalTerminal

noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators ComplexConjugate
open MeasureTheory Filter Topology Module Submodule
open Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Site Config Op)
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

/-!
## Build the countable matrix from actual link transports, based curvature and period loops
-/
section
variable {n : ℕ} [NeZero n] {s : Selection} {A : Config n} {a M : ℝ}
variable {Λ Hist : Type*} {r : OriginalHistory Hist} {w : Hist}

variable {p : PatchChoice} {W C ε : ℝ} {j K : ℕ} {x y : CellSpace}
variable {G H : Matrix (FullIndex n) (FullIndex n) ℂ} {F : Op n}

theorem finite_sections {I : Type*} [Fintype I] (v : I → Λ → ℝ)
    (p : ∀ i l, 0 ≤ v i l) (u : ∀ E : Finset Λ, ∑ i, ∑ l ∈ E, v i l ≤ M) :
    (∀ i, Summable (v i)) ∧ ∑ i, ∑' l, v i l ≤ M := by
  classical
  have t (i : I) : Summable (v i) := by
    apply summable_of_sum_le (c:=M) (fun l => p i l)
    intro E
    exact (Finset.single_le_sum (f:=fun j => ∑ l ∈ E, v j l)
      (fun j _ => Finset.sum_nonneg (fun l _ => p j l)) (Finset.mem_univ i)).trans (u E)
  refine ⟨t,?_⟩
  have c (i : I) : Tendsto (fun E : Finset Λ => ∑ l ∈ E, v i l)
      atTop (𝓝 (∑' l, v i l)) := (t i).hasSum
  exact le_of_tendsto' (tendsto_finset_sum Finset.univ (fun i _ => c i)) u

omit [NeZero n] in
theorem rooted_nonneg (a : ℝ) (v : RootedTerm n) : 0 ≤ v.cost a := by
  unfold RootedTerm.cost
  positivity

structure RootedExpansion (n : ℕ) [NeZero n] (Λ : Type*) (M a : ℝ) where
  t : FullIndex n → FullIndex n → Λ → RootedTerm n
  span : ∀ i j l, joins i j (t i j l)
  left : ∀ i, ∀ E : Finset Λ, ∑ j, ∑ l ∈ E, (t i j l).cost a ≤ M
  right : ∀ j, ∀ E : Finset Λ, ∑ i, ∑ l ∈ E, (t i j l).cost a ≤ M

def RootedExpansion.native (v : RootedExpansion n Λ M a)
    (q : A ∈ patch (reference s.ε n) ((n:ℝ)⁻¹^4)) :
    NativeRows n Λ M a (chartPrice s*(n:ℝ)⁻¹^2) 1 where
  z := fun i j l => (v.t i j l).coeff
  t := fun i j l => (v.t i j l).eval A
  hr i j l := joins_le i j _ (v.span i j l)
  hc _ _ _ := coefficient_norm _ _ _
  first _ _ _ := rooted_first q _
  second _ _ _ _ := rooted_second q _ _
  wind i j l := (v.t i j l).long
  summable i j := (finite_sections (fun j l => (v.t i j l).cost a)
    (fun _ _ => rooted_nonneg _ _) (v.left i)).1 j
  left i := (finite_sections (fun j l => (v.t i j l).cost a)
    (fun _ _ => rooted_nonneg _ _) (v.left i)).2
  right j := (finite_sections (fun i l => (v.t i j l).cost a)
    (fun _ _ => rooted_nonneg _ _) (v.right j)).2

def RootedExpansion.raw (v : RootedExpansion n Λ M a) (A : Config n) :
    Matrix (FullIndex n) (FullIndex n) ℂ :=
  fun i j => ∑' l, ((v.t i j l).eval A).val

theorem RootedExpansion.same (v : RootedExpansion n Λ M a)
    (q : A ∈ patch (reference s.ε n) ((n:ℝ)⁻¹^4)) :
    (v.native q).raw = v.raw A := rfl
end

/-!
## Absolute convergence on every configuration, recovery of the original finite sum
-/
section
variable {n : ℕ} [NeZero n] {s : Selection} {A : Config n} {a M : ℝ}
variable {Λ Hist : Type*} {r : OriginalHistory Hist} {w : Hist}

variable {p : PatchChoice} {W C ε : ℝ} {j K : ℕ} {x y : CellSpace}
variable {G H : Matrix (FullIndex n) (FullIndex n) ℂ} {F : Op n}

theorem RootedExpansion.summable (v : RootedExpansion n Λ M a)
    (g : 0 < a) (A : Config n) (i j : FullIndex n) :
    Summable (fun l => ‖((v.t i j l).eval A).val‖) := by
  have u := (finite_sections (fun j l => (v.t i j l).cost a)
    (fun _ _ => rooted_nonneg _ _) (v.left i)).1 j
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ u
  intro l
  let t := v.t i j l
  have h : ‖((t.eval A).second.getD 1)‖ ≤ 1 := by
    change ‖(t.second.map (LoopSlot.read A)).getD 1‖ ≤ 1
    cases t.second with
    | none => simp
    | some f => exact loop_absolute _ _
  rw [RowTerm.val,norm_mul,norm_mul]
  exact (mul_le_of_le_one_right (by positivity) h).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (loop_absolute A t.first)).trans
      ((coefficient_norm A t.coeff t.transport).trans (le_mul_of_one_le_right (norm_nonneg _)
        (one_le_mul_of_one_le_of_one_le (by simp) (Real.one_le_exp (by positivity))))))

theorem RootedExpansion.entries (v : RootedExpansion n Λ M a)
    (g : 0 < a) (A : Config n) (i j : FullIndex n) :
    HasSum (fun l => coefficientAt A (v.t i j l).coeff (v.t i j l).transport *
      ((v.t i j l).first.read A) *
      (((v.t i j l).second.map (LoopSlot.read A)).getD 1)) (v.raw A i j) :=
  (v.summable g A i j).of_norm.hasSum

theorem RootedExpansion.finite (v : RootedExpansion n Λ M a)
    (E : FullIndex n → FullIndex n → Finset Λ)
    (u : ∀ i j l, l ∉ E i j → (v.t i j l).coeff = 0) (A : Config n) :
    v.raw A = XuGap.ActualNativeStationaryRows.stationaryRows E
      (fun i j l => (v.t i j l).eval A) := by
  ext i j
  apply tsum_eq_sum
  intro l h
  simp only [RowTerm.val,RootedTerm.eval,coefficientAt,u i j l h,zero_mul]
end

/-!
## Full terminal conclusion for the same countable curvature expansion and its allowed spin average
-/
section
variable {n : ℕ} [NeZero n] {s : Selection} {A : Config n} {a M : ℝ}
variable {Λ Hist : Type*} {r : OriginalHistory Hist} {w : Hist}

variable {p : PatchChoice} {W C ε : ℝ} {j K : ℕ} {x y : CellSpace}
variable {G H : Matrix (FullIndex n) (FullIndex n) ℂ} {F : Op n}

theorem rooted_terminal (b : FixedLines p.s x y) (r : OriginalHistory Hist)
    (h k : C(UnitBox,ℝ)) (e : 0 < ε) :
    ∃ L : ℕ, ∀ i l : ℕ, L ≤ l → ∀ n : ℕ, ∀ [NeZero n], n = 32*3^i*3^l →
    ∀ A ∈ patch (reference p.s.ε n) ((n:ℝ)⁻¹^4), ∀ j : ℕ,
    ∀ w : Hist, r.valid w → ∀ v : RootedExpansion n Λ (r.terminalCost w) r.a,
    ∀ G : Matrix (FullIndex n) (FullIndex n) ℂ, G = spinAverage (v.raw A) ∨
      (G = v.raw A ∧ nativeReal (graphC (occupiedNative j (seam A)) (v.raw A))) →
    let F := terminalGraph j A G
    Witness p.s p.c j (3^p.j) A G F ∧
    ‖modeProjection F-limitingProjection p.s‖ ≤
      readRate p.s (totalPrice p.D (historyPrice p.s r))*(n:ℝ)⁻¹ ∧
    ∀ u z, PairedRead F u z → ‖modeRead h k u z-continuumPair h k x y‖ < ε := by
  obtain ⟨N,d⟩ := terminal_read (p:=p) b (historyPrice p.s r) (chartPrice p.s) h k e
  refine ⟨N,?_⟩
  intro i l m n _ side A q j w g v G t
  obtain ⟨u,c⟩ := d i l m n side
  have a := c A q j _ (historyStationary p.s r g u.2.2 (v.native q))
  rw [v.same q] at a
  rcases t with rfl | ⟨rfl,z⟩
  · exact a
  have f := (history_graph_eq (history_raw_graph q u z)).1
  refine ⟨history_raw_witness q u z a.1,?_⟩
  rw [←f]
  exact a.2

theorem history_fixed_modes (p : PatchChoice) :
    ∃ x y, FixedLines p.s x y ∧
      1/32 ≤ (continuumPair (probeBox (3^p.j) 0) (probeBox (3^p.j) Real.pi) x y).re := by
  obtain ⟨x,y,a⟩ := lines_exist p.s
  exact ⟨x,y,a,(continuum_margin a p.probes).1⟩
end

/-!
## Same prescribed scale, determinant floor and repair threshold for the literal history
-/
section
variable {n : ℕ} [NeZero n] {s : Selection} {A : Config n} {a M : ℝ}
variable {Λ Hist : Type*} {r : OriginalHistory Hist} {w : Hist}

variable {p : PatchChoice} {W C ε : ℝ} {j K : ℕ} {x y : CellSpace}
variable {G H : Matrix (FullIndex n) (FullIndex n) ℂ} {F : Op n}

open XuGap.ActualFiniteSU2OverlapU01 (linkMeasure)
open XuGap.MagneticFock947
open scoped ContDiff
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
variable {S : MagneticScales}

theorem history_limit_price (s : Selection) (r : OriginalHistory Hist) :
    connectedPrice s r.ceiling r.a = historyPrice s r := by
  simp only [connectedPrice,rowPrice,historyPrice,one_pow,one_mul]

theorem history_lower_witness {d : ℝ} (a : 0 ≤ d) (b : d ≤ C)
    (h : Witness s C j K A G F) : Witness s d j K A G F := by
  refine ⟨h.formula,h.idempotent,h.hermitian,h.range,h.rank,h.kernel,h.four,h.opposite,
    h.reduced,h.compression,h.pair,?_⟩
  obtain ⟨B,T,c,e,z,t,m,U,N,y,q,u⟩ := h.signed
  exact ⟨B,T,c,e,z,t,m,U,N,y,q,(pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right b (by positivity : 0 ≤ (n:ℝ))) _).trans u⟩

theorem history_admitted {δ : ℝ} (d : Admitted p S r.ceiling r.a δ)
    {A : Config S.n} (q : A ∈ patch (center d.terminal) ((S.n:ℝ)⁻¹^4))
    (b : r.valid w) (v : RootedExpansion S.n Λ (r.terminalCost w) r.a)
    (j : ℕ) (G : Matrix (FullIndex S.n) (FullIndex S.n) ℂ)
    (g : G = spinAverage (v.raw A) ∨
      (G = v.raw A ∧ nativeReal (graphC (occupiedNative j (seam A)) (v.raw A)))) :
    good d.terminal A ∧ Witness p.s S.c j (3^p.j) A G (terminalGraph j A G) := by
  have e : A ∈ patch (reference p.s.ε S.n) ((S.n:ℝ)⁻¹^4) := q
  have h := d.large
  rw [history_limit_price] at h
  have c := history_signed b h e (v.native e) j
  rw [v.same e] at c
  refine ⟨terminal_admission _ q,history_lower_witness S.hc.le d.size ?_⟩
  rcases g with rfl | ⟨rfl,k⟩
  · exact c
  exact history_raw_witness e h k c
end

/-!
## One fixed separated chart pair with the original graph, all widths and all valid records
-/
section
variable {n : ℕ} [NeZero n] {s : Selection} {A : Config n} {a M : ℝ}
variable {Λ Hist : Type*} {r : OriginalHistory Hist} {w : Hist}

variable {p : PatchChoice} {W C ε : ℝ} {j K : ℕ} {x y : CellSpace}
variable {G H : Matrix (FullIndex n) (FullIndex n) ℂ} {F : Op n}

open XuGap.ActualFiniteSU2OverlapU01 (linkMeasure)
open XuGap.MagneticFock947
open scoped ContDiff
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
variable {S : MagneticScales}

theorem history_chart (p : PatchChoice) (N : ℕ) :
    ∃ m : ℕ, ∃ _inst : NeZero m, ∃ t : 2 < m, N ≤ m ∧
    ∃ (i j : FlatSite m) (x y : CellSpace), FixedLines p.s x y ∧
      commonBox (meshCell m (meshPoint i)) (meshCell m (meshPoint j)) ∧
      tsupport (meshCell m (meshPoint i)) ×ˢ tsupport (meshCell m (meshPoint j)) ⊆ offPeriods ∧
      (m:ℝ)⁻¹^8 < (continuumPair (meshBox t i) (meshBox t j) x y).re ∧
      ∀ r : OriginalHistory Hist, ∀ B R : ℝ, 0 < R →
      ∀ᶠ z : ℝ in atTop, ∀ l : ℕ, ((32*3^l:ℕ):ℝ) ≤ B*blockRadius z →
      ∀ S : MagneticScales, S.x = z → S.n = 32*3^l*3^(periodIndex z l) → S.c ≤ p.c →
        ∃ d : Admitted p S r.ceiling r.a R, 0 < S.volume ∧
          S.volume ≤ (linkMeasure S.n).real (patch (center d.terminal) ((S.n:ℝ)⁻¹^4)) ∧
          ∀ A ∈ patch (center d.terminal) ((S.n:ℝ)⁻¹^4), good d.terminal A ∧
          ∀ k : ℕ, ∀ w : Hist, r.valid w → ∀ v : RootedExpansion S.n Λ (r.terminalCost w) r.a,
          ∀ G : Matrix (FullIndex S.n) (FullIndex S.n) ℂ, G = spinAverage (v.raw A) ∨
            (G = v.raw A ∧ nativeReal (graphC (occupiedNative k (seam A)) (v.raw A))) →
          let F := terminalGraph k A G
          Witness p.s S.c k (3^p.j) A G F ∧
          (∃ u v, PairedRead F u v) ∧
          ∀ u v, PairedRead F u v → ∀ e : ℂ, ‖e‖ ≤ (m:ℝ)⁻¹^8/4 →
            (m:ℝ)⁻¹^8/2 < (modeRead (meshBox t i) (meshBox t j) u v + e).re := by
  obtain ⟨x,y,a,_⟩ := history_fixed_modes p
  obtain ⟨m,b,t,h⟩ := chart_order p.s N
  haveI : NeZero m := ⟨by omega⟩
  obtain ⟨i,j,q,u⟩ := fixed_cells t a h
  refine ⟨m,inferInstance,t,b,i,j,x,y,a,common_mesh t q,apart_mesh t q,u,?_⟩
  intro r B R pos
  obtain ⟨L,v⟩ := rooted_terminal (p:=p) (Λ:=Λ) a r (meshBox t i) (meshBox t j)
    (by positivity : 0 < (m:ℝ)⁻¹^8/4)
  filter_upwards [admitted_eventually p r.ceiling r.a B pos,period_delay B L] with z l₀ l₁
  intro l b S e y₀ c
  obtain ⟨d,_⟩ := l₀ l b S e y₀ c
  refine ⟨d,S.volume_pos,haar_volume _ _ d.terminal.chart,?_⟩
  intro A s
  refine ⟨terminal_admission d.terminal s,?_⟩
  intro k w hw ρ G g
  have W := (history_admitted d s hw ρ k G g).2
  have D := (v l (periodIndex z l) (l₁ l b).le S.n y₀ A s k w hw ρ G g).2.2
  obtain ⟨v₁,h₁,v₂,h₂,a₁,a₂,e₁,f,_⟩ := W.pair
  exact ⟨W,⟨v₁,v₂,h₁,h₂,a₁,a₂,e₁,f⟩,fun _ _ p₁ => stable_real u (D _ _ p₁)⟩
end

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.finite_sections
#print axioms XuGap.MagneticGrid.rooted_nonneg
#print axioms XuGap.MagneticGrid.RootedExpansion.same
#print axioms XuGap.MagneticGrid.RootedExpansion.summable
#print axioms XuGap.MagneticGrid.RootedExpansion.entries
#print axioms XuGap.MagneticGrid.RootedExpansion.finite
#print axioms XuGap.MagneticGrid.rooted_terminal
#print axioms XuGap.MagneticGrid.history_fixed_modes
#print axioms XuGap.MagneticGrid.history_limit_price
#print axioms XuGap.MagneticGrid.history_lower_witness
#print axioms XuGap.MagneticGrid.history_admitted
#print axioms XuGap.MagneticGrid.history_chart
