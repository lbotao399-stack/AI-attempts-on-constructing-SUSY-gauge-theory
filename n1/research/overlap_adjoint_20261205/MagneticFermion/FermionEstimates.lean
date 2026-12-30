import FermionWords
import FermionIntegrated
import MeshQuotient
import BareDegree

/-!
# The color singlet at one site and the complete finite marked reading
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1200000
variable {ι κ τ : Type} {H K V : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]

open XuGap.ActualFiniteSU2OverlapU01 (Config Site Slot linkMeasure)
open Filter Topology MeasureTheory Submodule
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 5000

variable {m n k : ℕ} [NeZero n] [NeZero m]
variable {σ : HistoryScale} {t : PrimaryHistory}
variable {S : MagneticScales} {p : PatchChoice} {W R J r e : ℝ}
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
variable {v : Chosen p S σ.provider.ceiling σ.provider.a r J R e}
variable {w : VacuumTime S σ.provider.ceiling σ.provider.a r W}
variable {U V : Config S.n} {b : Micro S} {d : ℝ}
local instance (b : Micro S) : NeZero b.side := ⟨(micro_side b).ne'⟩
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
variable {a : 2 < m} {i j : FlatSite m}

variable {h : TaylorHistory t σ} {side : t.side t.depth = S.n} {Z : Chain b.side S.n}


def localStencil : List Stencil :=
  List.ofFn fun c : Fin 3 => ⟨1,⟨true,c,0,[]⟩,⟨true,c,1,[]⟩⟩

theorem local_normal : normalizedTest localStencil := by
  intro z w _ _
  simp [flatForm,localStencil,Stencil.test,RoutedSlot.test,colorForm,Fin.sum_univ_succ,
    List.ofFn_succ]
  abel

theorem local_short (x : ℝ) (hr : 0 ≤ R) : shortList localStencil x R := by
  intro t ht
  obtain ⟨c,rfl⟩ := List.mem_ofFn.mp ht
  simp [mul_nonneg hr (by positivity : 0 ≤ (1:ℝ) + blockRadius x)]

theorem local_mass : stencilMass localStencil = 3 := by
  norm_num [stencilMass,localStencil,List.ofFn_succ]

theorem local_price : stencilPrice localStencil = 12 := by
  norm_num [stencilPrice,localStencil,Stencil.price,List.ofFn_succ]

variable {B : ℝ} {d₀ : Band U B} {l : ℕ} {T : Reading d₀ l} {u y : Fields S.n}

def delta (S : MagneticScales) {U : Config S.n} {d₀ : Band U B} (T : Reading d₀ l)
    (u y : Fields S.n) (a : 2 < m) (i j : FlatSite m) (L : List Stencil) (x : ℝ)
    (V : State S.n) :=
  remainder T u y L (sampleBox S.n (meshBox a i)) (sampleBox S.n (meshBox a j))
    (Real.exp x * S.weight) V

theorem finite_source (o : Ordered T) (pair : PairedRead d₀.F u y)
    (size : l + 4 = 6*S.n^4) (ne : T.D.det ≠ 0)
    (a : 2 < m) (i j : FlatSite m) (L : List Stencil) (x : ℝ) (V : State S.n) :
    let P := decoded o pair size ne (delta S T u y a i j L x V)
    let z := combined U L (sampleBox S.n (meshBox a i)) (sampleBox S.n (meshBox a j)) P
    (↑(Real.exp x * S.weight) : ℂ) • plainAction (initialLetter d₀) (z.source 0)
        (oriented T u y) = V ∧
      compensated S x T (fourColumns u y) z 0 = (⟪plusKet S.n,V⟫_ℂ).re := by
  have q := combined_exact o pair size ne L (sampleBox S.n (meshBox a i))
    (sampleBox S.n (meshBox a j)) V (mul_pos (Real.exp_pos x) S.weight_pos)
  dsimp only [compensated]
  rw [original_weight]
  exact q

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.local_normal
#print axioms XuGap.MagneticGrid.Centered.local_short
#print axioms XuGap.MagneticGrid.Centered.local_mass
#print axioms XuGap.MagneticGrid.Centered.local_price
#print axioms XuGap.MagneticGrid.Centered.finite_source

/-!
# Exact integration on the fitted patch from the original finite coefficient budget
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1200000
variable {ι κ τ : Type} {H K V : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]

open XuGap.ActualFiniteSU2OverlapU01 (Config Site Slot linkMeasure)
open Filter Topology MeasureTheory Submodule
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 5000

variable {m n k : ℕ} [NeZero n] [NeZero m]
variable {σ : HistoryScale} {t : PrimaryHistory}
variable {S : MagneticScales} {p : PatchChoice} {W R J r e : ℝ}
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
variable {v : Chosen p S σ.provider.ceiling σ.provider.a r J R e}
variable {w : VacuumTime S σ.provider.ceiling σ.provider.a r W}
variable {U V : Config S.n} {b : Micro S} {d : ℝ}
local instance (b : Micro S) : NeZero b.side := ⟨(micro_side b).ne'⟩
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
variable {a : 2 < m} {i j : FlatSite m}

variable {h : TaylorHistory t σ} {side : t.side t.depth = S.n} {Z : Chain b.side S.n}


def smallRemainder (h : TaylorHistory t σ) (side : t.side t.depth = S.n)
    (v : Chosen p S σ.provider.ceiling σ.provider.a r J R e)
    (a : 2 < m) (i j : FlatSite m) (q : U ∈ patch (center v.terminal) ((S.n:ℝ)⁻¹^4))
    (V : State S.n) : Prop :=
  ∃ k : ℕ, ∃ L : List Stencil, ∃ x : ℝ,
    normalizedTest L ∧ shortList L S.x R ∧ stencilMass L ≤ J ∧
    -S.C*(1+S.x)*(S.n:ℝ)^4 ≤ x ∧
    let F := v.band q k (t.connected h.estimates side)
    ∃ l, ∃ T : Reading F l, Nonempty (Ordered T) ∧
      ∃ u y, PairedRead F.F u y ∧
        price T u y (wordRadius F p.D p.s) (delta S T u y a i j L x V) < e*((S.n:ℝ)^4)^2

theorem smallRemainder.term {q : U ∈ patch (center v.terminal) ((S.n:ℝ)⁻¹^4)} {V : State S.n}
    (t₀ : smallRemainder h side v a i j q V) :
    atMesh h side v a i j q (⟪plusKet S.n,V⟫_ℂ).re := by
  obtain ⟨k,L,x,norm,path,mass,hx,l,T,⟨o⟩,u,y,pair,c⟩ := t₀
  let F := v.band q k (t.connected h.estimates side)
  obtain ⟨_,size,_,inj,_⟩ := native_pair p.s v.terminal.timed F q
  rw [reading_size F T] at size
  have nz := injective_det T inj
  obtain ⟨P,eq,bound⟩ := near_price o pair size nz _ c
  let f := sampleBox S.n (meshBox a i)
  let g := sampleBox S.n (meshBox a j)
  refine ⟨k,L,combined U L f g P,x,norm,path,mass,
    combined_normal L f g F p.D p.s v.length.1 bound.le,hx,l,T,⟨o⟩,u,y,pair,0,?_⟩
  rw [compensated,original_weight]
  exact (combined_read o pair size nz L f g V (mul_pos (Real.exp_pos x) S.weight_pos) eq).symm

variable (z : HistoryBonds t) (first : t.side 0 = b.side)

def patchBudget (h : TaylorHistory t σ) (z : HistoryBonds t)
    (first : t.side 0 = b.side) (side : t.side t.depth = S.n)
    (v : Chosen p S σ.provider.ceiling σ.provider.a r J R e)
    (a : 2 < m) (i j : FlatSite m) :=
  let E := patch (center v.terminal) ((S.n:ℝ)⁻¹^4)
  ∀ᵐ U ∂(linkMeasure S.n).restrict E, ∀ q : U ∈ E,
    smallRemainder h side v a i j q ((result h z first side (mesh b i j)).v U)

theorem match_actual (cost : patchBudget h z first side v a i j) :
    h.meshMatch side v a i j (b:=b) (z.through first side) := by
  let X := result h z first side (mesh b i j)
  refine ⟨fun _ => X.read,Eventually.of_forall fun _ => ⟨X.read_int.integrableOn,?_⟩,?_⟩
  · filter_upwards [cost] with U g
    exact fun q => (g q).term
  · rw [←mesh_set h z b first side a i j _ (patch_measurable _ _)]
    exact tendsto_const_nhds

theorem numerator_actual (g : StableMesh (σ:=σ) v a i j)
    (cost : patchBudget h z first side v a i j) :
    S.volume * meshMargin S m ≤ (b.meshColumn a i j).compensated :=
  TaylorHistory.mesh_integral g (match_actual z first cost)

theorem expansion_actual (hz : σ.L = b.L) (hn : t.depth = b.N)
    (vac : Nonempty (VacuumTags (b:=b) (z.through (h.finest b side hz hn) side)))
    (cost : patchBudget h z (h.finest b side hz hn) side v a i j) :
    meshExpansion (σ:=σ) v a i j b :=
  ⟨t,h,z,side,hz,hn,vac,match_actual z _ cost⟩

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.smallRemainder.term
#print axioms XuGap.MagneticGrid.Centered.match_actual
#print axioms XuGap.MagneticGrid.Centered.numerator_actual
#print axioms XuGap.MagneticGrid.Centered.expansion_actual

/-!
# Only the nonconstant exponential can saturate the unmarked graph on the magnetic patch
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1200000
variable {ι κ τ : Type} {H K V : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]

open XuGap.ActualFiniteSU2OverlapU01 (Config Site Slot linkMeasure)
open Submodule Filter Topology MeasureTheory
variable {n m k r K : ℕ} [NeZero n] {U : Config n} {B : ℝ} {s : Selection}
variable {d : Band U B} {Z : Reading d m} {u v : Fields n}
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000

variable (o : Ordered Z) (p : PairedRead d.F u v) (l : m+4 = 6*n^4)
    (ne : Z.D.det ≠ 0) {r D : ℝ}

omit [NeZero n] in
theorem left_unit (P : WordSum n) : wordTimes (wordUnit n) P = P := by
  simp [wordTimes,wordUnit]

include o p l ne in
theorem empty_graph : ⟪plusKet n,oriented Z u v⟫_ℂ = 0 := by
  change ⟪plusKet n,letters (initialLetter d) [] (oriented Z u v)⟫_ℂ = 0
  rw [←oriented_word o p l ne,markedEntry,letters,LinearMap.id_apply]
  apply degree_zero
  simp [fourColumns,graphColumns,columns]; omega

omit [NeZero n] in
theorem exponential_vector (A : Source n → State n →ₗ[ℂ] State n) (h : boundedLetters A)
    (P : WordSum n) (x : State n) :
    ∃ y : State n, Tendsto (fun k => plainAction A (wordUnit n ++ extraSeries P k) x)
      atTop (𝓝 y) := by
  let z : Increments n := ⟨[],[],[],[],wordUnit n,P⟩
  have d (k : ℕ) : z.source k = wordUnit n ++ extraSeries P k := by
    change wordTimes (wordUnit n) _ = _
    exact left_unit _
  simp_rw [←d]
  exact full_vector _ _ h z

include o p l ne in
theorem vacuum_budget (hr : 0 ≤ r) (P : WordSum n) {e : ℝ} (b : wordCost r P ≤ e)
    (small : e ≤ 1/2) :
    ∃ y : State n,
      Tendsto (fun k => plainAction (initialLetter d) (wordUnit n ++ extraSeries P k)
        (oriented Z u v)) atTop (𝓝 y) ∧ price Z u v r (y - oriented Z u v) ≤ 2*e := by
  obtain ⟨y,hy⟩ := exponential_vector _ (projected_bounded d) P (oriented Z u v)
  refine ⟨y,hy,from_limit o p l ne (a:=atTop) hr _ (extraSeries P) _ (Eventually.of_forall
    fun k => (extra_cost hr P (b.trans small) k).trans (by gcongr)) ?_⟩
  have t := hy.sub_const (oriented Z u v)
  have h (x : State n) : plainAction (initialLetter d) (wordUnit n) x = x := by
    simp [plainAction,wordUnit,letters]
  simpa only [plain_append,h,add_sub_cancel_left] using t

include o p l ne in
theorem vacuum_measure (hr : 0 ≤ D) (h : loops (seam U) (D*(n:ℝ)⁻¹^2))
    (g₀ : ready s B n K) (q : U ∈ patch (reference s.ε n) ((n:ℝ)⁻¹^4)) (x : State n)
    {e : ℝ} (c : price Z u v (wordRadius d D s) (x - oriented Z u v) ≤ 2*e) :
    ‖⟪plusKet n,x⟫_ℂ‖ ≤ Z.D.det.re * (zeroCost D B d.A^4*(n:ℝ)⁻¹^8*(2*e)) := by
  have t := measure_price o p l ne hr h g₀ q (x - oriented Z u v)
  rw [inner_sub_right,empty_graph o p l ne,sub_zero] at t
  exact t.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left c
    (by positivity)) (determinant_nonnegative o))

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.left_unit
#print axioms XuGap.MagneticGrid.Centered.empty_graph
#print axioms XuGap.MagneticGrid.Centered.exponential_vector
#print axioms XuGap.MagneticGrid.Centered.vacuum_budget
#print axioms XuGap.MagneticGrid.Centered.vacuum_measure

/-!
# The full signed four-column estimate from the price of the vector error
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1200000
variable {ι κ τ : Type} {H K V : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]

open XuGap.ActualFiniteSU2OverlapU01 (Config Site Slot linkMeasure)
open Submodule Filter Topology MeasureTheory
variable {n m k r K : ℕ} [NeZero n] {U : Config n} {B : ℝ} {s : Selection}
variable {d : Band U B} {Z : Reading d m} {u v : Fields n}
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000

variable (o : Ordered Z) (p : PairedRead d.F u v) (l : m+4 = 6*n^4)
    (ne : Z.D.det ≠ 0) {r D : ℝ}

variable {e : ℝ} {f g : Site n → ℝ} {L : List Stencil}

include o p l ne in
theorem measured_signal (hd : 0 ≤ D) (h : loops (seam U) (D*(n:ℝ)⁻¹^2))
    (g₀ : ready s B n K) (q : U ∈ patch (reference s.ε n) ((n:ℝ)⁻¹^4)) (norm : normalizedTest L)
    (pf : unitTest f) (pg : unitTest g) (small : stencilPrice L*shiftPrice D B*(n:ℝ)⁻¹ ≤ 1)
    (x : State n) (b : price Z u v (wordRadius d D s)
      (x - plainAction (initialLetter d) (leading U L f g) (oriented Z u v)) ≤
        (e*(14*leadingBudget d D s L^2))*(n:ℝ)^8) :
    ‖⟪plusKet n,x⟫_ℂ - Z.D.det * creationPair f g u (gridJ physicalJ u) v (gridJ physicalJ v)‖ ≤
      Z.D.det.re * fullBudget d D s L e := by
  obtain ⟨a⟩ := band_slope g₀ d q
  have c := measured_budget o p l ne hd h g₀ q _ b
  rw [inner_sub_right,←oriented_sum o p l ne,leading,fourColumns,
    twoPair_read o a p.left (graph_partner d p.left) p.right (graph_partner d p.right)] at c
  have t := ordered_estimate (reading_sign Z o)
    (stencil_polar (size_eight g₀) hd h d norm pf pg small
      p.left (graph_partner d p.left) p.right (graph_partner d p.right)
      p.un ((fieldJ_norm u).trans p.un) p.vn ((fieldJ_norm v).trans p.vn)) c
  rw [add_comm _ (_ - _),sub_add_cancel] at t
  exact t

theorem times_twenty_eight {e B Z D t : ℝ} (h : 1 ≤ B) (a : 0 ≤ e)
    (p : 0 ≤ D) (q : 0 < t) (u : Z^4*(14*B^2)*e ≤ r/8)
    {v w : ℝ} (x : v ≤ D * (Z^4*t⁻¹^8*(2*e))) (y : D * (r/2) ≤ w) :
    28*t^8 * v ≤ w := by
  have b : 1 ≤ B^2 := one_le_pow₀ h
  have c : 14 * Z^4 * e ≤ r/8 :=
    (show 14 * Z^4 * e = Z^4*(14*1)*e by ring).trans_le
      (le_trans (by gcongr) u)
  refine (mul_le_mul_of_nonneg_left x (by positivity : 0 ≤ 28*t^8)).trans (le_trans ?_ y)
  rw [show 28*t^8*(D*(Z^4*t⁻¹^8*(2*e))) = D * (4 * (14 * Z^4 * e)) by field_simp; ring]
  exact mul_le_mul_of_nonneg_left (by linarith only [c]) p

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.measured_signal
#print axioms XuGap.MagneticGrid.Centered.times_twenty_eight

/-!
# The same determinant cancels from the held unmarked and separated readings
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1200000
variable {ι κ τ : Type} {H K V : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]

open XuGap.ActualFiniteSU2OverlapU01 (Config Site Slot linkMeasure)
open Filter Topology MeasureTheory Submodule
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 5000

variable {m n k : ℕ} [NeZero n] [NeZero m]
variable {σ : HistoryScale} {t : PrimaryHistory}
variable {S : MagneticScales} {p : PatchChoice} {W R J r e : ℝ}
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
variable {v : Chosen p S σ.provider.ceiling σ.provider.a r J R e}
variable {w : VacuumTime S σ.provider.ceiling σ.provider.a r W}
variable {U V : Config S.n} {b : Micro S} {d : ℝ}
local instance (b : Micro S) : NeZero b.side := ⟨(micro_side b).ne'⟩
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
variable {a : 2 < m} {i j : FlatSite m}

variable {h : TaylorHistory t σ} {side : t.side t.depth = S.n} {Z : Chain b.side S.n}


variable {l : ℕ} {B D : ℝ} {s : Selection} {F : Band U B} {T : Reading F l}
variable {u y : Fields S.n} {L : List Stencil} {X Y : State S.n}

def twoPrices (T : Reading F l) (u y : Fields S.n) (D : ℝ) (s : Selection)
    (a : 2 < m) (i j : FlatSite m) (L : List Stencil) (e : ℝ) (X Y : State S.n) : Prop :=
  price T u y (wordRadius F D s) (X - oriented T u y) ≤ 2*e ∧
    price T u y (wordRadius F D s)
      (Y - plainAction (initialLetter F)
        (leading U L (sampleBox S.n (meshBox a i)) (sampleBox S.n (meshBox a j)))
        (oriented T u y)) ≤
      (e*(14*leadingBudget F D s L^2))*(S.n:ℝ)^8

theorem ratio_at (pD : 0 ≤ D) (loops₀ : loops (seam U) (D*(S.n:ℝ)⁻¹^2))
    (g : ready s B S.n k) (q : U ∈ patch (reference s.ε S.n) ((S.n:ℝ)⁻¹^4))
    (o : Ordered T) (pair : PairedRead F.F u y) (c : normalizedTest L)
    (small : stencilPrice L*shiftPrice D B*(S.n:ℝ)⁻¹ ≤ 1) (he : 0 ≤ e)
    (cap : remainderBudget F D s L * e ≤ (m:ℝ)⁻¹^8/8)
    (full : fullBudget F D s L e ≤ (m:ℝ)⁻¹^8/4)
    (stable : ∀ f : ℂ, ‖f‖ ≤ (m:ℝ)⁻¹^8/4 →
      (m:ℝ)⁻¹^8/2 < (modeRead (meshBox a i) (meshBox a j) u y + f).re)
    (cost : twoPrices T u y D s a i j L e X Y) :
    28*(S.n:ℝ)^8 * (⟪plusKet S.n,X⟫_ℂ).re ≤ (⟪plusKet S.n,Y⟫_ℂ).re := by
  obtain ⟨_,size,_,inj,_⟩ := native_pair s g F q
  rw [reading_size F T] at size
  have ne := injective_det T inj
  have vac := vacuum_measure o pair size ne pD loops₀ g q X cost.1
  have sig := measured_signal o pair size ne pD loops₀ g q c (sampled_cell a i _).2
    (sampled_cell a j _).2 small Y cost.2
  rw [creation_exact _ _ pair.left.2 pair.right.2] at sig
  have d₀ := determinant_nonnegative o
  obtain ⟨f,hf,match₀⟩ := signed_error (reading_sign T o) (by positivity : (0:ℝ) ≤ (m:ℝ)⁻¹^8/4)
    (sig.trans (mul_le_mul_of_nonneg_left full d₀))
  refine times_twenty_eight (leading_one F D s L) he d₀ (Nat.cast_pos.mpr S.hn) cap
    ((Complex.re_le_norm _).trans vac) ?_
  rw [match₀,Complex.mul_re,show T.D.det.im = 0 by rw [reading_sign T o,Complex.ofReal_im],
    zero_mul,sub_zero]
  exact mul_le_mul_of_nonneg_left (stable f hf).le d₀

def commonChart (h : TaylorHistory t σ) (side : t.side t.depth = S.n)
    (v : Chosen p S σ.provider.ceiling σ.provider.a r J R e)
    (a : 2 < m) (i j : FlatSite m) (q : U ∈ patch (center v.terminal) ((S.n:ℝ)⁻¹^4))
    (vac mark : State S.n) : Prop :=
  ∃ k : ℕ, ∃ L : List Stencil, ∃ x : ℝ,
    normalizedTest L ∧ shortList L S.x R ∧ stencilMass L ≤ J ∧
    let F := v.band q k (t.connected h.estimates side)
    ∃ l, ∃ T : Reading F l, Nonempty (Ordered T) ∧ ∃ u y, PairedRead F.F u y ∧
      ∃ X Y, vac = (Real.exp x:ℂ) • X ∧ mark = (↑(Real.exp x * S.weight):ℂ) • Y ∧
        twoPrices T u y p.D p.s a i j L e X Y

theorem chart_ratio {vac mark : State S.n} {q : U ∈ patch (center v.terminal) ((S.n:ℝ)⁻¹^4)}
    (g : StableMesh (σ:=σ) v a i j) (c : commonChart h side v a i j q vac mark) :
    28*(S.n:ℝ)^8*S.weight * (⟪plusKet S.n,vac⟫_ℂ).re ≤ (⟪plusKet S.n,mark⟫_ℂ).re := by
  obtain ⟨k,L,x,norm,path,mass,l,T,⟨o⟩,u,y,pair,X,Y,rfl,rfl,cost⟩ := c
  let rows := t.connected h.estimates side
  let F := v.band q k rows
  have proj := (chosen_projection v q k rows).1
  obtain ⟨_,short,full⟩ := mesh_budget F proj v.length path mass g.remainder (g.short L path mass)
  have cap := (mul_le_mul_of_nonneg_right (remainder_cap F p.D p.s proj mass) v.length.1).trans g.remainder
  have b := ratio_at p.p.le (p.loops _ U q) v.terminal.timed q o pair norm short v.length.1
    cap full ((g.every t side h k U q).2 u y pair) cost
  rw [inner_smul_right,inner_smul_right,Complex.re_ofReal_mul,Complex.re_ofReal_mul]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left b (mul_pos (Real.exp_pos x) S.weight_pos).le)
  ring

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.ratio_at
#print axioms XuGap.MagneticGrid.Centered.chart_ratio

/-!
# Both exact vector limits with the identical unmarked interaction
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1200000
variable {ι κ τ : Type} {H K V : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]

open XuGap.ActualFiniteSU2OverlapU01 (Config Site Slot linkMeasure)
open Filter Topology MeasureTheory Submodule
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 5000

variable {m n k : ℕ} [NeZero n] [NeZero m]
variable {σ : HistoryScale} {t : PrimaryHistory}
variable {S : MagneticScales} {p : PatchChoice} {W R J r e : ℝ}
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
variable {v : Chosen p S σ.provider.ceiling σ.provider.a r J R e}
variable {w : VacuumTime S σ.provider.ceiling σ.provider.a r W}
variable {U V : Config S.n} {b : Micro S} {d : ℝ}
local instance (b : Micro S) : NeZero b.side := ⟨(micro_side b).ne'⟩
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
variable {a : 2 < m} {i j : FlatSite m}

variable {h : TaylorHistory t σ} {side : t.side t.depth = S.n} {Z : Chain b.side S.n}


variable {l : ℕ} {B D : ℝ} {s : Selection} {F : Band U B} {T : Reading F l}
variable {u y : Fields S.n} {L : List Stencil} {X Y : State S.n}
variable {z : Increments S.n}

def unmarked (z : Increments S.n) (T : Reading F l) (u y : Fields S.n) (k : ℕ) :=
  plainAction (initialLetter F) (wordUnit S.n ++ extraSeries z.interaction k) (oriented T u y)

def marked (z : Increments S.n) (T : Reading F l) (u y : Fields S.n) (k : ℕ) :=
  plainAction (initialLetter F) (z.source k) (oriented T u y)

theorem joint_limit (pD : 0 ≤ D) (o : Ordered T) (pair : PairedRead F.F u y)
    (size : l+4 = 6*S.n^4) (ne : T.D.det ≠ 0)
    (c : NormalTerms F D s L (sampleBox S.n (meshBox a i)) (sampleBox S.n (meshBox a j)) z e)
    (small : e ≤ 1/2) :
    ∃ X Y, Tendsto (unmarked z T u y) atTop (𝓝 X) ∧
      Tendsto (marked z T u y) atTop (𝓝 Y) ∧ twoPrices T u y D s a i j L e X Y := by
  obtain ⟨X,hx,bx⟩ := vacuum_budget o pair size ne (wordRadius_nonneg pD F s) _ c.unmarked small
  obtain ⟨Y,hy,by₀⟩ := vector_budget o pair size ne pD (sampled_cell a i _).2
    (sampled_cell a j _).2 c small
  exact ⟨X,Y,hx,hy,bx,by₀⟩

theorem from_series {q : U ∈ patch (center v.terminal) ((S.n:ℝ)⁻¹^4)}
    (g : StableMesh (σ:=σ) v a i j) (h : TaylorHistory t σ) (side : t.side t.depth = S.n) (k : ℕ)
    (norm : normalizedTest L) (path : shortList L S.x R) (mass : stencilMass L ≤ J)
    (T : Reading (v.band q k (t.connected h.estimates side)) l) (o : Ordered T)
    (pair : PairedRead (v.band q k (t.connected h.estimates side)).F u y)
    (c : NormalTerms (v.band q k (t.connected h.estimates side)) p.D p.s L
      (sampleBox S.n (meshBox a i)) (sampleBox S.n (meshBox a j)) z e)
    (x : ℝ) (vac mark : State S.n)
    (u₀ : Tendsto (fun k => (Real.exp x:ℂ) • unmarked z T u y k) atTop (𝓝 vac))
    (u₂ : Tendsto (fun k => (↑(Real.exp x * S.weight):ℂ) • marked z T u y k) atTop (𝓝 mark)) :
    commonChart h side v a i j q vac mark := by
  let rows := t.connected h.estimates side
  let F := v.band q k rows
  obtain ⟨_,size,_,inj,_⟩ := native_pair p.s v.terminal.timed F q
  rw [reading_size F T] at size
  have small := (mesh_budget F (chosen_projection v q k rows).1 v.length path mass
    g.remainder (g.short L path mass)).1
  obtain ⟨X,Y,hx,hy,cost⟩ := joint_limit p.p.le o pair size (injective_det T inj) c small
  exact ⟨k,L,x,norm,path,mass,l,T,⟨o⟩,u,y,pair,X,Y,tendsto_nhds_unique u₀ (hx.const_smul _),
    tendsto_nhds_unique u₂ (hy.const_smul _),cost⟩

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.joint_limit
#print axioms XuGap.MagneticGrid.Centered.from_series
