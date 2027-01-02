import Cutoff.Separated
import YM.RG.Bounded

/-! # Fermion parity and native support of every unmixed and mixed field -/
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Fock Finset
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker InnerProductSpace

open YM.Lattice YM.CF.Lat YM.CF.Index.Section YM.CF.SU YM.CF.SU.Pair
open YM.CF.Cube YM.CF.Tulip YM.CF.Dial
variable {N : ℕ+}
open YM.CF.Spire YM.CF.Reed YM.CF.Scree
open Paper.FermionFiber
variable (U : GaugeField (N*2)) (x : Lattice N)
open Classical
variable (k : Lattice N) (t : Finset (Single N))
    (a : ∀ j : Single N, x = j.1.1 → j ∈ t)

include a
theorem mark_fine (l : Field) :
    Fine (Tset N) t (decide l.fermionic) (contactMark k (latticeField x U l)) := by
  have h (α : Fin 4) (c : Fin 3) := native_fine k (x,α,c) t a
  cases l with
  | bilinear u =>
    rw [mark_bilinear,plainBilinear,map_sum]
    simp only [Field.fermionic,decide_false]
    refine Fine.sumF _ _ fun α _ => ?_
    rw [map_sum]
    refine Fine.sumF _ _ fun β _ => ?_
    rw [map_sum]
    refine Fine.sumF _ _ fun c _ => ?_
    rw [map_smul,map_mul,generator_eq,generator_eq]
    exact ((h α c).grow (h β c)).scale _
  | strength ρ σ α =>
    rw [mark_strength,latticeField,map_sum]
    simp only [Field.fermionic,decide_true]
    refine Fine.sumF _ _ fun c _ => ?_
    rw [map_smul,generator_eq]
    exact (h α c).scale _

lemma mixture_fine (Z : Matrix Field Field ℂ)
    (v : ∀ l m, ¬ (l.fermionic ↔ m.fermionic) → Z l m = 0) (l : Field) :
    Fine (Tset N) t (decide l.fermionic)
      (∑ b, Z l b • contactMark k (latticeField x U b)) := by
  refine Fine.sumF _ _ fun b _ => ?_
  by_cases e : l.fermionic ↔ b.fermionic
  · have p : decide l.fermionic = decide b.fermionic := decide_eq_decide.mpr e
    rw [p]
    exact (mark_fine U x k t a b).scale _
  rw [v l b e,zero_smul]
  exact .empty _

end Paper.CutComparison
end

/-! ## Strict Euclidean time ordering removes every cross-contact -/
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Fock Finset
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker InnerProductSpace

open YM.Lattice YM.CF.Lat YM.CF.Index.Section YM.CF.SU YM.CF.SU.Pair
open YM.CF.Cube YM.CF.Tulip YM.CF.Dial
variable {N : ℕ+}
open YM.CF.Spire YM.CF.Reed YM.CF.Scree
open Paper.FermionFiber
variable (U : GaugeField (N*2)) {m : ℕ} (Z : Matrix Field Field ℂ)
    (l : Fin m → Field) (x : Fin m → Lattice N)
open Classical
variable (k : Lattice N) (d : ℝ) {f : SchwartzMap (Fin m → Space) ℂ} (h : TimeOrdered f)

lemma time_injective (h : TimeOrdered f) (w : f (fun j => position d (x j)) ≠ 0) :
    Function.Injective x := by
  have z : ∀ i j, i < j → position d (x j) 3 < position d (x i) 3 :=
    h.2 (subset_tsupport f (Function.mem_support.mpr w))
  intro i j e
  rcases lt_trichotomy i j with v|v|v
  · exact False.elim ((z i j v).ne (congrArg (fun x => position d x 3) e.symm))
  · exact v
  · exact False.elim ((z j i v).ne (congrArg (fun x => position d x 3) e))

include h in
theorem time_product :
    contactMark k (smeared Z l d f U) =
      ∑ y : Fin m → Lattice N, ((d:ℂ)^(4*m) * f (fun j => position d (y j))) •
        (List.ofFn fun j => ∑ b, Z (l j) b • contactMark k (latticeField (y j) U b)).prod := by
  rw [smeared,map_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [map_smul]
  by_cases w : f (fun j => position d (y j)) = 0
  · rw [w,mul_zero,zero_smul,zero_smul]
  rw [separated_marks U Z l y k (time_injective y d h w)]

lemma fine_prod {t : Finset (Single N)} (w : Fin m → FC (Single N))
    (q : ∀ i, Fine (Tset N) t (decide (l i).fermionic) (w i)) :
    Fine (Tset N) t ((List.ofFn fun i => decide (l i).fermionic).foldr Bool.xor false)
      (List.ofFn w).prod := by
  induction m with
  | zero => simp only [List.ofFn_zero,List.foldr_nil,List.prod_nil]; exact .one
  | succ m ih =>
    simp only [List.ofFn_succ,List.foldr_cons,List.prod_cons]
    exact (q 0).grow (ih (fun i => l i.succ) (fun i => w i.succ) (fun i => q _))

include h in
theorem time_fine (t : Finset (Single N))
    (v : ∀ r b, ¬ (r.fermionic ↔ b.fermionic) → Z r b = 0)
    (a : ∀ y : Fin m → Lattice N, f (fun j => position d (y j)) ≠ 0 →
      ∀ i, ∀ j : Single N, y i = j.1.1 → j ∈ t) :
    Fine (Tset N) t ((List.ofFn fun i => decide (l i).fermionic).foldr Bool.xor false)
      (contactMark k (smeared Z l d f U)) := by
  rw [time_product U Z l k d h]
  refine Fine.sumF _ _ fun y _ => ?_
  by_cases w : f (fun j => position d (y j)) = 0
  · rw [w,mul_zero,zero_smul]; exact .empty _
  apply Fine.scale
  apply fine_prod l
  exact fun i => mixture_fine U (y i) k t (a y w i) Z v _

end Paper.CutComparison
end

/-! ## The nonlinear gauge dependence gives a bounded measurable native mark -/
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Fock Finset
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker InnerProductSpace

open YM YM.RG Module
variable {V X E : Type*} [MeasurableSpace X] [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E]

theorem tame_envelope {f : X → V} (h : Tame f) (L : V →ₗ[ℂ] E) :
    Envelope (fun x => L (f x)) := by
  let b := finBasis ℂ V
  have a := fun i => h (b.coord i)
  choose C q using fun i => (a i).2
  have e : (fun x => L (f x)) = fun x => ∑ i, b.coord i (f x) • L (b i) :=
    funext (Tame.expand f L)
  rw [e]
  refine ⟨?_, ∑ i, C i * ‖L (b i)‖, fun x => ?_⟩
  · exact Finset.measurable_sum _ fun i _ => (a i).1.smul measurable_const
  exact (norm_sum_le ..).trans (sum_le_sum fun i _ =>
    (norm_smul_le ..).trans (mul_le_mul_of_nonneg_right (q i x) (norm_nonneg _)))

open YM.Lattice YM.CF.Lat YM.CF.Index.Section YM.CF.SU YM.CF.SU.Pair
open YM.CF.Cube YM.CF.Tulip YM.CF.Dial
variable {N : ℕ+}
open YM.CF.Spire YM.CF.Reed YM.CF.Scree
open Paper.FermionFiber

local instance letterMeas (I : Type*) [Fintype I] [DecidableEq I] : MeasurableSpace (Op I) := borel _
local instance letterBorel (I : Type*) [Fintype I] [DecidableEq I] : BorelSpace (Op I) := ⟨rfl⟩

theorem mark_envelope (k : Lattice N) {m : ℕ} (Z : Matrix Field Field ℂ) (l : Fin m → Field)
    (d : ℝ) (f : (Fin m → Space) → ℂ) :
    Envelope (fun U : GaugeField (N*2) => contactMark k (smeared Z l d f U)) :=
  tame_envelope (smeared_smooth Z l d f).tame (contactMark k)

end Paper.CutComparison
end

/-! ## Every endpoint of the field-strength plaquette lies in the mark region -/
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Fock Finset
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker InnerProductSpace

open YM.Lattice YM.CF.Lat YM.CF.Index.Section YM.CF.SU YM.CF.SU.Pair
open YM.CF.Cube YM.CF.Tulip YM.CF.Dial
variable {N : ℕ+}
open YM.CF.Spire YM.CF.Reed YM.CF.Scree
open YM YM.CF.Skye Paper.FermionFiber
open Classical
attribute [local instance] letterMeas letterBorel
variable {m : ℕ} (Z : Matrix Field Field ℂ) (l : Fin m → Field) (d : ℝ)
variable (f : (Fin m → Space) → ℂ)

/-- The gauge endpoints read by a nonzero summand. The fermion site is represented by its node. -/
def markRegion (N : ℕ+) : Support (More N) :=
  univ.filter fun z => ∃ y : Fin m → Lattice N,
    f (fun j => position d (y j)) ≠ 0 ∧ ∃ i, z = node (y i) ∨
      ∃ ρ σ α, Z (l i) (.strength ρ σ α) ≠ 0 ∧
        (z = node (y i) + step ρ ∨ z = node (y i) + step σ ∨
          z = node (y i) + step ρ + step σ)

variable (y : Fin m → Lattice N) (w : f (fun j => position d (y j)) ≠ 0)
    (i : Fin m)
include w

lemma mark_node : node (y i) ∈ markRegion Z l d f N :=
  mem_filter.mpr ⟨mem_univ _,y,w,i,Or.inl rfl⟩

lemma mark_plaquette (U V : Pane N) (p : Agrees (markRegion Z l d f N) U V)
    (ρ σ α : Fin 4) (z : Z (l i) (.strength ρ σ α) ≠ 0) :
    plaquette ((configuration _).symm U) (fineSite (y i)) ρ σ =
      plaquette ((configuration _).symm V) (fineSite (y i)) ρ σ := by
  let x := node (y i)
  let S := markRegion Z l d f N
  have a : x ∈ S := mark_node Z l d f y w i
  have b : x + step ρ ∈ S := mem_filter.mpr ⟨mem_univ _,y,w,i,Or.inr ⟨ρ,σ,α,z,Or.inl rfl⟩⟩
  have c : x + step σ ∈ S := mem_filter.mpr ⟨mem_univ _,y,w,i,Or.inr ⟨ρ,σ,α,z,Or.inr (Or.inl rfl)⟩⟩
  have e : x + step ρ + step σ ∈ S :=
    mem_filter.mpr ⟨mem_univ _,y,w,i,Or.inr ⟨ρ,σ,α,z,Or.inr (Or.inr rfl)⟩⟩
  have e' : x + step σ + step ρ ∈ S := by rw [add_right_comm]; exact e
  have g (u : Site (More N)) (j : Fin 4) (r : u ∈ S) (t : u + step j ∈ S) :
      (configuration _).symm U (u,j) = (configuration _).symm V (u,j) :=
    congrArg ofE (p (u,j) r t)
  rw [← node_is,plaquette,plaquette,g x ρ a b,g x σ a c]
  erw [g _ σ b e,g _ ρ c e']
  rfl

end Paper.CutComparison
end

/-! ## The initial evaluation satisfies the three native mark conditions -/
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Fock Finset
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker InnerProductSpace

open YM.Lattice YM.CF.Lat YM.CF.Index.Section YM.CF.SU YM.CF.SU.Pair
open YM.CF.Cube YM.CF.Tulip YM.CF.Dial
variable {N : ℕ+}
open YM.CF.Spire YM.CF.Reed YM.CF.Scree
open YM YM.CF.Skye Paper.FermionFiber
open Classical
attribute [local instance] letterMeas letterBorel
variable {m : ℕ} (Z : Matrix Field Field ℂ) (l : Fin m → Field) (d : ℝ)
variable (f : (Fin m → Space) → ℂ)

/-- The value on the original draw. The second pane of a native mark is unused at this end. -/
def rootEvaluation (N : ℕ+) (V : Pane N) : FC (Single N) :=
  contactMark (opposite N) (smeared Z l d f ((configuration _).symm V))

lemma root_envelope : RG.Envelope (rootEvaluation Z l d f N) := by
  obtain ⟨a,c,b⟩ := mark_envelope (opposite N) Z l d f
  exact ⟨a.comp (configuration _).symm.measurable,c,fun _ => b _⟩

lemma root_local : LocalOn (markRegion Z l d f N) (rootEvaluation Z l d f N) := by
  intro U V p
  unfold rootEvaluation
  apply congrArg (contactMark _)
  unfold smeared
  refine sum_congr rfl fun y _ => ?_
  by_cases w : f (fun j => position d (y j)) = 0
  · rw [w,mul_zero,zero_smul,zero_smul]
  apply congrArg (_ • ·)
  unfold insertion
  apply congrArg List.prod
  apply List.ofFn_inj.mpr
  funext i
  refine sum_congr rfl fun b _ => ?_
  by_cases z : Z (l i) b = 0
  · rw [z,zero_smul,zero_smul]
  cases b with
  | bilinear => rfl
  | strength ρ σ α =>
    simp only [latticeField,fieldStrength,mark_plaquette Z l d f y w i U V p ρ σ α z]

theorem root_conditions (g : SchwartzMap (Fin m → Space) ℂ) (h : TimeOrdered g)
    (v : ∀ r b, ¬ (r.fermionic ↔ b.fermionic) → Z r b = 0)
    (t : Finset (Single N)) (e : ∀ i : Single N, node i.1.1 ∈ markRegion Z l d g N → i ∈ t) :
    RG.Envelope (rootEvaluation Z l d g N) ∧
      LocalOn (markRegion Z l d g N) (rootEvaluation Z l d g N) ∧
      ∀ V, Fine (Tset N) t ((List.ofFn fun i => decide (l i).fermionic).foldr Bool.xor false)
        (rootEvaluation Z l d g N V) := by
  refine ⟨root_envelope Z l d g,root_local Z l d g,fun V => time_fine _ Z l _ d h t v ?_⟩
  intro y w i j q
  apply e
  rw [← q]
  exact mark_node Z l d g y w i

end Paper.CutComparison
end

/-! ## Exact difference of the target correlation and the native marked integral -/
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Fock Finset
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker InnerProductSpace

open YM YM.Lattice YM.Wilson YM.CF.Lat YM.CF.Tulip YM.CF.Dial YM.CF.Cube YM.CF.Brace YM.CF.Paige
open YM.CF.Phase YM.CF.Peaks YM.CF.Spire YM.CF.Vault YM.CF.Scree YM.CF.Skye
open Paper.FermionFiber
variable {m B L : Side} {j : ℕ} {ho : Odd L.val} {Y : Pricing j L ho (Thread j)} {e : ℝ}
variable (P : Grasp Y B e)
open YM.WilsonStartup YM.CF.Vale
variable {t : ℝ} (r : t ≤ 1/480) (A : RG.Clip) (β : ℝ)
open Classical
include r

theorem marked_correlation (p : 0 < t) {c : SU2 → ℝ} (h : IsCutoff c)
    {s : ℝ} (u : ∀ g, size g ≤ s → c g = 1) (b : t ≤ s)
    (lβ : 0 ≤ β) (dA : A.direct ≤ 1) (R : GramM (mid m B)) (L' : Loom (mid m B))
    {k : ℕ} (Z : Matrix Field Field ℂ) (l : Fin k → Field)
    (d : ℝ) (f : (Fin k → Space) → ℂ)
    (n : FineFace (mid m B) → ℕ) (w : Function.Injective n) :
    let S := fun V : Config SU.group (Domain m B) => β *
      (((Wilson.energy (G:=SU.group) (n:=Domain m B) V -
        ∑ p : FineFace (mid m B), Design.bulk A * WilsonStartup.residual SU.group (n:=Domain m B) p V) +
      (Wilson.energy (G:=SU.group) (n:=Domain m B) (Reef.echo V) -
        ∑ p : FineFace (mid m B), Design.bulk A *
          WilsonStartup.residual SU.group (n:=Domain m B) p (Reef.echo V))) / 2)
    let O := smeared (N:=mid m B) Z l d f
    (∀ᵐ W ∂city (mid m B), denZ R P L' W =
      if ∀ p, SU.group.chord (YM.Lattice.faceValue W.1 p) ≤ t then
        Complex.exp (-(S W.1:ℂ)) • changeM P W.1 babyM else 0) →
    Integrable (fun W => beamZ (mid m B) (acts
        (rootEvaluation Z l d f _ W.1) (denZ R P L' W))) (city (mid m B)) ∧
    0 < partitionZ R P L' ∧
    latticeCorrelation (N:=mid m B) d β c Z l f - (∫ W, beamZ (mid m B) (acts
        (rootEvaluation Z l d f _ W.1) (denZ R P L' W)) ∂city (mid m B)) / partitionZ R P L' =
      ∑ y, let F := univ.filter fun i => n i < n y
        increment β c t O F y - actionIncrement β c t (β * Design.bulk A) O F y := by
  intro S O a
  have v := correlation_difference P r A β p h u b lβ dA R L' Z l d f n w a
  have e (W : Orbit (mid m B)) :
      beamZ (mid m B) (acts (rootEvaluation Z l d f _ W.1) (denZ R P L' W)) =
      beamZ (mid m B) (acts
        (orderedAction (opposite _) (O ((configuration _).symm W.1))) (denZ R P L' W)) :=
    mark_read ..
  simp_rw [e]
  exact v

end Paper.CutComparison
end
