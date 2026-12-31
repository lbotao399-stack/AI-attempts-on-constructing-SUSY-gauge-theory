import FieldBasis.Responses
import FieldBasis.Extension

/-! # Reduction of every spectator slot -/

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

/-! A reduction for every spectator in an ordered word -/

open LatticeGap.Xi (tests Word SepA partialT)
open LatticeDag.Xi LatticeDag.Ordered LatticeDag.FieldNodes
variable {P₀ : Programme} {A : Renormalization P₀.tr} {s : Selection P₀.R}
variable {C : Fin 4 → Label} {δ : Module.End ℂ Label}
variable {f g h : Test} {l u w : Word Label} {z : ℂ}


def reduced (q : ℕ → Module.End ℂ Label) (l : Word Label) : Prop :=
  ∀ p ∈ l, elementary q p.1

theorem reduced_end (a : reduced q l) (v : elementary q V) (f : Test) :
    reduced q (l ++ [(V,f)]) := by
  intro p hp
  rcases List.mem_append.mp hp with u|u
  · exact a p u
  obtain rfl := List.mem_singleton.mp u
  exact v

theorem spectators (sp : Splits q) {B : ℕ → ℕ → Word Label → ℂ}
    (lin : ∀ i N, B i N ∈ responses)
    (p : ∀ l, reduced q l → Plateau g h (tests l) → Tiny fun i N => B i N l)
    (w : Word Label) (t : Plateau g h (tests w)) : Tiny fun i N => B i N w := by
  suffices ∀ w l, reduced q l → Plateau g h (tests (l ++ w)) →
      Tiny fun i N => B i N (l ++ w) from this w [] (by simp [reduced]) t
  intro w
  induction w with
  | nil =>
    intro l r a
    simp only [List.append_nil] at a ⊢
    exact p l r a
  | cons x w ih =>
    obtain ⟨V,f⟩ := x
    intro l r
    let Good (X : Label) := ∀ t : Test, Plateau g h (tests (l ++ (X,t)::w)) →
      Tiny fun i N => B i N (l ++ (X,t)::w)
    suffices Good V from this f
    apply elementary_induction sp
    · intro U u t v
      simpa only [List.append_assoc,List.singleton_append] using
        ih _ (reduced_end r u t) (by simpa only [List.append_assoc,List.singleton_append] using v)
    · intro t _
      apply (Split.Tiny.zero).congr
      intro i N
      simpa only [zero_smul,zero_mul] using ((lin i N).2.1 l w t 0 0).symm
    · intro X Y a b t v
      have k := (a t (plate_right v X (Set.Subset.refl _))).add
        (b t (plate_right v Y (Set.Subset.refl _)))
      exact k.congr fun i N => ((lin i N).1 l w t X Y).symm
    · intro c X a t v
      have k := Split.Tiny.smul (a t (plate_right v X (Set.Subset.refl _))) c
      exact k.congr fun i N => ((lin i N).2.1 l w t c X).symm
    intro μ X a t v
    have k := (a (dt μ t) (plate_right v X (dt_supp μ t))).neg
    exact k.congr fun i N => ((lin i N).2.2 l w t μ X).symm

/-! Ward residual and its multilinearity on spectators -/

open LatticeGap.Xi (tests Word SepA partialT)
open LatticeDag.Xi LatticeDag.Ordered LatticeDag.FieldNodes
variable {P₀ : Programme} {A : Renormalization P₀.tr} {s : Selection P₀.R}
variable {C : Fin 4 → Label} {δ : Module.End ℂ Label}
variable {f g h : Test} {l u w : Word Label} {z : ℂ}


def residual (A : Renormalization P₀.tr) (s : Selection P₀.R) (C : Fin 4 → Label)
    (V W : Label) (g h : Test) (z : ℂ) (i N : ℕ) (w : Word Label) : ℂ :=
  flux A s C V g h w i N -
    (corrAO A (s.p i) (s.c N) ((W,g)::w) + z * corrAO A (s.p i) (s.c N) w)

theorem residual_mem (a : Compatible A) (s : Selection P₀.R) (C : Fin 4 → Label)
    (V W : Label) (g h : Test) (z : ℂ) (i N : ℕ) :
    residual A s C V W g h z i N ∈ responses :=
  sub_mem (flux_mem a s C V g h i N) (add_mem
    (corr_mem a (s.p i) (s.c N) [(W,g)]) (Submodule.smul_mem _ z (corr_plain a _ _)))

def reading (A : Renormalization P₀.tr) (s : Selection P₀.R) (C : Fin 4 → Label)
    (V W : Label) (g : Test) (z : ℂ) : Prop :=
  ∀ (h : Test) (w : Word Label), Plateau g h (tests w) →
    Tiny fun i N => residual A s C V W g h z i N w

def readingOn (q : ℕ → Module.End ℂ Label) (A : Renormalization P₀.tr)
    (s : Selection P₀.R) (C : Fin 4 → Label) (V W : Label) (g : Test) (z : ℂ) : Prop :=
  ∀ (h : Test) (w : Word Label), reduced q w → Plateau g h (tests w) →
    Tiny fun i N => residual A s C V W g h z i N w

theorem reading_iff (sp : Splits q) (a : Compatible A) :
    reading A s C V W g z ↔ readingOn q A s C V W g z :=
  ⟨fun v h w _ => v h w,fun v h w => spectators sp (residual_mem a s C V W g h z) (v h) w⟩

theorem reading_empty (p : reading A s C V W g z) (k : Plateau g h []) :
    Tiny fun i N => flux A s C V g h [] i N - z := by
  refine (p h [] k).congr fun i N => ?_
  rw [residual,corrAO_nil (P := P₀),corrAO_single (P := P₀),mul_one,zero_add]

theorem empty_unique {x y : ℂ} {F : ℕ → ℕ → ℂ}
    (p : Tiny fun i N => F i N - x) (r : Tiny fun i N => F i N - y) : x = y :=
  sub_eq_zero.mp (tiny_const (c := x-y) ((r.add p.neg).congr (fun _ _ => by ring)))

/-! Addition, scaling and differentiation in the marked position -/

open LatticeGap.Xi (tests Word SepA partialT)
open LatticeDag.Xi LatticeDag.Ordered LatticeDag.FieldNodes
variable {P₀ : Programme} {A : Renormalization P₀.tr} {s : Selection P₀.R}
variable {C : Fin 4 → Label} {δ : Module.End ℂ Label}
variable {f g h : Test} {l u w : Word Label} {z : ℂ}

variable {X Y : Label} {r : ℂ}


theorem flux_add (A : Renormalization P₀.tr) (s : Selection P₀.R) (C : Fin 4 → Label)
    (V X : Label) (g h : Test) (w : Word Label) (i N : ℕ) :
    flux A s C (V+X) g h w i N = flux A s C V g h w i N + flux A s C X g h w i N := by
  unfold flux
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun μ _ =>
    slot_add A (s.p i) (s.c N) [(C μ,partialT μ h)] w g V X

theorem flux_mul (A : Renormalization P₀.tr) (s : Selection P₀.R) (C : Fin 4 → Label)
    (r : ℂ) (V : Label) (g h : Test) (w : Word Label) (i N : ℕ) :
    flux A s C (r • V) g h w i N = r * flux A s C V g h w i N := by
  unfold flux
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun μ _ =>
    slot_mul A (s.p i) (s.c N) [(C μ,partialT μ h)] w g r V

theorem flux_D (a : Compatible A) (s : Selection P₀.R) (C : Fin 4 → Label)
    (ν : Fin 4) (V : Label) (g h : Test) (w : Word Label) (i N : ℕ) :
    flux A s C (D ν V) g h w i N = -flux A s C V (dt ν g) h w i N := by
  unfold flux
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun μ _ =>
    slot_der a (s.p i) (s.c N) [(C μ,partialT μ h)] w g ν V

theorem reading.add (p : reading A s C V W g z) (b : reading A s C X Y g r) :
    reading A s C (V+X) (W+Y) g (z+r) := by
  intro h w t
  refine ((p h w t).add (b h w t)).congr fun i N => ?_
  have k := slot_add A (s.p i) (s.c N) [] w g W Y
  simp only [List.nil_append] at k
  simp only [residual,flux_add,k]
  ring

theorem reading.mul (r : ℂ) (p : reading A s C V W g z) :
    reading A s C (r • V) (r • W) g (r * z) := by
  intro h w t
  refine (Split.Tiny.smul (p h w t) r).congr fun i N => ?_
  have k := slot_mul A (s.p i) (s.c N) [] w g r W
  simp only [List.nil_append] at k
  simp only [residual,flux_mul,k]
  ring

theorem reading.der (a : Compatible A) (p : reading A s C V W (dt μ g) z) :
    reading A s C (D μ V) (D μ W) g (-z) := by
  intro h w t
  refine (p h w (plate_left t (dt_supp μ g))).neg.congr fun i N => ?_
  have k := slot_der a (s.p i) (s.c N) [] w g μ W
  simp only [List.nil_append] at k
  simp only [residual,flux_D a,k]
  ring

theorem reading.zero (A : Renormalization P₀.tr) (s : Selection P₀.R) (C : Fin 4 → Label)
    (g : Test) : reading A s C 0 0 g 0 := by
  intro h w _
  refine Split.Tiny.zero.congr fun i N => ?_
  have k := slot_zero A (s.p i) (s.c N) [] w g
  have e := flux_mul A s C 0 0 g h w i N
  simp only [zero_smul,zero_mul] at e
  simp only [List.nil_append] at k
  simp only [residual,e,k,zero_mul,add_zero,sub_zero]

#print axioms FieldBasis.reduced
#print axioms FieldBasis.reduced_end
#print axioms FieldBasis.spectators
#print axioms FieldBasis.residual
#print axioms FieldBasis.residual_mem
#print axioms FieldBasis.reading
#print axioms FieldBasis.readingOn
#print axioms FieldBasis.reading_iff
#print axioms FieldBasis.reading_empty
#print axioms FieldBasis.empty_unique
#print axioms FieldBasis.flux_add
#print axioms FieldBasis.flux_mul
#print axioms FieldBasis.flux_D
#print axioms FieldBasis.reading.add
#print axioms FieldBasis.reading.mul
#print axioms FieldBasis.reading.der
#print axioms FieldBasis.reading.zero

end FieldBasis
end
