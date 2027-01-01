import ChargeLimit.ConditionalClover
import ChargeLimit.LeafSpin

/-! Integrated one-letter response with the actual coarse overlap matrix and arbitrary Grassmann probe. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Thermal

open Laplace (action prefactor mean partition heat rate Vanishes)
open TreeHaar (Free fill)
open Haar (law)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β ε κ : ℝ}

namespace Model
open Tree (Tangent)
open Forest (optimum)
open Laplace (point Ambient)
open Haar (Edge)
variable {P : ℝ → GaugeField N} {A : Tree.Links N} {D : Tree.Links (N*2)}

open Whitney (Sites)
variable (x : Sites N) (α : Fin 4) (φ : Grassmann N →ₗ[ℂ] ℂ)

lemma letter (hc : IsCutoff c) (k : Tangent P A) (p : Component N) :
    ContinuousAt (fun t => φ (Center.row (overlap (opposite N) (P t)) p)) 0 := by
  have h := (velocity k).letter hc φ p
  simpa only [Center.operator,path,TreeHaar.product] using h

lemma contracted (hc : IsCutoff c) (hP : Smooth P) (k : Tangent P A) (s : Fin 4) (a : Fin 3) :
    Reads c P (fun _ U => Adapter.contracted (Adapter.physical U x) α s a)
      (Adapter.contracted (Tree.field A x) α s a) := by
  simp only [Adapter.contracted]
  exact Reads.sum fun i => Reads.sum fun j =>
    (physical_read x i j a hc hP k).mul_const _

theorem spin_read (hc : IsCutoff c) (hP : Smooth P) (k : Tangent P A) :
    Reads c P (fun _ U => φ (Adapter.spin (Adapter.physical U x) (Center.operator U) x α))
      (φ (Adapter.spin (Tree.field A x) (Center.operator 1) x α)) := by
  have h (a : Fin 3) (s : Fin 4) := (contracted x α hc hP k s a).coarse
    (fun V => φ (Center.row (overlap (opposite N) V) (x,s,a))) (letter φ hc k _)
  have he : P 0 = fermionLinks (1:GaugeField (N*2)) := k.cold.trans (Optimum.trivial N).symm
  simp only [he] at h
  simp only [Adapter.spin,map_sum,map_smul,smul_eq_mul]
  exact Reads.sum fun a => Reads.sum fun s => h a s

theorem spin_row (hc : IsCutoff c) (hP : Smooth P) (k : Tangent P A) :
    Reads c P (fun β U => φ ((4/(β:ℂ)) • Equation.spinRow β x α U))
      (φ (-Adapter.spin (Tree.field A x) (Center.operator 1) x α)) := by
  rw [map_neg,← neg_one_mul]
  apply ((spin_read x α φ hc hP k).const_mul (-1)).congr
  intro β hb U hn
  have hr := (wilsonFamily N β hc).regular U hn
  rw [Adapter.spin_normalized hb.ne' _ _ hr,map_neg,neg_one_mul]

end Model

end ChargeLimit.Thermal
