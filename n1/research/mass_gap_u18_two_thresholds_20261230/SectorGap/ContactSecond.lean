import SectorGap.ContactKernel
import SectorGap.ContactPair

/-! # Two gluinos through total derivative order two -/

noncomputable section
open XuGap.ActualFiniteSU2OverlapU01 LatticeGap LatticeDag.Ordered
namespace SectorGap.LocalOrder

variable {n : ℕ} [NeZero n]

theorem two_rows (hn : 3 ≤ n) (i j : Slot n) (e : j.1 = i.1)
    (ds es : List (Fin 4)) (h : ds.length + es.length = 2) :
    Removed (fun U => row (spinDiffs U ds i) * row (spinDiffs U es j)) := by
  rcases ds with _|⟨μ,_|⟨ν,_|⟨σ,l⟩⟩⟩ <;>
    rcases es with _|⟨κ,_|⟨τ,_|⟨δ,r⟩⟩⟩ <;>
    simp only [List.length_cons,List.length_nil] at h <;> try omega
  · exact ⟨bounce τ κ * contact i j,fun U => by simp only [rows,right_two hn U κ τ i j e]⟩
  · exact ⟨-(bounce μ κ * contact i j),fun U => by simp only [rows,one_each hn U μ κ i j e]⟩
  · exact ⟨bounce μ ν * contact i j,fun U => by simp only [rows,left_two hn U μ ν i j e]⟩

theorem twice_differentiated (hn : 3 ≤ n) (x : Site n) (p q : Factor)
    (h : p.1.weight + q.1.weight ≤ 11) :
    Removed (fun U => factorAt U x p * factorAt U x q) := by
  rcases pair_cases x p q with z|⟨ds,es,i,j,a,b,rfl,rfl⟩
  · exact z
  simp only [Letter.weight] at h
  by_cases d : ds.length + es.length ≤ 1
  · exact gluinos (by omega) x i j a b ds es d
  exact two_rows hn (x,i,a) (x,j,b) rfl ds es (by omega)

end SectorGap.LocalOrder

#print axioms SectorGap.LocalOrder.two_rows
#print axioms SectorGap.LocalOrder.twice_differentiated
