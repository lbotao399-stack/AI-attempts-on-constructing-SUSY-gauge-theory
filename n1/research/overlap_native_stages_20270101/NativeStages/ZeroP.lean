import NativeStages.Limits

/-! Null tuples of fields with arbitrary derivative lists descend on the same refinement, including empty spectator words. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open GoT LatticeGap
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.OneMap
open WeightTurn (window window_fixes window_dim)
open NativeDelay (truncate Rising window_small window_cap window_refl window_parity)
open NativeWindow LatticeDag.FieldNodes LatticeDag.Construct LatticeDag.Split LatticeOpen
open LatticeDag.NameList LatticeGap.Xi
namespace NativeStages

variable {tr : Trajectory} {i N n d k : ℕ} {m : ℕ → ℕ} {v : Label}
variable {R R' : Renormalization tr} {D : Notes tr}
variable {A : Finset Label} {w : BoundsSplit.Word} {δ ε M : ℝ}
variable {P : Programme} {X : LatticeGap.Xi.Auxiliary P}
  {o : Ordered.Fields P} {B : Notes P.tr}
variable {op : Selection P.R → Moves} {names : Names}
open LatticeDag.Xi

theorem zeroP (p : Tendsto m atTop atTop) (h : Recon.NullOnP X) :
    Recon.NullOnP (auxiliary X p) := by
  intro s q e z u v g d a l r f y
  have b := h (old P p s) q e z u v (convergence (X := X) (p := p) (s := s) u g) d
  let w (l r : BoundsSplit.Word) (f : Test) (j : Label × List (Fin 4)) :=
    l ++ (j.1,Recon.dirs j.2 f) :: r
  have t := b (fun l r k c => by
    have eq := Later.list d
      (A := fun j i N => corr0 (auxiliary X p) (s.p (q i)) (s.c (e N)) (w l r k j))
      (B := fun j i N => corr0 X (s.p (q i)) (s.c (e N)) (w l r k j))
      (fun j => on_zero X (p := p) s u e (w l r k j))
    exact eq.tiny (a l r k c)) l r f y
  have eq := Later.list d
    (A := fun j i N => (auxiliary X p).corr (s.p (q i)) (s.c (e N)) (w l r f j))
    (B := fun j i N => X.corr (s.p (q i)) (s.c (e N)) (w l r f j))
    (fun j => on_P X (p := p) s u e (w l r f j))
  exact eq.backwards.tiny t

end NativeStages

#print axioms NativeStages.zeroP
