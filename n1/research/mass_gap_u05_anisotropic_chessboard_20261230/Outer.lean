import StripBound.LinearEnds

/-! Slide either outer strip by an arbitrary amount without any change of price. -/
noncomputable section
namespace StripBound
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag LatticeDag.BoundsSplit
open scoped ComplexConjugate
open LatticeDag.FieldNodes
variable {o : Ops} {G : Points} {S : Schwinger}
variable {u v w z : Word} {p q : Mark} {f g : Test} {U V W : Label}
variable {a b t s δ ℓ ε : ℝ} {x y : E4} {j k m n : ℕ}
variable {θ : Fin 4 → Label → Label}
variable {F K : Packet}
variable {l l' : Word} {N M r : ℕ} {A : Finset Label} {h B X R κ : ℝ}
variable {tr : Trajectory} {D : Notes tr} {P : Budget D A}
variable {χ : Renormalization tr} {z₀ : MassLift.Scalar} {σ : Selection χ}
theorem Room.shifted (g : Room A h R κ r B t ℓ w) (k : κ ≤ 1) (a : ℝ) :
    Room A h R κ r B (t+a) ℓ (slide 0 a w) := by
  have v : Slab A R κ 0 t (t+ℓ) w := by
    exact ⟨g.labels,g.sep,g.time,fun j hj =>
      (g.space j (space_mem.mpr hj)).widen (by linarith) (by linarith)⟩
  have e := v.slide_by a
  refine ⟨e.labels,e.sep,?_,g.space.earlier _,?_,g.test.slide_by _ _⟩
  · exact (g.time.slide_own a).widen (by linarith) (by linarith)
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  obtain ⟨b,hb⟩ := g.short q hq
  exact ⟨b+a,(hb.slide_own a).widen (by linarith) (by linarith)⟩

theorem outer_pattern (e : Inputs χ z₀ D) (hw : EndAt t ℓ w) (a : Basic D w) :
    ∃ C, 0 ≤ C ∧ ∀ d, Pattern D ℓ (t+d) 1 (slide 0 d w) C := by
  classical
  let T := (w.map Prod.fst).toFinset
  have h : ∀ V ∈ T, V ∈ D.G := by
    intro V hv
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    exact a p hp
  obtain ⟨A,sub,f⟩ := enlarge e.conventions h
  obtain ⟨P⟩ := budget e f
  obtain ⟨s,B,κ,y,b,d,k,g⟩ := hw.room e.grid
    (fun p hp => sub (List.mem_toFinset.mpr (List.mem_map.mpr ⟨p,hp,rfl⟩))) P.r
  refine ⟨stripPrice P ℓ s B κ w.length,?_,fun z => ?_⟩
  · have z := zero_lt_one.trans_le (unit_large P s d k b)
    unfold stripPrice
    positivity
  have p := Room.pattern (P := P) (g.shifted k z) y e.grid.pos d k b
  simpa only [slide,List.length_map] using p

def sweep (ℓ : ℝ) (u : Word) (m : ℕ → Word) (v : Word) (k : ℕ) :=
  slide 0 (-(k*ℓ)) u ++ m k ++ slide 0 (k*ℓ) v

theorem two_ends (q : PointClauses S G o) (h : Conventions D)
    (m : ℕ → Word) (Y : ℕ → ℝ) (ℓ : ℝ)
    (a : ∀ u v, Basic D u → Basic D v → EndAt (-ℓ) ℓ u → EndAt 0 ℓ v →
      (∀ k, Ordered (sweep ℓ u m v k)) → Dominated Y (fun k => val S (sweep ℓ u m v k))) :
    ∀ u v, EndAt (-ℓ) ℓ u → EndAt 0 ℓ v → (∀ k, Ordered (sweep ℓ u m v k)) →
      Dominated Y (fun k => val S (sweep ℓ u m v k)) := by
  intro u v hu hv ho
  let m' := fun k : ℕ => m k ++ slide 0 (k*ℓ) v
  have f (w : Word) (k : ℕ) :
      frame (fun _ => []) m' (fun k => -(k*ℓ)) w k = sweep ℓ w m v k := by
    simp only [frame,List.nil_append,m',sweep,List.append_assoc]
  have g := frame_induction q h (fun _ => []) m' (fun k => -(k*ℓ)) Y (-ℓ) ℓ
  simp only [f] at g
  refine g (fun w hw h₁ z => ?_) _ hu ho
  let l := fun k : ℕ => slide 0 (-(k*ℓ)) w ++ m k
  have e (v : Word) (k : ℕ) :
      frame l (fun _ => []) (fun k => k*ℓ) v k = sweep ℓ w m v k := by
    simp only [frame,List.append_nil,l,sweep]
  have j := frame_induction q h l (fun _ => []) (fun k => k*ℓ) Y 0 ℓ
  simp only [e] at j
  exact j (fun v hv => a w v hw hv h₁) _ hv z

#print axioms StripBound.Room.shifted
#print axioms StripBound.outer_pattern
#print axioms StripBound.sweep
#print axioms StripBound.two_ends

end StripBound
end
