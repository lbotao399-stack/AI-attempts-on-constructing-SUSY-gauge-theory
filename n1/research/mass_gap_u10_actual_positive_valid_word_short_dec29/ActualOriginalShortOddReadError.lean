import XuGap.ActualOriginalOddShortCumulant
noncomputable section
open Filter Topology
namespace XuGap
/-- Original (11), (26)–(30) specialize to two odd labels. The only
nonzero connected partition is the whole pair; note the original
uncentered physical word on the left and the free word on the right. -/
theorem actualOriginalShortOddTwo_error (phys conn raw flat free:ℂ)
    (r0 r1 r2 r3:ℝ)
    (h0:‖phys-conn‖≤r0) (h1:‖conn-raw‖≤r1)
    (h2:‖raw-flat‖≤r2) (h3:‖flat-free‖≤r3):
    ‖phys-free‖≤r0+r1+r2+r3:=by
  calc
    ‖phys-free‖=‖((phys-conn)+(conn-raw))+(raw-flat)+(flat-free)‖:=by ring_nf
    _≤‖((phys-conn)+(conn-raw))+(raw-flat)‖+‖flat-free‖:=norm_add_le _ _
    _≤(‖(phys-conn)+(conn-raw)‖+‖raw-flat‖)+‖flat-free‖:=
      add_le_add_right (norm_add_le _ _) _
    _≤((‖phys-conn‖+‖conn-raw‖)+‖raw-flat‖)+‖flat-free‖:=
      add_le_add_right (add_le_add_right (norm_add_le _ _) _) _
    _≤r0+r1+r2+r3:=by linarith
/-- Original signed connected numbers from (11) on four labels,
each pair in its own fixed ordered partition. Apply the three actual
source comparison bounds to the actual whole/four and each pair;
the six pair slots may coincide as actual label sets but are not
independently refitted. -/
theorem actualOriginalShortOddFour_error
    (phys free conn4 raw4 flat4 free4:ℂ)
    (conn raw flat freePair:Fin 6→ℂ) (sgn:Fin 3→ℂ)
    (r0 r1 r2 r3 r:ℝ)
    (hr:0≤r) (he:0≤r1+r2+r3)
    (hsgn:∀ i,‖sgn i‖≤1) (hfree:∀ i,‖freePair i‖≤r)
    (hPhys:‖phys-(conn4+∑ i:Fin 3,sgn i*conn (⟨2*i.val,by omega⟩:Fin 6)*conn (⟨2*i.val+1,by omega⟩:Fin 6))‖≤r0)
    (hFree:free=free4+∑ i:Fin 3,sgn i*freePair (⟨2*i.val,by omega⟩:Fin 6)*freePair (⟨2*i.val+1,by omega⟩:Fin 6))
    (h1:∀ i,‖conn i-raw i‖≤r1) (h2:∀ i,‖raw i-flat i‖≤r2)
    (h3:∀ i,‖flat i-freePair i‖≤r3)
    (h14:‖conn4-raw4‖≤r1) (h24:‖raw4-flat4‖≤r2)
    (h34:‖flat4-free4‖≤r3):
    ‖phys-free‖≤r0+(r1+r2+r3)+3*((r1+r2+r3)*(2*r+(r1+r2+r3))):=by
  let e:=r1+r2+r3
  let C:=conn4+∑ i:Fin 3,sgn i*conn (⟨2*i.val,by omega⟩:Fin 6)*conn (⟨2*i.val+1,by omega⟩:Fin 6)
  have hEdge(i:Fin 6):‖conn i-freePair i‖≤e:=by
    have k:=actualOriginalShortOddTwo_error (conn i) (conn i) (raw i) (flat i) (freePair i)
      0 r1 r2 r3 (by simp) (h1 i) (h2 i) (h3 i)
    simpa only [zero_add,e] using k
  have h4:‖conn4-free4‖≤e:=by
    have k:=actualOriginalShortOddTwo_error conn4 conn4 raw4 flat4 free4
      0 r1 r2 r3 (by simp) h14 h24 h34
    simpa only [zero_add,e] using k
  have hC:‖C-free‖≤e+3*(e*(2*r+e)):=by
    rw [hFree]
    exact actualOriginalOddShortFourCumulant_error conn freePair conn4 free4 sgn hsgn r e hr he hEdge hfree h4
  calc
    ‖phys-free‖=‖(phys-C)+(C-free)‖:=by ring_nf
    _≤‖phys-C‖+‖C-free‖:=norm_add_le _ _
    _≤r0+(e+3*(e*(2*r+e))):=add_le_add hPhys hC
    _=r0+(r1+r2+r3)+3*((r1+r2+r3)*(2*r+(r1+r2+r3))):=by dsimp [e];ring
#print axioms actualOriginalShortOddTwo_error
#print axioms actualOriginalShortOddFour_error
end XuGap
