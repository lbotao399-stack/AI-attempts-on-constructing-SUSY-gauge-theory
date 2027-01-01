# From one plaquette to the integer index

## The initial estimate

On a finite site type with commuting shifts $s_i$, put
$$
d_{ij}(x)=\|F(U_i(x)U_j(s_i x))-F(U_j(x)U_i(s_j x))\|
$$
for the two-dimensional unitary representation $F$. This is [exactly the defect](LatticeLinks/Plaquette.lean) used in the shared statements. On the original torus, multiplying the difference on the right by the inverse of its second path gives the norm of $1$ minus the plaquette. Nonzero gauge density gives the strict $1/120$ estimate for $i<j$ by [actual_plaquette_admitted](../mass_gap_u01_admitted_spectral_20261228/ActualU1GaugeAdmissionU01.lean). Reversing the order preserves the norm. Equal directions give zero. Hence the closed bound holds for every ordered pair [at the original field](LatticeLinks/Support.lean).

## Construction at each intermediate step

In direction $\mu$ set the three successive longitudinal links to $1,1,U_\mu(x)$. At row $k=0,1,2$ and in direction $i\ne\mu$, use the [normalized affine segment](../overlap_affine_links_20270101/) at $t=k/3$ between
$$
 U_i(x)\quad\text{and}\quad U_\mu(x) U_i(s_\mu x) U_\mu(s_i x)^{-1}.
$$
The separation of these endpoints is $d_{\mu i}(x)$. In a transverse two-link product, intermediate transports cancel. The two final transports agree because the original shifts commute. The upper error is therefore $d_{ij}(s_\mu x)$.

Write $b=4^{-j}$ in round $j$. If all defects are at most $b/96$, [edge_record](LatticeLinks/Split.lean) gives both inequalities of `Split` with $\theta=b/95$. For the [transverse and longitudinal faces](LatticeLinks/Faces.lean) the new upper bounds are respectively
$$
 \max(d_{il}(x),d_{il}(s_\mu x))+b/4608,
 \qquad d_{\mu i}(x)/3+b/4608.
$$
For the last longitudinal row, the new site is $(s_\mu x,0)$. The lower interpolant on the next site is exactly $U_i(s_\mu x)$. Right multiplication by $U_\mu(s_i x)$ changes the last third of the segment into the two paths of this last face. Thus its estimate also holds across the old site boundary.

After $m$ splits of this round, $0\le m\le4$, set $f_m(i)=1/3$ for $i<m$ and $1$ otherwise. Keep the [allowance](LatticeLinks/Allowance.lean)
$$
 B_m(i,l)=\frac{b}{120}f_m(i) f_m(l)+\frac{mb}{4608}.
$$
It never exceeds $b/96$. A transverse step adds at most $b/4608$. For a face with exactly one direction equal to $m$ the previous error is divided by three first. The diagonal case is zero. These facts prove [the induction](LatticeLinks/Induction.lean). At $m=4$ the bound is at most $(b/4)/120$. The [actual stream](LatticeLinks/Rounds.lean) splits direction $n\bmod 4$ at step $n$, on the recursive site type `Level X n`. Euclidean division of $n$ by four gives both the intermediate bound and the round bound for this single stream.

## The adjoint index along the stream

The adjoint representation increases a chord distance by at most a factor two by [#2808](../overlap_wilson_comparison_20270101/WilsonCompare/Distance.lean). On every intermediate lattice the [commutators of the adjoint shifts](LatticeLinks/Commutators.lean) are bounded by $1/48$ using the block estimate of [#2811](../overlap_index_four_copies_20270101/IndexFour/FrameNorm.lean). This uses the intermediate $1/96$ bound, including the first three children of the first round.

The slot equivalence is $((x,k),s,c)\mapsto(k,x,s,c)$. Its [matrix](LatticeLinks/Permutation.lean) has one entry $1$ per row and column. It intertwines [all spin and grading matrices](LatticeLinks/Sorting.lean). The [longitudinal hop](LatticeLinks/Longitudinal.lean) is the cycle on three rows with the old shift only on the last row. In the other directions copied links give three exact diagonal copies. The actual fundamental link differs by at most $1/95\le1/12$. The spin extension is contractive and the site permutation is common. Hence the [adjoint hop discrepancy](LatticeLinks/Transverse.lean) is at most $1/6$ per transverse direction.

[SplitIndex.trisect](../overlap_split_index_20270101/SplitIndex/Trisect.lean) now applies without a spectral assumption beyond the commutator estimates just proved. This gives [preserved](LatticeLinks/Tower.lean) at every step. Together with [refined](LatticeLinks/Refinement.lean) it constructs `IndexFour.Tower`.

## Return to the original finite measure

Apply [four_dvd_index_of_refined](../overlap_index_four_copies_20270101/IndexFour/Main.lean) to this tower. The four-copy comparison and the section used there are theorems of #2811. Its [last identification](../overlap_index_four_copies_20270101/IndexFour/Statements.lean) uses `physical_index` from #2805 to relate the periodic kernel to the original antiperiodic regulator. The result is an integer witness on each field of nonzero density.

For an arbitrary ordered insertion $A$ the [exceptional density](../overlap_ordered_index_20270101/OrderedIndex/Exceptional.lean) is zero on support by the integer result, and off support by its gauge factor. The difference between the original and quarter-rotated densities is twice that exceptional density. Thus their equality holds pointwise even before integration. The original vacuum divisor and signed order of every product are unchanged.

For an arbitrary ordered map [the signed test](LatticeLinks/Words.lean) now contains only the integral of the rejected coefficients, with the centered splice of #2789. If `Late` holds, the selected character packets themselves are eventually zero, with the cutoff limit taken first. For [one common map](LatticeLinks/Supply.lean) the same conclusion follows from the original finite-layer compatibility modulo a common stable subspace. Neither implication moves an estimate from a different choice of map.
