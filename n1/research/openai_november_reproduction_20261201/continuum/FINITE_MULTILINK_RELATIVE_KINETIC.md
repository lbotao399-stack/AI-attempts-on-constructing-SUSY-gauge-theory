# Finite-support relative kinetic bounds with one signed normalization

This extends [the one-link Poisson estimate](LOCAL_ELECTRIC_EXPONENTIAL_MOMENT.md)
on the same native AP transfer and microscopic signed mass interval
\(m\ge-d_0/2\) (or nonnegative cap). In particular it still requires
\(Z_{\rm abs}/Z=O(1)\). No assertion at the fixed negative endpoint
is included.

For a fixed finite set \(S\) on one collar and \(0\le\alpha_e<1\),
the exact polar interchange takes the local insertion
\(\omega_X(\exp\sum_{e\in S}\alpha_e h_e)\) to
\[
 Z^{-1}\operatorname{Tr}_{\rm phys}
 T^{N-1}M K_{S^c}\prod_{e\in S}K_e^{1-\alpha_e}M .
\]
Work first with increasing joint spectral form cutoffs. Each
\(K_e^{1-\alpha_e}\) is spectrally bounded by
\(e^{C_{\alpha_e,r}\beta}P_r\) via the same Bessel lower bound.
All link convolutions commute on the one collar. In the pure-gauge
part of the original temporal AP gluing these replacements multiply
one positive plaquette factor per chosen link, leaving the original
Grassmann action and Pfaffian unchanged. The pointwise product bound
costs \(e^{C\beta |S|}\), with a **single** \(Z_{\rm abs}/Z\).
This allows nearby links but does not move insertions to independent
times or give a comparison at \(\alpha_e=1\).

For a general bounded local odd \(C_S\) whose true active spatial
links lie in \(S\) and whose joint Peter–Weyl shifts have fixed
finite widths at most \(D\), consider
\(\mathcal R_S=K^{-1/2}[K,C_S]K^{-1/2}\).
The active list must include every genuinely shifted link:
ordinary spectator multiplications may not be silently ignored.
On a particular joint spin shift the scalar multiplier is
\((\prod r_e)^{1/2}-(\prod r_e)^{-1/2}\).
Let \(F_e=(1+\ell_e)/\beta\) on the input degree.
By the adjacent Bessel ratios, monotonicity, and fixed width \(D\),
\[
 |r_e^{1/2}-r_e^{-1/2}|\le C_D F_e(1+F_e)^{D-1},\qquad
 r_e^{\pm1/2}\le C_D(1+F_e)^D .
\]
To see the first estimate, telescope the fixed number of adjacent
steps; each adjacent ratio is bounded by the nearby width-two
bound from the one-link case. Outputs and inputs differ by only
a fixed degree, so either has the same estimate up to constants.
Next telescope the finite product over \(S\), and dominate
all factors by the largest \(F_e\). The square is at most
\[
 C_{D,|S|}\sum_{e\in S}F_e^2(1+F_e)^{2D|S|-2}.
\]
There are only a fixed number of shift vectors, and for each
fixed shift the input and output joint spectral blocks are
orthogonal. Cauchy–Schwarz over the shift sum gives the stated
bound, times the uniform local operator norm squared, for both
\(\mathcal R_S^\dagger\mathcal R_S\) and
\(\mathcal R_S\mathcal R_S^\dagger\).
This gives the high-band version with an extra indicator that
the maximal degree lies above \(J-D\): select the link on
which the maximum is attained.

For a coherent \(V^{-1/2}\) sum of translates of these fixed
support odd marks, graded locality cancels disjoint
anticommutators and finitely overlapping terms are bounded
by the corresponding local squares. The resulting two-sided
form is the spatial average of the finite-degree polynomial
above. The actual single-link tail estimate suffices for all
fixed moments of this average; no independence or spectator
dropping is used. In the microscopic signed window it costs
\(O(\beta^{-1})\) in each fixed moment of order at least one.
The same two-sided form interpolation on the unequal original
arcs therefore gives \(O(\beta^{-1/2})\) at \(a=N/3+O(1)\),
with exponentially small isolated high relative term above
\(J=L\beta\) for sufficiently large fixed \(L\).

A literal spatial magnetic clover polynomial with local odd
canonical CAR factors satisfies the finite-support shift
hypothesis; transport factors enlarge \(S\) by a fixed amount.
Temporal clovers crossing collars and nonmultiplicative hybrid
source maps are not covered without an independent literal
identification as such marks. These bounds give an unfiltered
kinetic norm, not an original signed Ward scalar or scale floor.
