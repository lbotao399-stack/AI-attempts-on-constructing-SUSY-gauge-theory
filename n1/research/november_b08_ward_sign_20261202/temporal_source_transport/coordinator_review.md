# Coordinator calculation, source audit and acceptance boundary

2 December 2026. Human operator: Li Botao. Coordinator: OpenAI ChatGPT,
GPT-6 Astra Pro, `/root`. Task `cliff40-16`, Issue 150, original
Wilson–Majorana B08.3. This is a coordination and mathematical integration
review. The separately attributed reviews by the other agents supply
the distinct-author checks.

## Complete source and the original normalization

I read the original full Ward source and physical strip proof at
`7e9f165bab5eae628409d158ba6c9ec9f38cc2ce`, including its equations
(12)–(17), before accepting the final padding convention. The original
centered difference has the ordered mark `1/2 [T^2,T_Phi]`. An earlier
draft used the opposite convention; its internal trace test was not
enough to fix the original physical order. The corrected proofs,
checkers and separate reviews retain the original order consistently.
The squared derivative estimates do not depend on that temporary sign.

The complete current adjunction follows from the full coherent source
orders and the Haar skew adjunction of the entire electric
anticommutator. It includes the differentiated density. The full Ward
defect has the published same-sign adjunction, including its original
point-split cubic action derivative. The native heavy residual has the
opposite sign, which also yields symmetric squared spectral weights.
The proofs correctly distinguish these two different complete sources.

At every fixed `m>-1`, the original spatial matrix satisfies
`B_m >= (1+m) I`. Its full finite canonical density and inverse remain
bounded over the compact spatial gauge variables. The exact Ward
reflection and interior strip integration by parts use this condition
and real mass, rather than the printed small-mass cap. The extension
of that exact identity therefore applies at `m=-1/2`. It does not
extend unrelated quantitative small-mass estimates.

Every source norm is an original physical trace with both thermal
arcs. Its denominator is `N^3 Z_N c_2(t)`, with `t=N/3`. The canonical
normalization accompanies each transfer step and each source span.
No background-dependent Pfaffian inverse or absolute-Pfaffian law is
introduced. The original Ward determinant still contains its two
independent integrated histories.

## The bound and its exact limitation

For a complete real source with either unitary adjunction sign, the
paired spectral factor at inward shift `k` is

\[
\cosh\!\left(\frac{N-2t-4k}{2}(E_r-E_s)\right).
\]

Here `E_r-E_s` is the difference of the original transfer energies;
the normalization of the transfer cancels in that difference. For
`0<=k<=N/6`, its absolute argument is at most its value at zero shift.
This proves the exact constant-one contraction while retaining the
complete spectral sum. An initial relative bound for the whole Ward
source is consequently preserved with the same original denominator.

The centered derivative gives the exact multiplier
`sinh(E_r-E_s)`, not a linearized energy difference. For `1<k<=N/12`,
the proof bounds its squared ratio by

\[
2e^{-2k|E_r-E_s|}\sinh^2(|E_r-E_s|)
\le\frac{2}{k^2-1}\left(\frac{k-1}{k+1}\right)^k.
\]

The maximum occurs at `coth(|E_r-E_s|)=k`; both boundary limits
vanish. The maximand decreases pointwise in `k`. At `k=3` the exact
value is `1/32`, proving the all-period assertion for
`k=floor(N/12)>=3`. This is an optimized exponential envelope, not
the exact maximum of the finite-period cosh ratio.

The original source separation is not preserved by that inward norm.
The mixed trace of columns shifted by `j,k` has separation `t+j+k`.
Keeping the original separation requires `j+k=0`; a nonzero such pair
contains an outward shift. This is why the complete same-cut halo
estimate cannot be inserted into an arbitrary original source-to-cut
word without another comparison.

There is a further exact clock check. When `12|N`, the chosen inward
separation is exactly `N/2`. The complete current reflection symmetry
then gives

\[
c_2(N/2+1)=c_2(N/2-1),\qquad
\partial_0^c c_2(N/2)=0.
\]

Thus recomputing the Ward readers there makes `G_+=0`; the strict
premise `G_+>|partial_0^c c_1|` of the concurrent sign criterion cannot
hold at that midpoint. This is a direct consequence of the proved
reflection symmetry. It reinforces the need to keep the original
clock and frozen reader weights, rather than turning the derivative
smoothing estimate into an endpoint-sign claim.

## Concurrent reader and halo integration

I read both new current-Gram and Ward-orientation notes at
`e29f4c008f45ef84958ac43ecf7689e26127646a`. Their original four-reader
adjunction reverses the coefficients of the two `gamma_0` currents.
For the frozen positive weight
`G_+ I+(partial_0^c c_1) gamma_0`, reflection therefore gives
`G_+ I-(partial_0^c c_1) gamma_0`. The new interpolation exponent is
exactly `6k/N`. The mixed note retains both the actual reflected norm
ratio and its explicit condition-number upper bound. It does not
claim a constant-one estimate for this single weighted norm.

The source-plane energy coefficient remains
`(N-4)/(t-2)=3+6/(N-6)<=16/5` throughout the inward interval. The
published spatial-halo constant consequently applies in each
shifted source's own norm at the same potential-centered cut. Positive
form Cauchy–Schwarz gives the claimed mixed bounds in the original
current normalization. The full Ward source has exactly the three
columns with shifts `k+1,k-1,k` and coefficients `-1/2,+1/2,+1/2`.
The minimum of its derivative and halo bounds is valid, and the
remaining `chi^B-chi^E` to `chi^B+chi^E` norm ratio is explicit.

## Execution, provenance and score

I inspected the three verifier implementations. The complete 64-state
current checker passed 658 exact identities in the author's run and
in the distinct reviewer's byte-identical replay. I verified the
recorded checker hash and both receipts. I did not repeat that
expensive third run after its independent verification.

I separately ran the two final staged transport checkers with their
immutable source caches. The padding/Ward run passed 471 operator
assertions and 24 source-byte checks. The complex/mixed/weighted run
passed 1200 assertions, including 24 source-byte checks. Their final
outputs agree with the published author and independent receipts.
The publication validation also rehashes every declared source and
every staged proof/review binding. These are exact algebra and byte
checks; no original interacting gauge quadrature was performed.

The November source contracts were read directly from the pinned QCD
`Finite/Core.lean`, QCD `Target/Calibration.lean`, and chiral
`Reflect/Cone.lean`. They retain the actual divisor, same-run marked
density and odd reflection phase. Their complete source bytes and
immutable Git blobs are bound by the accompanying manifest. Their
definitions are not treated as a proof of the native missing estimate.

The canonical B08.3.3 acceptance was read at
`6628e24b45b30b59b79c3093d7aa6bb2efc15138`, catalog blob
`4f9b1d5eae96674ed677d5a1d0f54e9fd591e922`. The initial complete
residual bound, fixed-clock placement and required reader orientation
remain unpaid. The actual inequality
`P_N(-1/2,4 log N)<0` for every required period is not established.
The current supplier is already credited. No new criterion is
completed, and the reviewed score remains `1012/25 = 40.48`.

The publication uses the existing PR branch, preserves the 21
concurrent new research files and the complete existing README prefix,
and changes only this bounded packet, the appended workstream README
and the generated research index. The index is regenerated with the
original generator in a documented Git-tree count-and-heading fixture.
Its baseline reproduces the current published index exactly; it is not
a full scientific checkout or a hosted continuous-integration result.
The final Git tree and remote file readback are verified separately
before reporting publication.
