# Independent review of the source and canonical mean tests

**24 November 2026, America/Los_Angeles. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, scope-review agent.**

Task stage45-mean-row-20261124, [Issue 83](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/83),
bounded child of Issue 72. Input commit
dc83e119eb1fd5ed4f85ca69f6e56087546cc824, tree
d981585c0d3f04f38ff74783b019e559af300e13.
This is a separately attributed AI mathematical and scope review of
the background-locality and operator-extraction agents' work. It is
not external human refereeing or formal proof-assistant certification.

**Verdict:** the finite canonical mean-row counterexample, its stated
nearby domain, the global Hilbert mean witness, the abstract positive
transfer counterexample, and the explicitly qualified norm comparisons
pass. They rule out specified sufficient arguments. They do not close
B08, C14 or C15. This packet earns **zero additional points**; the
recorded route scores remain **25 / 26 / 40**.

## 1. Actual coordinates, full fields and the canonical row

I checked [the background proof](../background/thermal_canonical_mean_row.md)
against the original complete blocking formula and the pinned spinor
matrices in the stage30 axial verifier and stage35 source verifier.
The temporal gamma matrix is diagonal with entries 1, 1, -1, -1;
the spatial blocks are the stated positive and negative multiples
of the Pauli matrices by the imaginary unit. The charge matrix and
its identities agree. A coordinate permutation is harmless here;
a general spinor unitary transformation need not preserve the
canonical absolute coefficient sum.

The actual cells are the original 81-site cells rooted at their
lower corners. Every averaging coefficient remains 1/9. The
cell-constant gauge frame in the observation cell has adjoint matrix
with diagonal entries -1/3 and off-diagonal entries 2/3. It is
orthogonal, has determinant one and has each absolute row sum 5/3.
All within-cell links, including the complete averaging forest,
remain identities. Fundamental plaquettes and global gauge holonomies
are trivial. The temporal antiperiodic sign is retained separately.

Consequently the frame change cannot be dismissed as a fine-tree
coordinate that was already removed. The accepted canonical norm
uses fixed root coordinates and takes the stated compact supremum;
it does not minimize over independent root frames. An invariant
internal block norm is a different quantity. The same-cell color
factor is the identity and every other-cell factor is the full
adjoint rotation, giving exactly the row formula (9) of the proof.
No numerical value of that formula is needed for the certificate.

The exact test vector has all 3,072 retained entries nonzero and
bounded by one in modulus. The two stored full spinor candidates
are used to reconstruct all three physical colors. The repeated
plus candidate is a property of this test vector, not a restriction
on the physical color space. The final residual evaluates every
one of the 248,832 original complex equations.

I independently checked the common residual denominator. With
physical candidate denominator 3,145,776 it is

\[
162\cdot3145776=509615712.
\]

The corresponding integer multipliers are 648 for the Wilson
diagonal, 81 for each hopping coefficient, 2 for the complete cell
sum, and 864 for the source term. The transported spin difference
has the sign required by the original Wilson formula. At a crossing
of the rotated cell the same real symmetric adjoint matrix is used
in either direction; the thermal minus sign is an additional factor.
The program checks every exact division by three.

The full three-site internal Wilson form has eigenvalues
0, 1/2, 3/2. Its complete fourfold list contains all 81 cell modes.
The original positive averaging term gives eigenvalue one on the
constant mode; all other lifted eigenvalues are at least 1/2.
The stronger inequality with the extra half of the average norm
also follows mode by mode. The cross-cell edge forms, including
the thermal seam, are nonnegative. Thus the complete lifted
precision has inverse norm at most two; no massless physical
Dirac inverse is introduced.

The independently replayed exact calculation gives

\[
\begin{aligned}
 \|L\widetilde u-Q^\dagger\chi_{\rm test}\|_2
 &\le\frac{442098}{509615712}
   =\frac{2729}{3145776},\\
 \operatorname{Re}(GQ^\dagger\chi_{\rm test})_{\rm selected}
 &\ge\frac{1904363-5458}{3145776}
   =\frac7{12}+\frac{63869}{3145776}.
\end{aligned}
\]

The squared residual integer sum is exactly 195450037992.
Its ceiling square root is 442098. Multiplication by the original
physical factor of the square root of three proves a canonical
row strictly larger than seven times the square root of three
divided by twelve. Its squared stated lower bound is 49/48,
strictly greater than one.

This refutes the uniform canonical mean contraction hypothesis
in equation (20) of the frozen next-input note. It does not
refute a different radius allocation, a different proved norm,
or the full physical blocking problem. A single allowed volume
and background suffice for this counterexample; no all-volume
upper bound or typical-background assertion is inferred.

## 2. Nearby link and signed-mass domain

The perturbative extension is an elementary operator argument on
the same full finite system. For the Pauli exponential with the
one-half normalization, three complex component radii bounded by
\(\tau\) give an adjoint operator majorant \(e^{3\tau}\).
An averaging path has at most eight edges, and a complete
\(Q^\dagger Q\) word has at most sixteen. The inverse-word
continuation is essential for complex links.

There are eight Wilson hopping terms, each with spin operator
norm one. The rectangular averaging differences have block row
and column sums \((e^{24\tau}-1)/9\) and
\(9(e^{24\tau}-1)\), in the appropriate order. Their geometric
mean is \(e^{24\tau}-1\). The square average difference has
block row and column sums at most \(e^{48\tau}-1\). These facts
give exactly

\[
\delta_L\le |m|+8(e^{3\tau}-1)+(e^{48\tau}-1),\qquad
\delta_Q\le e^{24\tau}-1.
\]

The complete numerical test vector has Hilbert norm at most
\(32\sqrt3\), and the base average has norm one. The full
resolvent identity therefore gives the proof's factor 192,
without an additional implicit color or spinor factor:

\[
\sqrt3\|(G'Q'^\dagger-GQ^\dagger)\chi_{\rm test}\|_2
\le\frac{192(\delta_Q+2\delta_L)}{1-2\delta_L}.
\]

For \(|m|\le2^{-19}\), \(\tau\le2^{-26}\), the displayed
path estimates give

\[
\delta_L\le\frac{17}{4194304},\qquad
\delta_Q+2\delta_L\le\frac{37}{4194304},\qquad
\frac{192(\delta_Q+2\delta_L)}{1-2\delta_L}
\le\frac{111}{32768}<\frac1{200}.
\]

The old row lower bound exceeds 101/100 since
490000 exceeds 489648. Hence the nearby row exceeds 201/200.
The additional real GOOD restriction \(\tau\le r/2\) is
sufficient for the three-coordinate Euclidean increment bound.
Every already smaller component mass or coefficient domain must
still be intersected with this neighborhood. This calculation
does not enlarge any frozen component theorem. The real flat
base itself already supplies the constant-coefficient obstruction.

## 3. Source normalization and invariant norm distinctions

I independently checked [the source proof](../sources/source_norm_obstructions.md)
and its exact finite verifier.

For the three-state transfer, the normalized strictly positive
eigenvalues are 1/6, 5/12, 5/12. The full six-mode Fock identity
has trace 64 and all canonical anticommutation relations remain
on the complete tensor space. Direct history summation gives

\[
\frac{Z_{\rm abs}}Z
=\frac{6^N+2\,3^N}{2^N+2\,5^N}
\ge\frac13\left(\frac65\right)^N.
\]

The specified bounded history spectator realizes this ratio.
Taking entrywise absolute values in that history basis is
distinct from the spectral absolute value of the positive
transfer. The example proves failure of a general inference
from positive transfer and canonical anticommutation; it is
not a Wilson realization or an estimate of a Wilson sign ratio.

For the actual real oriented Wilson Pfaffian, the doubled
Cauchy–Schwarz bound is correct. Both replicas share the same
gauge variable. A uniform comparison of the two-replica free
energy with the physical denominator is an additional sufficient
theorem, not a consequence of positivity and not asserted to
be necessary. For complex marked coefficients the second
replica is conjugated, giving the absolute square. Saturated
source coefficients remain included.

The finite thermal seam witness for the global Hilbert mean
also passes. The fundamental seam is the imaginary unit times
the third Pauli matrix. Its adjoint minus signs cancel the
antiperiodic sign on two color directions. On each allowed
constant test spinor the original complete average obeys
\(Q\lambda=\chi\), \(Q^\dagger\chi=\lambda\), and the lifted
precision acts by \(1+m\). Thus the complete mean has Hilbert
norm at least \(\sqrt3/(1+m)\). These are test vectors in the
full field space. The third color and every spinor are retained
and explicitly tested too. The old contact-reference mean
\(Q^\dagger/\sqrt3\) is different and is not contradicted.

The exterior coefficient comparison uses Cauchy–Schwarz and the
full exterior Gram bound. Its factor at retained degree \(r\)
is the square root of \(\binom{12|Y|}{r}\), and the sufficient
all-degree factor is \(2^{6|Y|}\). The flat rows on distinct
sites have exact canonical-to-projective ratio \(12^{|Y|/2}\).
They are full algebra test polynomials, not claimed physical
gauge-invariant interactions. The proposed sitewise internal
Hilbert norm has the stated sharp radius comparison by a
factor of the square root of twelve.

These inequalities require identical source, coefficient-supremum
and Taylor aggregation on both sides. The revised proof correctly
states that adding separate coefficient suprema or Taylor sums
produces a strengthened companion, not a bound already supplied
by the original global C10 theorem. A supremum of a sum is not
exchanged with a sum of suprema.

The finite Gaussian argument retains the complete source shift
\(-GC^{-1}F^T\eta\), its weighted source-column budget, the
covariance radius reserve, and the full external Gaussian source
prefactor. The Pfaffian Gram bound controls a complete Wick
coefficient before summing pairings. The argument does not
remove source degrees or create a local analytic kernel bound.
Using the proposed companion in C11/C13 still requires either
an actually available conversion reserve or a new complete
integration and extraction theorem in that norm.

## 4. Independent executions and exact scope

I read both programs before execution. The thermal checker was
replayed with its certificate write intercepted; its entire
generated certificate matched the existing bytes. No authored
candidate or certificate was overwritten. The source program
was replayed with its read-only --check option and also matched
its complete deterministic certificate.

The final reviewed background proof has SHA256
35ce8f21abca9d473511a8ef4b28ffafad9781ac70a528c60665ef43a63f20de.
The final reviewed source proof has SHA256
20bd10bb0cdf60792a1bdbdc6fdfe3f041f24d142147c005cb4797493ff60c2c.
Both program identities are recorded by their reproduced certificates.

| Check | Independently reproduced finite scope |
|---|---|
| Thermal rational residual | 248,832 complex equations; 497,664 real integer residual entries; all 81 cell modes; all 3,072 retained test entries. |
| Thermal links and seam | 55,296 internal positive links and 3,456 directed temporal seam hops. |
| Positive-transfer example | Powers 1 through 48 and all 9,840 histories of lengths 1 through 8. |
| Complete Fock algebra | All 144 ordered anticommutator matrices on all 64 occupations. |
| Finite seam mean witness | 486 fundamental plaquettes; all 12 coarse basis probes at three masses; 34,992 Wilson and separately 34,992 precision coordinate equalities. |
| Exterior norm controls | 1,648 binomial checks and all 22,620 coefficients of the complete wedge families on one through four sites. |

Neither program enumerates an arbitrary exterior source algebra.
The thermal residual does not rely on the floating candidate
generator or its Fourier diagnostics. The seam verifier checks
the full stencil and uses the separately proved gap for the
inverse identity; it does not numerically construct a full
972-dimensional inverse. The analytic statements and their
scope were reviewed separately from these finite checks.

The earlier smaller-volume diagnostic used an equivalent spinor
basis, which is insufficient for a canonical row claim. The
author rejected it, retained the failure explanation, and used
only the original basis on the full twelve-site-per-direction
lattice in the certified theorem. This correction is material
and is disclosed in the proof and packet README.

## 5. Frozen criteria and publication scope

The packet README correctly distinguishes all the finite counts,
the linear mean obstruction, the alternative invariant norm,
and the missing physical normalization. It leaves every original
source prefactor and contact in the full completion.

The earlier [accepted-40 audit](../../stage45_interface_20261124/reviews/accepted40_and_dependency_audit.md)
continues to apply: the admitted-input C11/C12/C13 component
theorems do not assert actual physical output membership.
The fixed gates require the interacting zero-soft-mass trajectory
for B08, the required physically normalized complete source
estimate for C14, and every actual next-step hypothesis for C15.
Their direct weights are respectively one, two and two.

The read-only concurrent audit used PR75 at
41bcb5fb6e2d0d1bd3d41528131bc1309b7949ac, PR73 at
666f5a0dbfa2b79e97d8958f76fa791bce7504b5, PR80 at
787fb8827a36e69d3ba0f25cefe5a3112d5ce82f, and the newer ordered
Ward-root proof in PR81 at
43e9be571916c970549ea327bff3f362dd98b2b1. The last result proves
an interacting positive-coupling root at sufficiently large fixed
period with a period-dependent weak-coupling interval. Its ordered
limit is explicitly distinguished from the required simultaneous
physical running trajectory. None of these scoped results, nor
this packet's obstructions, is promoted to a completed gate here.

No acceptance text, weight, dependency, old proof file or shared
ledger is changed by this review. The publication manifest must
record the final proof, program, candidate, certificate and review
bytes. Only the coordinating agent handles publication and ledger
integration.

**Signed:** ChatGPT, GPT-6 Astra Pro, scope-review agent;
24 November 2026. Distinct AI reviewer of the two author agents.
