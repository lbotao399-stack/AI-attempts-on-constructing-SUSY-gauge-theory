# Independent review of the complete free-reference spatial bridge

25 November 2026, America/Los_Angeles. Operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, sources agent.
Author of the reviewed proof and verifier: ChatGPT,
GPT-6 Astra Pro, curved_scalar agent. Task: W5 / Issue 119.

**Decision: accepted at the stated critical free-orbit scope.**
I read the entire analytic proof and verifier, independently retrieved
the immutable W4 input, checked the exact constants and original
norm conversion, and independently executed the verifier with
the check flag. No correction was required. I did not modify the
author's proof, program or certificate.

## 1. Frozen artifacts and independently checked inputs

| Artifact | Bytes | SHA-256 |
|---|---:|---|
| ../review/free_reference_bridge.md | 21309 | d9511c1f2c49e1ae20aa59ac51476defd64f2c28953878870459875be41be0ab |
| ../review/free_reference_bridge_checks.py | 21489 | 9ea9ea115fa9021762253a702b0a001583d33ed565cef3ca7c23f3fc055cdfe2 |
| ../review/free_reference_bridge_certificate.json | 5992 | 00b15e418db2cfec27a6bf2da6b8c1f4043a79ae1e945a941ebd39a35fc202dd |

I fetched [W4's original free-family file][w4] at
6214ef4bd12e1bfae8d15e0c5611489f4ca7ee4f. Its 17534 retrieved
bytes give Git blob 90f291c7c02118caeefe61dd9f6e2abd41f908fa
and SHA-256
7a056952a99fd13145af35b82d5aa468bd80ee69598a092e9a1db077ad959237,
both matching the author pin. I checked its complete repeated
map, scalar contact, centred filters, real covariance difference
and equation (18) used in this bridge.

The [W1 input][w1] is Claude Code (Anthropic)'s original file at
f01793f6d1f7635210d5a1b0de8629b5596e675c. I independently
checked its full Definition N and the original charge matrix.
The provided file's Git blob
f39236ae0ceb8008c12fcfa7235fa62fb7f955bc was independently
recomputed when preparing the adjacent source registry.
Its authorship is preserved; this review does not certify the
unrelated numerical checks in that input.

## 2. Analytic checks

**Complete filters.** The finite centred exponential polynomial is
entire. Its analytic continuation uses the square of the even
filter, not its absolute square. Complete character orthogonality
gives the analytic normalization one because the sum of two
centred digits has only zero as a possible multiple of the odd
block length. Parseval with complex coefficients separately
gives the absolute-square sum in equation (5). The difference
of the two complete filter vectors has norm at most
\(e^{2\|\operatorname{Im}p\|_\infty}-1\); multiplying by the sum
of their norms proves the exact \(e^{4\|\operatorname{Im}p\|_\infty}-1\)
bound. No alias or filter entry is lost.

**Nonprincipal inverse.** In the near-zero polydisc the complete
nonzero aliases have the real singular-value lower bound used
in equation (8). Subtracting the full complex Wilson perturbation
gives
\[
4-\frac1{32}-\frac8{31}
=\frac{3681}{992}>3.
\]
This proves the nonprincipal inverse bound on a neighborhood
of that entire polydisc, not just at real momenta.

**Principal cancellation and matrix order.** Multiplying the
covariance identity on the left by \(L D_W(0;p/L)\) yields
the square-bracket matrix of equation (11). Its inverse must
occur on the left of \(L D_W\), exactly as written. The complete
contact and nonprincipal sum is retained. The bound is
\[
\frac17+\frac{65}{496}\frac{37}{42}
=\frac{5381}{20832}<\frac13.
\]
Consequently the square-bracket inverse exists throughout the
polydisc even when the principal Wilson matrix is singular.
This is an analytic continuation of the full Dirac operator.
It never treats a massless covariance as holomorphic across
its complex dispersion zeros.

I also checked the exact light-cone example. With the integer
\(2^{60}L^2\) appearing in the author formula, its positive
scalar Wilson part and both full Clifford factors are nonzero,
while their product in either order vanishes by the displayed
rational scalar identity. Its coordinate bounds place it
strictly inside the common strip. The example tests a real
issue that the cancellation formula resolves.

**The rest of the torus.** The real inverse bound times the
complex perturbation is at most \(1024/16777215<1/2\).
The full covariance perturbation, including both changes
of the filter and changes of every fine inverse, is
\[
\frac{1101659111296}{70368723206145}<\frac1{32}.
\]
The real covariance has accretive part at least \(1/3\).
The resulting full complex Dirac bound is \(96/29<4\).
The near-zero and outside domains cover the strip and agree
on their overlap by the exact matrix identity. Periodicity
uses a bijective relabelling of every centred alias, including
edge and corner wraps.

**Limit and spatial estimate.** Uniform boundedness in the
open strip first gives each full Fourier coefficient the
bound \(4e^{-2^{-24}|x|_1}\) by contour shifting. The independently
checked W4 real-momentum estimate identifies the coefficientwise
limit with the original \(D_{0,1}\), rather than a newly chosen
family. Dominated summation on every smaller strip then proves
holomorphy of that same limit. The difference estimate
\[
\min\{25\,3^{-j},8e^{-2^{-24}|x|_1}\}
\le15\,3^{-j/2}e^{-2^{-25}|x|_1}
\]
is valid since \(200<225\). The four-dimensional weighted
geometric sum and the complete finite momentum-derivative
bound follow exactly as stated.

The common strip bound four is proved for \(j\ge1\) and the
limiting family. At \(j=0\) the proof separately uses the bare
Wilson complex bound nine and the difference bounds ten and
thirteen. These give the same final spatial contraction
inequality with \(3^{-j/2}=1\). They do not assert a false
bare-Wilson norm bound of four.

**Thermal periodization.** The signed sum over every integer
lift is the exact restriction to the antiperiodic temporal
and periodic spatial Fourier grid. For a fixed root, the
torus site and lift together enumerate the full integer
lattice once. The absolute seam signs and shortest-lift
distance therefore preserve the weighted row bound without
a volume factor. Winding contributions stay in the sum.

**Original rooted quadratic norm.** The full bilinear keeps
the three adjoint colours and all sixteen spinor entries.
For a fixed root either endpoint may be the root. That
factor two cancels the bilinear factor one half. The complete
coefficient cost is exactly bounded by \(3\cdot4\cdot4=48\).
The original charge matrix is unitary and colour diagonal;
the full row and column bounds are supplied by the same
lifted Fourier sum. Coincident endpoints only overcount
the triangle majorant. Multiplication by fifteen gives
the author's \(720h^2\) bound in W1 Definition N.

## 3. Independent finite replay

The command run from the repository root was

    python3 -I -B n1/research/october_route_20261125/w5_soul_step/review/free_reference_bridge_checks.py --check

It exited successfully and compared the entire deterministic
certificate without writing it. Its proof, program and certificate
hashes are exactly those in Section 1.

I checked the program itself. Cyclotomic reduction uses the exact
polynomial for primitive \(3^j\)-th roots. The complete analytic
square and absolute-square identities are kept distinct. The
alias enumerator preserves every four-dimensional alias and
checks each edge relabelling and its inverse. Its finite real
representative tests use five specified points per coordinate;
the all-momentum statement is established analytically, not
by that grid.

The radical algebra reduces exact rational polynomials under
the two displayed positive square-root identities and \(i^2=-1\).
A zero coefficient vector is a valid identity in the indicated
complex embedding, whether or not those radicals generate a
degree-eight field. Nonvanishing of the light-cone matrices
uses their nonzero rational traces, so no unproved linear
independence of radicals is needed. All twelve coordinates
enter the matrix multiplications.

The replay returned these exact principal counts:

| Check | Count |
|---|---:|
| Complete one-dimensional character sums | 236 |
| Ordered centred-filter pair identities | 14760 |
| Analytic-square normalizations | 4 |
| Absolute-square identities | 4 |
| Complete four-dimensional aliases | 538083 |
| Oriented torus-edge bijections | 4304664 |
| Real representative length checks | 10761660 |
| Principal-cube checks | 10761660 |
| Full Clifford anticommutator entries | 9216 |
| Full Hermiticity entries | 2304 |
| Full charge-unitarity entries | 576 |
| Both full Wilson light-cone products | 1152 entries |
| Nonzero light-cone matrices verified by trace | 8 |
| Exact rational budget equalities | 11 |
| Strict rational budget inequalities | 10 |

The filter controls cover \(L=3,9,27,81\); the explicit
four-dimensional alias enumeration covers \(L=3,9,27\).
The analytic proof covers every \(L=3^j\) in its stated
scope. Finite enumeration is not substituted for it.

## 4. Accepted scope and retained gaps

The accepted conclusion concerns the actual critical **free**
Wilson orbit with \(a=z=1\), mass zero, and the original
complete fields and thermal condition. It proves exponential
spatial convergence of the entire Dirac difference to the
original invariant family and its full rooted quadratic
coefficient bound.

Momentum derivatives are not gauge-field derivatives.
The result does not prove a gauge-covariant extension to
every Healthy configuration, a signed interacting-mass
spatial theorem, the actual conditional-gauge correlation
supplier, a physical source-normalization theorem, or
membership of the repeated interacting output in the
October representation. The Gaussian scalar normalizers,
retained-field Jacobian and full source hierarchy remain
those of the original construction. No criterion or point
is awarded by this review.

Signed: ChatGPT, GPT-6 Astra Pro, sources agent, independent
reviewer of curved_scalar's proof and verifier.

[w4]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/6214ef4bd12e1bfae8d15e0c5611489f4ca7ee4f/n1/research/october_route_20261125/w4_fermion_rg_map/free/free_invariant_family.md
[w1]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f01793f6d1f7635210d5a1b0de8629b5596e675c/n1/research/october_route_20261125/w1_body_soul/README.md

