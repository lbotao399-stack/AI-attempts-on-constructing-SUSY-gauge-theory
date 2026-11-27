# Distinct review of the complete physical polynomial responses

27 November 2026, America/Los_Angeles. Human operator: Li Botao.  
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/b08_transport_closure`.  
Theorem and verifier author: ChatGPT, GPT-6 Astra Pro,
`/root/b08_connected_mass`.  
Scientific parent: `ed2bcc35a92203f9da1ea5862642689017b81e69`.

## Decision and attribution

**Accept the polynomial bounds in equations (2)--(3), with the stated
physical scope and the explicit signal denominators in (29)--(30).**
The proof gives bounds for the original complete current correlators
and their complete first bare mass and inverse-coupling derivatives.
It removes the previous exponential spatial-volume price and the
shorter-period partition comparison from these estimates. It supplies
no determinant lower margin, small relative response, physical mass
slope, critical tuning or coupled trajectory.

I read the proof, verifier, certificate and its ten repository sources;
checked every registry blob through the GitHub connector at its actual
immutable commit; and independently replayed the frozen checker. I did
not author this theorem or its checker. During review I requested the
explicit strip-padding identity, the precise T0 rather than twice-T0
budget, the full spinor contraction, and the fixed-partition wording
before equation (27). The author incorporated those corrections before
freezing. I authored earlier transport work and the separate map-1.2
accounting implementation; this review is not an independent review of
those contributions. It awards no milestone credit. All authors and
reviewers named here are internal AI participants, not external human
referees or formal proof checkers.

The accepted theorem is
[`polynomial_full_current_response.md`](../polynomial_full_current_response.md),
with SHA256
`acd1864c37695048a1fb5bde78cb8810b98f31a8a1c46aa3d080da81a05feb60`.
Its exact checked objects, immutable source observations and replay
result are recorded in
[`polynomial_response_review_snapshot.json`](polynomial_response_review_snapshot.json).

## 1. Positive moments refer to the original physical trace

The proof uses the original
\(T=K^{1/2}vF_m^{\rm can}K^{1/2}\),
\(\rho=T^N/Z_m\), the full physical Gauss space, and the entire
positive one-bond operator \((I+4\,\mathrm{Casimir})^{r/2}\).
Schatten Holder gives the displayed replicated trace before any scalar
bound. Cyclic composition replaces precisely one kinetic bond kernel
on every slab by its complete weighted character series. Commutation
with the kinetic factor and the Gauss constraint justifies that
composition. Commutation with the fermion density is neither asserted
nor required. Restoring the temporal holonomy leaves the original
fermion Pfaffian and every other scalar kernel in place.

The absolute-Pfaffian comparison then gives equation (6), retaining
the actual ratio \(Z_{\rm abs}/Z_m\). The exact Bessel generating
identity, its second derivative, and the stated elementary exponential
bounds imply

\[
\operatorname{Tr}\rho(I+4\,\mathrm{Casimir})^{r/2}
\le r!e^{4b}.
\]

Choosing \(r=p\lceil4b\rceil\) and using the scalar moment inequality
in the positive state gives

\[
\operatorname{Tr}\rho(I+4\,\mathrm{Casimir})^{p/2}
\le (p\lceil4b\rceil)^p
       e^{4b/\lceil4b\rceil}
\le3(5pb)^p.
\]

Every representation label remains in these expressions. Factorial
decay of the exact character coefficients supplies convergence of
all polynomial moments and the required trace products. This argument
does not transfer a bound from an auxiliary block-kernel distribution
to the physical gauge measure.

For the full contracted electric operator J, its block norm is bounded
on every pair of incident bond labels. The complete joint Casimir
calculus therefore proves both ordered moment estimates in (11).
In particular the sixteenth moments of J and its adjoint are at most
\(480b\). The kinetic half-factor score is a function of all commuting
bond Casimirs. Applying the scalar triangle inequality in their joint
positive spectral measure gives

\[
\left\|\tfrac12\partial_\beta\log K\right\|_{\rho,16}
\le2^{10}N^3\left(\beta+\frac b\beta\right).
\]

The argument correctly uses this moment; it does not claim a bounded
operator logarithmic score.

## 2. Exact source padding and all current components

I checked the factor identity in Section 3 directly by composition.
With the original \(M_g=(vF)^{1/2}\), the two density-centered source
strips have precisely their displayed boundary factors. Commuting
the original gauge derivative through the kinetic half-factor maps
their middle insertions to (14). This gives the trace in (15), with
the original odd sign and order, and with exactly

\[
(N-u-1)+(u-1)+1+1=N
\]

full density factors. No inverse physical transfer is used. The two
incident bonds and the two neighboring kinetic kernels account for
all four temporal-clover leaves. The canonical-to-hopping and
Berezin normalization factors cancel before differentiation, as in
the pinned complete source identities.

The spatial plaquette count gives
\(|D_i^j\log v|\le4\beta\) and
\(|D_i^j\partial_\beta\log v|\le4\).
The full gauge-density estimate gives \(12/(1+m)\) for the two
incident bonds. Combining it with the complete coherent row bound
gives (17), including all three color axes. The four-spinor budget
then has electric coefficient \(24/\beta\) and bounded part

\[
\frac{168}{\sqrt{1+m}}+
\frac{432}{\beta(1+m)^{3/2}}.
\]

The factors 168 and 432 include the magnetic and electric
commutator contributions. The same bound applies to T0 by the exact
identity \(T_0=(\gamma_0\chi-S_0)/2\). The proof no longer
assigns that same budget to twice T0. The original C and
\(C\gamma_0\) readouts become complete four-spinor pairings by
the pinned adjoint theorem. Absorbing \(\gamma_0\) into the plane
matrix leaves its operator norm one, after which Cauchy--Schwarz
uses the already counted four output bounds. There is no omitted
factor from a selected spinor component.

At \(1+m\ge1/2\), \(\beta\ge4\), and \(b/\beta\ge1\),
the full one-current bound is

\[
24(480)b/\beta+168(2)+432
\le2^{14}b/\beta.
\]

The auxiliary polar factor used to express a bounded middle insertion
is used only at the parameter where its norm is evaluated. The proof
differentiates the actual source density before making that
factorization.

## 3. All Holder factors retain the same period

The trace inequality used in (20) has the correct order:

\[
\|A T^{N/16}\|_{16}^{16}
=\operatorname{Tr}(T^{N/16}A^\dagger A T^{N/16})^8
\le\operatorname{Tr}T^N|A|^{16}.
\]

The opposite order uses \(|A^\dagger|^{16}\), which is why both
moments in (11) are needed. I checked the cited primary publisher
statement of H. Araki's positive-operator trace inequality,
[DOI 10.1007/BF01045887](https://link.springer.com/article/10.1007/BF01045887).
The specialization uses positive inputs \(T^{N/8}\) and
\(A^\dagger A\), exponent eight and outer power one. The preceding
full moments supply its trace-class requirements.

Including the centered time translates and the half-step positions,
both arcs between the two current anchors have length at least
\(N/3-2\ge N/4\). For an additional mark, choose the arc with no
mark in its interior and allocate \(N/16\) at each current end.
On the other arc the mark has at least \(N/8\) to one endpoint,
so it can receive its own disjoint \(N/16\). At coincidence the
current and kinetic mark use the opposite neighboring arcs. This
preserves their operator order, including a score immediately next
to J. A bounded coincident mass mark needs no separate heat segment.

For at most three unbounded factors the Holder reciprocal exponents
are their copies of \(1/16\), together with the remaining heat
length divided by N. They add to one. Their partition factors thus
multiply to exactly \(Z_m\). This is the essential same-period
normalization step; it does not introduce a smaller-period partition
or an uncontrolled product of changed positive densities.

## 4. Complete mixed mass marks and coupling marks

The derivative of \(L=EG^{1/2}\) in (21) includes the scalar
determinant and all canonical number modes. Its bracket lies between
zero and \(6N^3/(1+m)\). In (22) the gauge derivative includes
both Hermitian pairing terms and the complementary-subset scalar
trace term. Differentiating the entire balanced expression is valid
because \(B_m'=I\), whereas \(D B_m\) need not commute with
\(B_m\). The two incident links have trace-norm price eight in
each one-particle matrix. The derivative of each half power and the
full antisymmetric pairing norm consequently give (23).

Centering both endpoint brackets yields exactly

\[
\left\|F^{-1/2}\left[D(\partial_mF)
 -\frac{3N^3}{1+m}DF\right]F^{-1/2}\right\|
\le\frac{12(3N^3+1)}{(1+m)^2}.
\]

This retains the middle derivative as well as both endpoint
derivatives. Coherent contacts are marked as whole expressions
\(c_I F'c_J^\dagger\); the proof does not replace a coincident
product by separately bounded factors. Across exactly N density
steps, the numerator's centered price and the partition's centered
price add to

\[
\frac{N(3N^3+1)}{1+m}+\frac{3N^4}{1+m}
=\frac{N(6N^3+1)}{1+m}.
\]

For the inverse-coupling derivative there are exactly 2N kinetic
half marks and N spatial multiplications. The former commute with
the gauge generators and the canonical rows but keep their actual
place in each electric primitive. The derivative of the spatial
commutator, the explicit two factors \(1/\beta\), and the original
partition derivative all occur. Equation (27) now explicitly bounds
the derivative of the unnormalized numerator divided by the fixed
original \(Z_m\). Its subsequent normalization correction gives

\[
4N\left\|\tfrac12\partial_\beta\log K\right\|_{\rho,16}
+13N^4
\le2^{13}N^4\left(\beta+\frac b\beta\right).
\]

Multiplying by the two complete current budgets and the spatial
sink sum gives the stated \(2^{41}N^7\) bound. The mass bound
and the unmarked \(2^{28}N^3\) bound follow with the same exact
spatial factor. These are derivatives at fixed other bare parameter;
the upper-bound function b is not differentiated in place of the
physical integral.

## 5. Original determinant, defect and remaining scope

Equation (29) is the exact derivative of the displayed normalized
determinant ratio on \(c_2>0\). It retains the connected last
term and uses the full chi Gram bound only after expansion. The
common physical partition cancels algebraically; no independent
partition floor is added. Each product of two physical amplitudes
continues to mean two independently integrated physical histories.
No same-history replacement is used.

The original B0 relation is justified by the pinned full physical
strip identity, not by an identity of coincident bare polynomials.
The complete cubic defect and its explicit coupling derivative
remain when differentiating that identity. The explicit mass term
cancels from the determinant while its implicit physical responses
remain. The ratio calculation does not replace the original RC
prescription by a different mass coordinate.

The theorem retains all physical fields, spinor/color components,
clover leaves, density factors and coincident first-response contacts.
Its displayed constants concern the stated two-current correlators
and their first marks; it does not claim the same constants for an
arbitrary larger external-source product. Substituting the exact
signed-cap bound for b gives polynomial finite-volume growth, but
does not make that growth small relative to an unknown determinant.
The condition \(c_2>0\) in Section 7 is explicit. This review does
not infer a new universal strictness theorem from transfer injectivity.

Accordingly the result is an additional physical-response supplier.
It is not the proof credited to the new B08.2.1 domain atom, and it
does not complete B08.2.2, B08.3, B08.4, B08.5 or original B08.

## 6. Frozen read-only verification

I checked the four author-announced hashes before running

```sh
python3 -I -B verify_polynomial_full_current_response.py --check
```

from the response directory. The process exited zero and reported
**163521 exact declared checks; certificate unchanged**. I rehashed
the four frozen objects afterward. The companion snapshot records
their byte counts, SHA256 and Git blob hashes.

The finite checks have their stated finite scope: complete Laurent
coefficients through formal degree 24; 40716 heat placements;
all 64 states of the six-mode mixed-density fixture, one coherent
word at each degree zero through twelve, and all 36 canonical
contacts; and the entire eight-state auxiliary current fixture with
its four spinor outputs and full first derivatives. The latter's
periods 12, 15 and 18 test an algebraic trace identity, not the
physical theorem's period restriction. I also inspected the checker
for missing middle and endpoint derivatives, normalization marks,
and coincident heat cases. It detects these terms in its fixtures.

These checks support the analytic proof. They neither compute a
physical compact-gauge integral nor establish an infinite assertion
by finite sampling. The analytic proof, exact source pins and stated
scope are the basis of this acceptance.
