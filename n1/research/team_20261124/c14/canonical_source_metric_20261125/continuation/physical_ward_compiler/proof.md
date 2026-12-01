# The complete Wilson Ward-source compiler and exact scalar reality

Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra Pro,
agent `/root/milestone_route_audit`. Project date: 24 November 2026
(America/Los_Angeles). Bounded continuation of B08, with the live owners
of Issues 15 and 78 unchanged. Scientific inputs and exact blobs are in
[sources_manifest.json](sources_manifest.json).

## 1. Result and execution boundary

This packet constructs the actual six Wilson current integrands of PR75
as complete finite polynomial circuits, supplies an executable exact
expander into the published rational certificate interface, proves their
scalar reality before Haar integration, and executes a complete-period
noncommuting check at

\[
N=6,\qquad t=2,\qquad N^4=1296,
\qquad 4N^4=5184,\qquad12N^4=15552.
\tag{1}
\]

The source circuit has all 5,184 original SU(2) links, 20,736 real quaternion
coordinates and 15,552 original Majorana coordinates. It represents the
complete source polynomial by an all-degree complementary-Pfaffian oracle;
it does not materialize its exponentially many exterior coefficients.

The six gauge integrals have not been evaluated. The complete monomial
input to the old certificate engine has not been materialized, and no
physical Wilson root is certified. The new result removes an explicit
source-convention and scalar-reality gap in that interface; it supplies
no positive Ward-response estimate or B08 completion.

## 2. Exact physical conventions and a valid separated period

The condition is PR75 at
`437bce05fdfb2d49052d14d78b1ffa0555028145`, using the full current identity
at `255e23b6e4dfc9ea0522f70b12f82e95eaeb534a`.
The prescribed period satisfies \(3\mid N\), \(N\ge6\), \(t=N/3\).
Period three is rejected by the implementation: it does not satisfy the
separated support hypothesis in PR75.

The color generators are \(T_a=-i\sigma_a/2\), and every link is
represented by its complete real quaternion,

\[
U=u_0\mathbf1-i\sum_{a=1}^3u_a\sigma_a,
\qquad \sum_{a=0}^3u_a^2=1.
\tag{2}
\]

The quaternion vector in a product contains the ordinary cross product
with a plus sign. Thus the adjoint matrix is the vector part of
\(U(0,e_a)U^{-1}\), with its complete three color columns retained.
The reverse Wilson hop uses its transpose. The original matrix is

\[
D_W(m)=m+4-\frac12\sum_{\mu=0}^3
\left[(1-\gamma_\mu)T_\mu+(1+\gamma_\mu)T_\mu^\dagger\right].
\tag{3}
\]

Only the fermionic temporal seam has an antiperiodic sign. The compact
gauge paths, spatial spin structure and all temporal gauge holonomies
remain periodic/integrated in the original conventions. The compiler
records both orientations of every hop; on (1) there are 10,368 oriented
hops and 216 forward links crossing the fermionic seam.

For every site and every one of the six curvature planes it compiles
the four original oriented clover words. From
\(U_p-U_p^{-1}=4\sum_a(u_p)_aT_a\), the exact color coefficient is

\[
F_{\mu\nu}^a(x)=\frac12
 \sum_{p\in\operatorname{clover}_{\mu\nu}(x)}(u_p)_a.
\tag{4}
\]

There are 31,104 such ordered words on (1). All 7,776 original plaquettes
also remain in

\[
S_W/4=\sum_p(1-(u_p)_0),\qquad0\le S_W/4\le15552.
\tag{5}
\]

The current rows are exactly
\(\chi=\gamma(F^a)\lambda^a\),
\(S_0=\gamma(F^a)\gamma_0\lambda^a\) and
\(T_0=\sum_{i,a}\gamma_iF_{0i}^a\lambda^a\).
The probe is the complete \(\chi(0)\), including all electric and magnetic
planes. Every spatial translate is summed. The current derivatives retain
both terms at times \(t+1\) and \(t-1\), with coefficients \(1/2\) and
\(-1/2\). Their exact four-spinor identity is

\[
S_0=\gamma_0\chi-2T_0.
\tag{6}
\]

No toron, holonomy, harmonic-curvature or nonconstant gauge variable is
excluded. These are original compact-link polynomials; no Gaussian
curvature replacement or zero-mode prescription enters the construction.

## 3. Complete Pfaffian coefficients, ordering and kernel strata

The computational order is lexicographic site, adjoint color, then the
original four spinor positions. This is an ordering of the full field.
In the exact PR75 Clifford frame, \(\operatorname{Pf}C=-1\) for each
four-spinor/color block, so the full charge orientation is
\((-1)^{3N^4}\), equal to one for (1).

The fermion matrix is the full skew matrix \(CD_W\). The oriented vacuum
coefficient is \(\operatorname{Pf}(CD_W)/\operatorname{Pf}C\), with
the full charge matrix understood in the denominator. For ordered distinct
indices \(i<j\), using zero-based computational indices only in this formula,

\[
\int d_C\lambda\,e^{-\lambda^TCD_W\lambda/2}\lambda_i\lambda_j
=(-1)^{i+j}
 \frac{\operatorname{Pf}((CD_W)_{\widehat i\widehat j})}
      {\operatorname{Pf}C}.
\tag{7}
\]

Reversing their order changes the sign. More generally, for any even
ordered list of distinct original coordinates, the coefficient is the
complementary Pfaffian times \((-1)^{\sum i}\), the permutation sign
which orders the list, and the same charge orientation. A repeated
generator or odd degree gives zero. This is the implemented
`original_source_coefficient(ordered_indices)` interface. It includes the
empty list, arbitrary contacts and full saturation. At full saturation on
(1) it returns exactly one; a single permutation changes it to minus one.

The sign follows directly by extracting the complementary monomial in
the negative quadratic exponential. Its degree contributes
\((-1)^{6N^4-k}\), and reordering the complementary monomial past the
\(2k\) selected generators contributes \((-1)^{\sum i+k}\).
Their product is \((-1)^{\sum i}\), since \(6N^4\) is even.

For the current source rows, the four-by-four correlation has the original
ordering \(\Phi_\alpha\chi_\beta\). If their complete coefficient matrices
are written as \(\Phi=h^\Phi\lambda\), then the scalar contraction
\(\operatorname{tr}(M\mathcal G)\) has exterior two-source coefficient

\[
(h^\Phi)^T M^T h^\chi,
\qquad M=C\ \text{or}\ C\gamma_0.
\tag{8}
\]

Equation (8), including the transpose, is used without changing the
original spinor basis. The program evaluates every entry of these complete
source tensors, including their intermediate imaginary coefficients.

The Pfaffian expander uses its exact first-row recursion and the actual
sparse Wilson entries. It never divides a source coefficient by a
background Pfaffian or Dirac determinant. Consequently (7) and every
source degree remain defined at all kernel strata.

The six-channel condition uses only \(s_i,\tau_i,c_i\) by its original
definition. This compiler does **not** separately materialize the cubic
\(B_0\) insertion. Its relation to that complete defect uses the unchanged
Ward identity \(s_i+b_i+mc_i=0\). At \(N=6,t=2\), the probe gluino
is on slice zero and its clover links have both endpoints in
\(\{5,0,1\}\); the variation with parameter on slice two changes neither.
Thus \(Q_\xi\chi(0)=0\) by the actual separated support argument.
Differentiating the six compiled amplitude polynomials gives their full
four-gluino mass insertions. Rewriting that response in the \(b_i\)
formula uses the original four- and six-gluino contributions of the cubic
defect. The arbitrary-degree oracle represents their minors, but no
separate compiled \(B_0\) output or verification of its full polynomial
has been claimed here.

## 4. Pointwise scalar reality over the unconstrained polynomial ring

All operations in the generic expander initially take place in
\(\mathbb Q(i)\), with the real mass and every real quaternion coordinate
treated as independent formal variables. The coefficient conversion to
\(\mathbb Q\) requires an identity; it is not a numerical discard of
imaginary parts.

In the exact original Clifford frame one has

\[
\begin{gathered}
(\gamma_1\gamma_3)^*=\gamma_1\gamma_3,
\qquad(\gamma_1\gamma_3)^T=-(\gamma_1\gamma_3),
\qquad(\gamma_1\gamma_3)^2=-\mathbf1,\\
\det(\gamma_1\gamma_3)=1,
\qquad[\gamma_1\gamma_3,C]=[\gamma_1\gamma_3,\gamma_0]=0,\\
(\gamma_1\gamma_3)\gamma_\mu^*(\gamma_1\gamma_3)^{-1}
=\gamma_\mu\quad(\mu=0,1,2,3).
\end{gathered}
\tag{9}
\]

Here \(*\) means entrywise complex conjugation. On the full field, apply
the same invertible four-spinor matrix at every site and color. All adjoint
link coefficients and clover components are real polynomials. The reverse
adjoint polynomial equals the transpose of the forward one even before
the quaternion unit relations are imposed. Therefore

\[
(CD_W)^*=(\gamma_1\gamma_3)^T(CD_W)(\gamma_1\gamma_3)
\tag{10}
\]

as an unconstrained polynomial matrix identity. Pfaffian congruence and
determinant one imply that the oriented vacuum polynomial is real.
Every current row transforms as

\[
(h^\Phi)^*=(\gamma_1\gamma_3)^{-1}
                 h^\Phi(\gamma_1\gamma_3),
\qquad \Phi\in\{\chi,S_0,T_0\},
\tag{11}
\]

with the right factor acting on the full original field and the left
factor on its four output spinor positions.

On invertible matrices, insert (10)--(11) into the exact two-source
formula \(h^\Phi(CD_W)^{-1}(h^\chi)^T\operatorname{Pf}(CD_W)/
\operatorname{Pf}C\). It gives

\[
(\mathcal G^\Phi)^*=(\gamma_1\gamma_3)^{-1}
                      \mathcal G^\Phi(\gamma_1\gamma_3).
\tag{12}
\]

Both sides, interpreted by (7), are polynomials. Their equality extends
to every singular matrix and every unconstrained real quaternion value:
for each such value, the mass polynomial has nonzero monic leading
term, so sufficiently large real masses are invertible and determine
the polynomial identity. Varying all real coordinates then determines
each multivariate coefficient.

Since the two real trace matrices in (8) commute with
\(\gamma_1\gamma_3\), cyclicity in (12) proves

\[
\overline{\operatorname{tr}(C\mathcal G^\Phi)}
=\operatorname{tr}(C\mathcal G^\Phi),\qquad
\overline{\operatorname{tr}(C\gamma_0\mathcal G^\Phi)}
=\operatorname{tr}(C\gamma_0\mathcal G^\Phi).
\tag{13}
\]

Thus **all six complete scalar integrands have real rational polynomial
coefficients before Haar integration**, including every kernel stratum.
The adapter collects each entire channel in \(\mathbb Q(i)\), checks
that each final imaginary coefficient is exactly zero, and only then
returns its real rational coefficients. Its intermediate source tensors
are generally complex and are retained intact.

## 5. Exact mass-degree bounds and a full-field coefficient calculation

At fixed original links, the oriented vacuum polynomial is monic of
degree \(6N^4\). The formal large-mass inverse expands in powers of the
complete mass-independent matrix \(D_W(0)\). An entry between sites of
periodic lattice distance \(d\) vanishes in every power below \(d\),
because a hopping term changes the site by one link. The diagonal term
changes no site. This is an exact coefficient statement for the complete
matrix; it changes neither its action nor its field space.

Consequently the fixed-link source polynomials and their Haar integrals
satisfy

\[
\deg_m\widehat c_i\le6N^4-t-1,\qquad
\deg_m\widehat s_i,\ \deg_m\widehat\tau_i\le6N^4-t.
\tag{14}
\]

The hats here denote the original unnormalized amplitudes; the same
bounds hold for their integrands before gauge integration. Products must
still be formed after integrating the separate amplitudes. In particular
the original Ward numerator and determinant obey

\[
\deg_m P\le12N^4-2t,\qquad
\deg_m\widehat\delta\le12N^4-2t-1.
\tag{15}
\]

For (1), the first possible two-source degrees are 7,773 for \(c_i\)
and 7,774 for \(s_i,\tau_i\). The independent exact replay evaluates
their coefficients on one complete noncommuting gauge field. Every link
has scalar quaternion component \(3/5\), with vector component
\(\pm4/5\) on the coordinate-dependent axis specified in the replay;
all other vector components are zero. This specifies a point of the full
original gauge domain, not a change of the regulator or its integration.

| Original scalar channel | Mass degree | Exact coefficient before Haar integration |
|---|---:|---:|
| \(c_1\) | 7773 | \(-50073224/244140625\) |
| \(c_2\) | 7773 | \(15472552/244140625\) |
| \(s_1\) | 7774 | \(-59108/9765625\) |
| \(s_2\) | 7774 | \(440692/9765625\) |
| \(\tau_1\) | 7774 | \(9996/390625\) |
| \(\tau_2\) | 7774 | \(-9996/390625\) |

The coefficients are calculated in two ways: the exact shortest temporal
path with its full Wilson spin factor, and sparse multiplication by the
complete original \(-D_W(0)\), including both directions and the seam.
Every lower candidate coefficient vanishes in both calculations. The
nonzero table makes (14) sharp for the fixed-link polynomials at period
six. It does not assert that Haar integration preserves their leading
degree or sign.

## 6. Executable certificate interface and actual verification

[wilson_ward_compiler.py](wilson_ward_compiler.py) builds the full geometry,
source circuit and exact rational evaluations.
[certificate_adapter.py](certificate_adapter.py) implements the full
\(\mathbb Q(i)\) polynomial ring, complete sparse Pfaffian recursion,
arbitrary original exterior-source coefficients, all six scalar current
polynomials and the gauge-energy polynomial.

`expand_for_certificate()` returns the exact `MassIntegrand` and
`GaugePolynomial` dictionaries required by the existing published
`certify_ward_root.py` only after **all six expansions complete**.
`integrate_complete_input(...)` is an executable bridge to its
`shifted_weight`, `integrate_mass_polynomial`, `exponential_tail` and
`exponential_upper` functions. Their complete Haar moments and rigorous
exponential remainder remain in force. Work limits raise an explicit
exception; no incomplete or truncated source polynomial is returned as
an admissible certificate input.
The Pfaffian recursion is executed by an explicit work stack, with long
active-list and indexing-frame construction charged before allocation.
The implementation never increases Python's global recursion limit.

The exact replay command is

```sh
python3 -I -B verify_physical_compiler.py
```

The executed full-period checks cover all 31,104 ordered clover words by
independent two-by-two fundamental matrix multiplication; all 7,776 clover
covariance identities under a site-dependent noncommuting gauge
transformation; every original Wilson link and seam; all 2,160 current
source tensors and all 311,040 of their entries; (6), (9), the leading
mass coefficients above, full 15,552-generator saturation and its exact
permutation sign. It also verifies that an intentionally exhausted
expansion budget returns no partial certificate input.

All 7,776 clover planes are nonzero on the declared field. Of its 7,776
same-base direction pairs, 6,480 are noncommuting. Its exact gauge energy is

\[
S_W/4=5121792/625,
\tag{16}
\]

unchanged by the full site-dependent transformation. The generated
[compiled_period6.json](compiled_period6.json) contains the complete
physical circuit geometry; the
[finite certificate](physical_compiler_certificate.json) records exact
counts, coefficient hashes, scope and all six numbers above.

## 7. What the new physical source bound does and does not supply

PR93 at `0990c20ef270141628cdc9ca697c9189cbf3075d` proves complete mixed
local-mass/physical-source coefficient bounds in its stated source algebra,
including coincident contacts and saturation. For a uniform mass change
on all \(N^4\) sites its first-derivative envelope remains
\(6N^4/(1+m)\). This is an absolute upper bound. It does not determine
the sign or positive lower bound of the original quotient response

\[
P'\widehat\delta-P\widehat\delta'
\ \ge\ \kappa\widehat\delta^2,
\qquad \widehat\delta\ne0.
\tag{17}
\]

The compiler and (13) resolve how to represent the actual six scalar
inputs without a silent complex-coefficient reduction. They do not prove
(17), a signed determinant lower bound, a root enclosure at any coupling,
probe-independent renormalized mass matching or the required common
critical physical-source trajectory. PR81's complete harmonic-curvature
and ordered-limit hypotheses remain separate pinned results; they are
not replaced by this fixed-link computation.

The earlier finite-volume common-domain theorem remains valid at its
conditional scope. No assertion here turns the auxiliary replay of that
older engine, or the new complete-period algebraic compiler check, into
an executed interacting compact integral. B08, C14 and C15 receive no
completion points from this packet.
