# The complete clover current can saturate a thermal Wilson kernel

27 November 2026, America/Los_Angeles. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, `/root/physical_ward_research`.
Task: Issue 149, `cliff40-15`; Wilson–Majorana route; bounded B08.5/C14
obstruction. Input: `2ff35ee69e7c133c65a9efdfd465145e667ff2aa`, PR 166.
The live issue was read and remains open, assigned to `lbotao399-stack`.
No scientific status or milestone weight is changed by this calculation.

## 1. Claim and source conventions

Use the complete original operator, thermal sign, Majorana orientation,
four-leaf clover and four-spinor current in
[`current_and_ward.md`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2ff35ee69e7c133c65a9efdfd465145e667ff2aa/n1/research/stage30_20261124/wilson/ward/current_and_ward.md).
Its source conventions are those of
[`full_block_source_probe.md`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2ff35ee69e7c133c65a9efdfd465145e667ff2aa/n1/research/stage35_20261124/sources/full_block_source_probe.md).
In particular, \(P_{m,I}(U)\) denotes the ordered coefficient of the
**full** original Berezin source polynomial, \(w_m(U)=P_{m,\varnothing}(U)\)
its original oriented Pfaffian, and \(F\) the complete four-output row of
one original current \(S_\mu(x)=F\lambda\). Other original current and
source rows may be retained at the same time; the coefficient studied
below is still one of that unchanged complete polynomial's coefficients.

For every integer \(N\ge3\), including every original admitted period
\(3\mid N,\ N\ge36\), there is an explicitly specified compact gauge
configuration for which

\[
\dim\ker D_W(0)=4,\qquad w_0(U)=0,
\qquad P_{0,I}(U)\ne0\quad (I\text{ consists of all four current tags}).
\tag{1}
\]

On this same field the exact finite-\(N\) limit is

\[
\boxed{
\lim_{\substack{m\to0\\m\ne0}}
m^2\frac{|P_{m,I}(U)|}{|w_m(U)|}
=\frac{4096}{625N^8}.}
\tag{2}
\]

All full physical matrices and all four output spinors remain in (1)–(2).
This is an actual thermal Wilson configuration, not a freely chosen skew
matrix. It disproves any uniform **pointwise** estimate that bounds the
complete physical clover-current source norm by a finite multiple of
the original vacuum Pfaffian through bare zero mass. It makes no claim
that a gauge-integrated normalized current estimate is impossible.

## 2. Every original link of the configuration

Take the coordinates \(x_\mu\) in \(\{0,\ldots,N-1\}\), with periodic
gauge links. The links in direction 2 are

\[
U_{x,2}=\left(\frac{3I_2+4i\sigma_3}{5}\right)^{x_1}.
\tag{3}
\]

The temporal links are \(U_{x,0}=I_2\) for \(x_0<N-1\) and

\[
U_{x,0}=i\sigma_1\quad(x_0=N-1).
\tag{4}
\]

Every link in directions 1 and 3 is \(I_2\). Equations (3)–(4) specify
all \(4N^4\) original links. The matrix in (3) is unitary of determinant
one because \(3^2+4^2=5^2\); the same facts hold for (4). Every gauge
configuration used here therefore lies in the original compact domain.
No plaquette condition or additional field is imposed on that domain.

The complete adjoint action of the matrix in (3) at \(x_1=1\) is

\[
\operatorname{Ad}\!\left(\frac{3I_2+4i\sigma_3}{5}\right)
=\begin{pmatrix}
-7/25&24/25&0\\
-24/25&-7/25&0\\
0&0&1
\end{pmatrix},
\qquad
\operatorname{Ad}(i\sigma_1)=\operatorname{diag}(1,-1,-1).
\tag{5}
\]

These are the original full three-color transports. Equation (5) is
used only to evaluate them; it does not change the color space.

## 3. Exact full kernel, with the thermal sign

The original quadratic identity is

\[
\operatorname{Re}D_W(0)
=\frac12\sum_{\mu=0}^3(T_\mu-I)^\dagger(T_\mu-I).
\tag{6}
\]

Consequently \(D_W(0)\lambda=0\) implies
\(T_\mu\lambda=\lambda\) in every direction. Conversely those four
equalities make the complete original Wilson matrix vanish on the
field. No inverse is used at this step.

Since the direction-1 and direction-3 links are identity and the
nonseam temporal links are identity, a parallel field is independent
of \(x_1,x_3,x_0\). At \(x_1=0\) the direction-2 links are also identity,
so it is independent of \(x_2\). It is therefore a constant full
color-spinor field on the fundamental cell.

At \(x_1=1\), its color vector must be fixed by the first full matrix
in (5). Its transverse determinant is exactly

\[
\det\begin{pmatrix}-32/25&24/25\\-24/25&-32/25\end{pmatrix}
=\frac{64}{25}>0.
\tag{7}
\]

Thus its color lies along the original third color, with the entire
four-spinor unrestricted. At the temporal seam the **original**
antiperiodic gluino sign multiplies the second matrix in (5) by minus
one. It therefore fixes this same third color. Hence these fields are
indeed parallel through the seam, and there are exactly four of them.

This proves the first equality in (1) at every \(N\ge3\). It also proves
that \(D_W(0)^\dagger\) vanishes on exactly the same four-dimensional
kernel: both its Hermitian and anti-Hermitian terms vanish on parallel
fields. A generalized zero eigenvector would satisfy
\(D_W(0)u=v\ne0\) for a kernel vector \(v\), which is impossible because

\[
\langle v,D_W(0)u\rangle
=\langle D_W(0)^\dagger v,u\rangle=0
\ne\langle v,v\rangle.
\tag{8}
\]

The full determinant consequently has a zero of order exactly four
at \(m=0\), and the full oriented Pfaffian has a zero of order exactly
two. The other eigenvalues remain present in these statements.

## 4. Evaluate all original clovers at the current site

Use \(x=(1,1,0,0)\). Every one of the four oriented leaves in the
original \(12\)-clover has product
\((3I_2+4i\sigma_3)/5\): its direction-1 interval is either \(0\to1\)
or \(1\to2\), and (3) gives the same ratio in each case. Therefore

\[
F_{12}(x)
=\frac18\,4\left(
\frac{3I_2+4i\sigma_3}{5}
-\frac{3I_2-4i\sigma_3}{5}\right)
=\frac{4i}{5}\sigma_3=-\frac85T_3.
\tag{9}
\]

All other unordered curvature planes vanish at this site. The temporal
leaves based at \(x_0=1\) use only the nonseam time intervals \(0\to1\)
and \(1\to2\), including when \(N=3\). Their spatial links have no
time dependence. Direction 3 is identity and (3) has no \(x_3\)
dependence. Thus the asserted vanishing follows by evaluating each
ordered four-link product, not by removing any clover term.

The full ordered curvature sum includes \(F_{21}=-F_{12}\), so the
original factor \(1/2\) gives exactly

\[
\gamma(F^3(x))=-\frac85\gamma^{12},\qquad
S_\mu(x)=-\frac85\gamma^{12}\gamma_\mu\lambda^3(x).
\tag{10}
\]

The last equation evaluates the existing color contraction on this
particular field. It retains the full four-spinor output. Each
\(\gamma^{12}\gamma_\mu\) is invertible and has determinant one.
The original current therefore acts invertibly on the entire four-spinor
kernel found in section 3. In particular the current does **not**
annihilate that kernel.

## 5. The four-source coefficient is nonzero

Append the four current tags in their original order after the physical
rows. The complete coefficient is the full augmented Pfaffian

\[
P_{0,I}(U)
=\frac1{\operatorname{Pf}C}
\operatorname{Pf}\begin{pmatrix}
CD_W(0)&F^T\\-F&0_{4\times4}
\end{pmatrix}.
\tag{11}
\]

The original \(12N^4\) physical rows are all still in (11); the four
additional positions merely record the requested four Grassmann tags.
Indeed the action and source exponent together are minus one half of
the quadratic form of the displayed full augmented skew matrix. Its
half-dimension is \(6N^4+2\), which is even, so the minus sign in that
quadratic form changes neither its Pfaffian nor the four-tag coefficient.
Suppose a vector is annihilated by this complete matrix. Pair its first
equation with every vector in the four-dimensional kernel of \(CD_W(0)\).
Here the pairing is the transpose bilinear pairing appropriate to the
complete complex skew matrix: its right kernel is also its transpose
left kernel.
Since \(F\) maps that kernel invertibly to all four source outputs, this
forces the four source coordinates to vanish. The remaining first
equation places its physical vector in the kernel of \(D_W(0)\), and
the second equation then forces that vector to vanish as well. The
whole augmented matrix is invertible. Its Pfaffian is nonzero, proving
the last assertion in (1).

The earlier two-source vanishing at a bare-zero corank-four Wilson
kernel is fully consistent with this result: two insertions cannot
saturate all four kernel positions, while the four source coefficients
remain in the original physical polynomial and do saturate them here.

For the exact rate (2), a constant third-color kernel spinor has squared
norm \(N^4\) times its four-spinor norm. Using the normalized constant
kernel fields therefore gives the following complete four-spinor
residue of the original covariance:

\[
\lim_{\substack{m\to0\\m\ne0}}
m\,F D_W(m)^{-1}C^{-1}F^T
=\frac{64}{25N^4}\,
\gamma^{12}\gamma_\mu C^{-1}
(\gamma^{12}\gamma_\mu)^T.
\tag{12}
\]

Semisimplicity (8) makes the rest of this finite matrix Laurent
expansion regular at zero. Applying the original four-source Pfaffian
formula, its homogeneity of degree two, and
\(\operatorname{Pf}(ABA^T)=\det(A)\operatorname{Pf}(B)\), with
\(|\operatorname{Pf}(C^{-1})|=1\), gives

\[
\left(\frac{64}{25N^4}\right)^2
\left|\det(\gamma^{12}\gamma_\mu)\right|
\left|\operatorname{Pf}(C^{-1})\right|
=\frac{4096}{625N^8},
\tag{13}
\]

which is (2). For \(N=3\) this coefficient is exactly
\(4096/4100625\). Rescaling the four current rows to the canonically
normalized fine physical current \(a^{-7/2}S_\mu/g\) multiplies (2)
by exactly \(a^{-14}g^{-4}\); it cannot turn this nonzero residue into
a pointwise cancellation.

## 6. Classify all bare-zero kernel dimensions

The following strengthening was proposed by the coordinator /root and
proved here from the complete original transport equations. It applies
to every compact gauge field, not only (3)–(4).

Equation (6) identifies the kernel with the parallel color sections
tensored with the entire four-spinor space. Evaluation at any one
vertex is injective on parallel sections: all other values are fixed
by transport on the connected lattice. Following the original time
cycle once, the original thermal minus sign requires the adjoint
temporal holonomy to act as minus one on every such color value.
All color transport equations are real, so their complex solution
space is the complexification of their real solution space; the same
dimension can be counted using real parallel color sections.

An element of \(SO(3)\) has at most two independent minus-one
eigenvectors. This follows directly from its orthogonality and
determinant one: three independent minus-one eigenvectors would make
it equal to \(-I_3\), whose determinant is minus one. Consequently

\[
\boxed{\dim\ker D_W(0)\in\{0,4,8\}.}
\tag{14}
\]

If the dimension is eight, there are two independent parallel color
sections. Every original plaquette holonomy fixes both of their values
at its base point. A proper orthogonal three-dimensional matrix fixing
two independent vectors fixes their cross product as well, and is
therefore the identity. Thus, at every plaquette,

\[
\operatorname{Ad}(U_p)=I_3,\qquad U_p\in\{I_2,-I_2\},
\qquad U_p-U_p^{-1}=0.
\tag{15}
\]

The second conclusion follows because the kernel of the full adjoint
map of \(SU(2)\) consists exactly of its two central elements: a
fundamental matrix commuting with all three Pauli matrices is scalar,
and unitarity and determinant one make that scalar plus or minus one.
All four leaves in every original clover therefore give zero, and
every original clover current row vanishes everywhere. At such a field,
the complete source polynomial made solely from these current rows is
identically zero, including its vacuum coefficient. This does not
discard any mixed raw-source coefficient: raw source rows remain
capable of saturating the eight-dimensional kernel.

Together, (1) and (14)–(15) distinguish the only two nontrivial kernel
possibilities. A four-dimensional kernel can be saturated by the full
physical clover current. An eight-dimensional kernel forces all
original clovers to vanish. The original four-spinor and thermal
conditions are necessary for both conclusions.

## 7. The failed estimate and the remaining physical question

A tempting kinetic estimate controls the action of a plaquette
holonomy difference on a gluino. Its infinitesimal curvature counterpart
is a commutator with the curvature. It does not control the original
color contraction \(F^a\lambda^a\). Equations (6), (9) and (10) show
the distinction on the complete physical field: the kinetic quadratic
form is zero on the kernel, while the clover-current row is nonzero.
Therefore no finite constant can satisfy

\[
F^\dagger F\le
\text{that constant}\,\operatorname{Re}D_W(0)
\tag{16}
\]

for this actual current row on the full compact domain. The proposed
kinetic domination was considered and rejected for precisely this reason.

The earlier exact gauge cancellation for a raw adjoint output does not
apply: the clover and gluino adjoints are contracted into a gauge singlet
spinor. Equation (1) also shows that full kernel saturation is a real
physical current issue, rather than a possibility confined to unrelated
skew matrices. It does not assert that this field lies on a diagnostic
theta interface or that a particular integrated theta coefficient is
nonzero.

The configuration is a retained physical configuration, not an ensemble
substitution. It does not disprove an integrated estimate that treats
near-kernel neighborhoods with their original gauge measure and signed
partition. Such an estimate, on a domain containing the actual tuned
masses and with the required full physical current, remains necessary.
No source family, mass range, physical gap, regulator or historical
theta-zero milestone has been altered.

## 8. Exact finite verification

`verify_clover_current_kernel_obstruction.py` reconstructs the complete
\(3^4\) field and all \(972\) original Wilson rows. It checks the full
thermal transport, all six four-leaf clovers at the current site, the
original charge skewness and complete four-spinor current. Exact rank
calculations reduce the actual Gaussian-rational entries, whose
denominators are all invertible modulo \(65537\), to that finite field
with \(i\) sent to \(256\). A nonzero minor after this reduction is a
valid nonzero minor over the original exact coefficient field. This
does not assert a homomorphism on the entire field of Gaussian rationals.
Explicit four kernel
vectors supply the matching upper rank bound. The full \(976\times976\)
augmented matrix is also checked. No floating point tolerance or omitted
physical row is used.

These finite checks certify only their complete finite fixture. The
arbitrary-\(N\) statement and exact mass limit follow from sections 2–5.
A separate internal AI review is required for acceptance of this
obstruction; no external human refereeing or formal proof is claimed.
