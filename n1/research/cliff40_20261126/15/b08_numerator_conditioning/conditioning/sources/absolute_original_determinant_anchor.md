# An absolute anchor for the original Wilson Ward determinant

Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra Pro,
/root/b08_scope_35. Task: original Wilson B08, Issue 149 / cliff40-15
under Issues 104 and 15. Scientific input:
9b4dac37de58729ce0734963ab47e287e1cfee33.

**Status: complete candidate proof for distinct analytic review.**
The argument concerns the original theta-zero Wilson law. It does not
assign a score, locate a critical root, or assess the general-theta family.
The exact imported files and their immutable provenance are recorded in
[source_registry.json](source_registry.json).

Imported ingredients are the [original condition](sources/original_condition.md),
the [current normalization](sources/current_and_ward.md), the
[separated polynomial degree and original mass-response bounds](sources/original_ward_running_domains.md),
the [complete compact spinor contraction](sources/compact_ward_root.md),
the [electric four-leaf derivative identity](sources/full_physical_chi_faithfulness.md),
the [positive full transfer and holonomy theorem](sources/source_transfer_theorem.md),
the [Wilson character eigenvalues](sources/strictness_attempt.md), and
the [original physical normalization](sources/wilson_mass_normalization.md).
The failed strictness route in the character note is not used.

## 1. Statement in the original physical normalization

Keep the complete original compact Wilson--Majorana integral, periodic
gauge links and spatial spin, antiperiodic temporal spin, all original
clover leaves and four spinor output positions. Assume

\[
 3\mid N,\qquad N\ge36,\qquad t=N/3,\qquad \beta=4/g^2\ge4,
 \qquad |m|\le1/2592.
\tag{1}
\]

The quantities \(c_i,\tau_i,s_i,Z_N,\widehat\delta,\delta\) have exactly
their meanings in the original condition:

\[
 \widehat\delta=\widehat c_1\widehat\tau_2-
                   \widehat c_2\widehat\tau_1
              =Z_N^2\delta,\qquad
 \delta=c_1\tau_2-c_2\tau_1.
\tag{2}
\]

Every product in (2) retains two independent complete integrations.
Coefficient extraction below is applied to the original mass polynomial,
not to a replacement physical measure.

**Theorem.** At every pair \((N,\beta)\) in (1), the mass degree is exactly

\[
 \deg_m\widehat\delta=12N^4-2N/3-1,
\tag{3}
\]

and its leading coefficient satisfies

\[
 \boxed{
 [m^{12N^4-2N/3-1}]\widehat\delta
 \ \ge\
 \frac{3072\,e^{-48\beta N^4}}
      {(10816\beta^2)^{2N/3}}>0.}
\tag{4}
\]

Here the square-bracket operation means the coefficient of the displayed
power of the original bare mass. In particular there is no exceptional
positive coupling in the range \(\beta\ge4\).

For every real interval \([m_-,m_+]\subset[-1/2592,1/2592]\) of positive
length, there is a closed subinterval of length at least

\[
 \frac{m_+-m_-}{2(12N^4-2N/3)}
\tag{5}
\]

on which the original normalized determinant satisfies

\[
\boxed{\begin{aligned}
 |\delta(m,\beta)|\ge{}&
 \frac{3072\,e^{-48\beta N^4}}
 {(10816\beta^2)^{2N/3}(8+1/2592)^{12N^4}}\\
 &\times
 \left(\frac{m_+-m_-}{4(12N^4-2N/3)}\right)^{12N^4-2N/3-1}.
\end{aligned}}
\tag{6}
\]

The same subinterval has the previously proved relative bound

\[
 \left|\partial_m\log|\delta|\right|
 \le
 \frac{4(12N^4-2N/3-1)(12N^4-2N/3)}{m_+-m_-}
 +\frac{12N^4}{1-1/2592}.
\tag{7}
\]

These conclusions hold on every prescribed running family
\(\beta_N=4\log N/K_0\), for every fixed \(K_0>0\) and all its periods
satisfying (1). All constants in (4)--(7) are explicit. They are small
absolute anchors, not a claimed power-law signal at a critical mass.
The subinterval need not contain a zero of the original Ward numerator.

## 2. The exact leading coefficient, with all spinor matrices retained

The old separated-support proof establishes
\[
 \deg_m\widehat c_i\le6N^4-t-1,\qquad
 \deg_m\widehat\tau_i\le6N^4-t.
\tag{8}
\]
We now calculate the coefficients at those highest possible powers.

Write \(m+4\) in the full Wilson matrix (original current, equation (2)).
The finite resolvent identity used in the old degree proof shows that
the coefficient connecting gluino sites \(0\) and \((t,\boldsymbol x)\)
at order \((m+4)^{-t-1}\) is zero unless \(\boldsymbol x=0\).
At that site its only contributing walk is the straight temporal path.
It is exactly

\[
 \frac{I+\gamma_0}{2}\,
 \operatorname{Ad}
 \left(U_{0,0}U_{1,0}\cdots U_{t-1,0}\right)^{-1}.
\tag{9}
\]

The adjoint product is understood between the original endpoint color
frames. Reversing both endpoint conventions transposes this real
orthogonal matrix and leaves the contractions below unchanged.
The coefficient \((I+\gamma_0)/2\) in (9) is the product of the actual
Wilson hopping matrices on that path; it is not a change of the
original spinor field. The other temporal orientation has length
\(N-t>t\), so its antiperiodic sign first occurs at lower mass degree.
All other walks and the full resolvent remainder remain in those lower
coefficients.

The oriented vacuum Pfaffian has leading coefficient one at degree
\(6N^4\) in \(m+4\). Thus the coefficient of a separated complete
two-gluino minor is obtained by multiplying (9) by that leading
coefficient. No inverse at a background kernel enters this identity:
the large-mass resolvent calculates a coefficient of an already complete
polynomial, and that coefficient identity is valid at every mass.
Replacing \(m+4\) by \(m\) does not change a highest-degree coefficient.

For clarity only in this coefficient calculation, let \(E(u)\) denote
the full unnormalized pure-gauge integral

\[
 E(u)=\int dU\,e^{-S_W/g^2}
 \sum_{i=1}^3
 \left\langle
 F_{0i}(u,\boldsymbol0),
 \operatorname{Ad}
 \left(U_{0,0}\cdots U_{u-1,0}\right)^{-1}
 F_{0i}(0,\boldsymbol0)
 \right\rangle_{\mathrm{color}},
\tag{10}
\]

where \(\langle F,G\rangle_{\mathrm{color}}=\sum_aF^aG^a\)
is the original color inner product. Let \(B(u)\) denote the same
integral with the sum over the three spatial planes \(i<j\), using
\(F_{ij}\) at both ends. Every curvature in these two definitions is
the complete four-leaf curvature. The full compact gauge integral in
(10) has no fermion determinant because it is the coefficient of the
highest vacuum mass power, which equals one. These integrals calculate
a coefficient of the original fermionic law; they do not replace that
law at finite mass.

The original Majorana source contraction is
\(-\operatorname{tr}(\Gamma P D_W^{-1}Q)\), with
\(\Gamma=I,\gamma_0\), as in the compact Ward calculation. The full
Clifford traces, for any electric or magnetic plane, give

\[
\begin{array}{c|cc}
 \text{sink and source plane}&\Gamma=I&\Gamma=\gamma_0\\ \hline
 \chi\text{ with }F_{0i}\text{ at each end}&2&-2\\
 \chi\text{ with }F_{ij}\text{ at each end}&2&2\\
 T_0\text{ with }F_{0i}\text{ at the probe}&-2&2 .
\end{array}
\tag{11}
\]

For example these are the traces of
\(-\gamma_0\gamma_i(I+\gamma_0)\gamma_0\gamma_i/2\),
\(-\gamma_i\gamma_j(I+\gamma_0)\gamma_i\gamma_j/2\), and
\(-\gamma_i(I+\gamma_0)\gamma_0\gamma_i/2\), with the optional
left factor \(\gamma_0\). All unequal-plane traces vanish by the same
Clifford identities. This calculation keeps the complete spinor
matrices and all three color contractions.

Consequently

\[
\begin{aligned}
 [m^{6N^4-t-1}]\widehat c_1&=2(E(t)+B(t)),\\
 [m^{6N^4-t-1}]\widehat c_2&=2(B(t)-E(t)),\\
 [m^{6N^4-t}]\widehat\tau_1&=E(t-1),\\
 [m^{6N^4-t}]\widehat\tau_2&=-E(t-1).
\end{aligned}
\tag{12}
\]

The last two signs include the original factor \(-1/2\) multiplying
the earlier slice in the centered difference. The later slice has
distance \(t+1\), hence lower degree. Substituting (12) into the
two independently integrated products in (2) gives exactly

\[
 \boxed{
 [m^{12N^4-2t-1}]\widehat\delta=-4B(t)E(t-1).}
\tag{13}
\]

The electric--electric terms cancel in this coefficient of the
determinant. No electric or magnetic term is removed from an original
amplitude.

## 3. Exact transfer representation of the adjoint temporal line

This section proves the signs and quantitative bounds for the two
complete gauge integrals in (13).

There are \(3N^3\) spatial links on a time slice. On their complete
normalized Haar space, keep the original pure Wilson convolution
\(K\) and spatial density \(v\):

\[
\begin{aligned}
 K(U,V)&=\prod_{\ell\ {\rm spatial}}
 \exp\left[-\beta\left(1-\tfrac12\operatorname{tr}
                         (U_\ell^{-1}V_\ell)\right)\right],\\
 v(U)&=\prod_{p\ {\rm spatial}}
 \exp\left[-\beta\left(1-\tfrac12\operatorname{tr}U_p\right)\right],
 \qquad M=v^{1/2},\qquad T=MKM.
\end{aligned}
\tag{14}
\]

There are \(3N^3\) spatial plaquettes, so

\[
 e^{-6\beta N^3}\le v\le1,\qquad
 \|M^{-1}\|\le e^{3\beta N^3},\qquad
 0<T\le I\text{ in operator norm}.
\tag{15}
\]

The last notation means that \(T\) is positive, injective and
\(\|T\|\le1\), not a lower spectral-gap bound.

Here are the complete spaces needed by the original temporal line.
The neutral space consists of all square-integrable gauge-invariant
functions of the spatial links. The adjoint space at the origin consists
of all square-integrable three-component functions satisfying

\[
 f(U^h)=\operatorname{Ad}(h_{\boldsymbol0})\,f(U)
\tag{16}
\]

for every spatial site gauge transformation \(h\). Inner products use
the full normalized Haar integral and the full color inner product.
No extra dynamical field is integrated in (16). It is the exact
endpoint transformation law of the adjoint line already present in
(10). We write \(T_0,T_{\mathrm{adj}}\) for the restrictions of
(14), acting componentwise in the second case.

Explicitly, on the complete scalar and color-valued Haar spaces the
site-gauge representations are
\[
 (R_0(h)f)(U)=f(U^{h^{-1}}),\qquad
 (R_{\mathrm{adj}}(h)f)(U)
   =\operatorname{Ad}(h_{\boldsymbol0})f(U^{h^{-1}}).
\tag{16a}
\]
The invariant vectors of these two representations are exactly the
two spaces just defined. Both \(K\) and \(M\) commute with the respective
full representations.

To verify the trace dictionary, perform the ordinary periodic temporal
gauge change, retaining the final temporal holonomy at every spatial
site. The product on the selected straight segment becomes the identity
between its transported endpoint frames. Haar integration of the
remaining holonomy enforces the neutral transformation law outside
the segment and (16) inside it. Equivalently, for a covariant vector
function \(F(U)\), multiplication by \(F\) intertwines the two complete
site-gauge representations:

\[
 R_{\mathrm{adj}}(h)\,F=F\,R_0(h).
\tag{17}
\]

Composing the full kernels with this identity and integrating the final
holonomy gives the same color contraction as (10), with coefficient
one. The three-dimensional fiber inner product is exactly its sum over
color; there is no division or multiplication by three. This follows
also directly by expanding the product of the adjoint matrices along
the line before each intermediate Haar integration. Each intermediate
color index is contracted once, and the two endpoint indices are
contracted with the two original clovers.

Here is the trace version with that holonomy left explicitly integrated.
For a complete neutral-to-adjoint mark \(J\) below, and nonnegative
integers \(a,b\),
\[
\begin{aligned}
 &\operatorname{Tr}_0(T_0^aJ^\dagger T_{\mathrm{adj}}^bJ)\\
 &\quad=\int dh\,
 \operatorname{Tr}_{L^2(dU)}
 \left(R_0(h)T^aJ^\dagger(T\otimes I_3)^bJ\right)\\
 &\quad=\int dh\,dk\,
 \operatorname{Tr}_{L^2(dU)}
 \left(R_0(h)T^aJ^\dagger
       R_{\mathrm{adj}}(k)(T\otimes I_3)^bJ\right).
\end{aligned}
\tag{17a}
\]
The second equality follows from
\(R_{\mathrm{adj}}(k)J=JR_0(k)\), cyclicity of the trace and
normalized Haar invariance. Thus its extra integral is exactly one,
not a change in a charge multiplicity. The first equality is the
ordinary compact-group invariant-trace identity: decompose each
finite-dimensional eigenspace of the positive trace-class \(T\)
under the complete gauge group and integrate its character. Equivalently
it follows by applying the bounded Haar averaging operator to a
trace-class word. Absolute trace convergence follows from the
Hilbert--Schmidt bounds below and the positive transfer powers.

Choose the temporal cut in the unmarked gap outside the two clover
strips. Expanding the middle line of (17a) as an integral of complete
kernels gives one factor \(v\) per slice and one Wilson kinetic factor
per temporal plaquette. The remaining \(h\) is the original unintegrated
temporal holonomy at that cut. Inside the segment the color-valued
kernels multiply by \(I_3\) in temporal gauge; undoing that gauge
change restores precisely the ordered adjoint link product in (10).
At the two marks the fiber contraction gives the original color
inner product. This checks the normalization, charge law and all
temporal steps directly against the unnormalized gauge integral.

Use a two-step mark centered at the source slice, so that the complete
past and future halves of an electric clover are both retained. For a
spatial plane its neutral-to-adjoint mark is

\[
 J_{ij}=MK\bigl(vF_{ij}\bigr)KM.
\tag{18}
\]

For an electric plane let \(D_i^a\) be exactly the skew derivative
used in the original full-current proof: the sum of the left derivative
on the outgoing direction-\(i\) link and the based right derivative
on the incoming direction-\(i\) link at the origin. Both original links
are included. The original four-leaf identity and Haar integration by
parts give

\[
 J_{0i}=\frac1\beta MK\{D_i,v\}KM,\qquad
 \{D_i^a,v\}=2vD_i^a+(D_i^av).
\tag{19}
\]

The braces denote the two ordered compositions, and \(D_i\) retains
all three color rows. In detail, the derivative of each future Wilson
kernel gives \(+\beta q^a/2\), and that of each past kernel gives
\(-\beta q^a/2\), in the original based frame. Their difference divided
by \(\beta\) is the original half-sum of all four clover quaternion
rows. Moving the past derivative by Haar integration by parts
produces precisely \((D_i^av)+2vD_i^a\). This is the same gauge
calculation as equation (3) of the full-current faithfulness proof,
with its complete middle coefficient here equal to \(v\).
The based derivative itself satisfies
\(R_{\mathrm{adj}}(h)D_i=D_iR_0(h)\) on smooth functions: the
outgoing left and incoming right color generators both transform in
the origin's adjoint frame. Since \(v,K,M\) are gauge invariant,
this proves the same complete intertwining identity (17) for \(J_{0i}\).

The multiplication in (18) is real. The derivative in (19) is skew
adjoint, and \(v\) is real, so reversal of a magnetic mark is its
adjoint, whereas reversal of an electric mark is minus its adjoint.
The trace identities are therefore

\[
\begin{aligned}
 B(u)&=\sum_{i<j}\operatorname{Tr}_0
 \left(T_0^{N-u-2}J_{ij}^{\dagger}
                  T_{\mathrm{adj}}^{u-2}J_{ij}\right),\\
 -E(u)&=\sum_i\operatorname{Tr}_0
 \left(T_0^{N-u-2}J_{0i}^{\dagger}
                  T_{\mathrm{adj}}^{u-2}J_{0i}\right).
\end{aligned}
\tag{20}
\]

Both expressions are unnormalized: the original pure-gauge partition
has not been divided out. The two marks account for four temporal
steps; the remaining powers in (20) account for exactly \(N-4\).
The electric sign is its actual time-reflection sign. The time
separations used below have disjoint clover strips.

Every eigenvalue of \(T_0,T_{\mathrm{adj}}\) is positive. This follows
from strict positivity of every Wilson character coefficient, the
injectivity of \(K\), and bounded invertibility of \(M\). Their
eigenvalues are at most one by (15). Formula (20) sums the complete
spaces, including every gauge harmonic. It gives nonnegative summands
for every plane and justifies bounding the full sums by a positive
contribution from any one original plane.

## 4. Explicit lower norms of the complete marked kernels

For one Wilson link, the convolution eigenvalue in the representation
of dimension \(l+1\) is

\[
 \lambda_l=\frac{2e^{-\beta}}{\beta}
 \sum_{k=0}^{\infty}
 \frac{(\beta/2)^{l+1+2k}}{k!(l+1+k)!}
 \ \ge\
 e^{-\beta}\frac{(\beta/2)^l}{(l+1)!}.
\tag{21}
\]

All summands are positive. Also \(\operatorname{Tr}K=1\) on the
complete scalar Haar space, since its diagonal kernel is one. For
\(\beta\ge4\), the eigenvalues with \(l=0,1,2\) are respectively
at least \(e^{-\beta},e^{-\beta},(2/3)e^{-\beta}\).

Only the following test functions use these three estimates. They do
not restrict the kernels or their trace spaces. Let \(f\) be half the
fundamental trace of one spatial plaquette in plane \((1,2)\) based
at the origin, and set \(h=D_1f\), with all three color rows retained.
The incoming direction-1 link does not occur in that plaquette.
Normalized SU(2) Haar integration gives

\[
 \|f\|_2=\frac12,\qquad
 \|h\|_2=\frac{\sqrt3}{4},\qquad
 \|fh\|_2\le\|h\|_2,\qquad |f|\le1.
\tag{22}
\]

Indeed the four plaquette links multiply to a Haar-distributed SU(2)
matrix. Its four quaternion coordinates have second moment \(1/4\);
the three derivatives of its scalar coordinate are half its three
vector coordinates.

Each term of \(f,h\), and each leaf of \(F_{12}\), has fundamental
degree one on four spatial links. Its \(K^{-1}\) norm is therefore
at most \(e^{3\beta N^3}\) times its ordinary norm. The product \(fh\)
has degree at most two on those same four links, so its \(K^{-1}\)
norm is at most
\((3/2)^4e^{3\beta N^3}\|fh\|_2
<6e^{3\beta N^3}\|h\|_2\).
The constant function has the first of these bounds as well.
All these inverses are applied only to the displayed finite
polynomials, where the positive eigenvalues (21) give an ordinary
finite sum.

For the full magnetic clover, the four different leaves have zero
cross Haar covariance. An edge occurring in one leaf only gives the
zero integral of a fundamental matrix coefficient. The diagonal
covariance gives, in the original normalization (4) of the current,

\[
 \|F_{12}\|_2^2=\frac34,\qquad
 \|F_{12}(U)\|_{\mathrm{color}}\le2.
\tag{23}
\]

Set \(x=M^{-1}K^{-1}F_{12}\), in the complete adjoint space, and
\(y=M^{-1}K^{-1}1\), in the neutral space. From (18),

\[
 \langle x,J_{12}y\rangle
   =\int dU\,v\,|F_{12}|^2
   \ge\frac34e^{-6\beta N^3}.
\tag{24}
\]

The bounds (15), (21)--(23) give
\(\|x\|\|y\|\le(\sqrt3/2)e^{12\beta N^3}\).
Cauchy--Schwarz and the inequality between operator and
Hilbert--Schmidt norms imply

\[
 \boxed{\|J_{12}\|_{\mathrm{HS}}^2
     \ge\frac34e^{-36\beta N^3}.}
\tag{25}
\]

For the electric mark use the exact commutator
\[
 [\{D_1^a,v\},f]=2vD_1^af.
\tag{26}
\]
Its full color contraction with \(h\) gives
\[
 \sum_a\left(
 \langle h_a,\{D_1^a,v\}f\rangle
 -\langle fh_a,\{D_1^a,v\}1\rangle\right)
 =2\int dU\,v|h|^2
 \ge\frac38e^{-6\beta N^3}.
\tag{27}
\]

Insert \(M^{-1}K^{-1}\) on each test function in the two inner
products and use (19). Their absolute sum is at most
\[
 \beta\|J_{01}\|
 e^{12\beta N^3}
 \left(\frac{\sqrt3}{8}+\frac{6\sqrt3}{4}\right)
 =\frac{13\sqrt3}{8}\,
       \beta e^{12\beta N^3}\|J_{01}\|.
\tag{28}
\]
Equations (27)--(28) prove
\[
 \boxed{\|J_{01}\|_{\mathrm{HS}}^2
     \ge\frac{3}{169\beta^2}e^{-36\beta N^3}.}
\tag{29}
\]

These are norms on the actual complete neutral and adjoint spaces.
The tests used in (24), (27) already obey their exact gauge
transformation laws; a bound on an unrestricted colored vector has
not been substituted for the physical endpoint law.

## 5. A finite inverse moment and propagation to the original separation

The following factorization avoids any assumed lower transfer
eigenvalue. Put \(A=K^{1/2}M\), separately on each of the two complete
spaces. Then \(T=A^\dagger A\), and the polar decomposition is
\(A=UT^{1/2}\), with \(U\) unitary: both \(A\) and \(A^\dagger\)
are injective and have dense range. For either mark, write \(L\) for
its complete middle expression, \(vF_{12}\) or
\(\{D_1,v\}/\beta\). Its exact factorization is

\[
 J=T_{\mathrm{adj}}^{1/2}
 U_{\mathrm{adj}}^\dagger
 (K^{1/2}LK^{1/2})U_0T_0^{1/2}.
\tag{30}
\]

First establish this identity on smooth test functions. The bounds
(32)--(35) give the Hilbert--Schmidt extension of its middle operator,
so both sides agree as bounded maps on the complete spaces.

In particular the quadratic expression with inverse half powers is
defined by this factorization and is a bounded Hilbert--Schmidt map:

\[
 \sum_{r,s}
 \frac{|\langle r|J|s\rangle|^2}{\lambda_r\lambda_s}
 =\|K^{1/2}LK^{1/2}\|_{\mathrm{HS}}^2.
\tag{31}
\]

The left side uses all transfer eigenvectors in the two complete
spaces. The eigenvalues in its denominator are positive. Formula
(30) proves its convergence; no inverse transfer power is applied
without this domain justification.

For the magnetic mark, (23), \(\|K\|\le1\), and
\(\operatorname{Tr}K=1\) imply

\[
 \|K^{1/2}(vF_{12})K^{1/2}\|_{\mathrm{HS}}^2\le4.
\tag{32}
\]

In this bound the source domain is scalar: more explicitly, the
left side is
\(\|K_{\mathrm{adj}}^{1/2}(vF_{12})K_0^{1/2}\|_{\mathrm{HS}}^2\).
Its norm is at most
\[
 \|K_{\mathrm{adj}}^{1/2}\|^2
 \|vF_{12}\|^2
 \|K_0^{1/2}\|_{\mathrm{HS}}^2
 \le1\cdot4\cdot\operatorname{Tr}_{L^2(dU)}K=4.
\tag{32a}
\]
The vector multiplication norm includes all three colors. No bound
of one for a full color-valued trace is used.

For the electric mark, \(D_1^a\) commutes with the full convolution
\(K\). Its outgoing and incoming links are distinct. On one link
\[
 -\left.\frac{d^2}{ds^2}
 e^{-\beta(1-\cos(s/2))}\right|_{s=0}=\frac\beta4.
\]
The cross derivative on two different links vanishes at the identity.
Thus, on the complete scalar Haar space,

\[
 \sum_{a=1}^3\|D_1^aK^{1/2}\|_{\mathrm{HS}}^2
 =\sum_a\operatorname{Tr}[-(D_1^a)^2K]
 =\frac{3\beta}{2}.
\tag{33}
\]

Each of the two direction-1 links occurs in four spatial plaquettes.
The color norm of the derivative of a half fundamental trace is at
most \(1/2\). The triangle inequality applied to the complete
spatial density gives
\[
 |D_1v|_{\mathrm{color}}\le4\beta v\le4\beta.
\tag{34}
\]
Using the two terms in (19), (33)--(34), and the
Hilbert--Schmidt ideal inequalities gives

\[
\begin{aligned}
 \|K^{1/2}\{D_1,v\}K^{1/2}/\beta\|_{\mathrm{HS}}
 &\le\frac{2\sqrt{3\beta/2}+4\beta}{\beta}\\
 &=\sqrt{6/\beta}+4\le6.
\end{aligned}
\tag{35}
\]
The restriction to the complete gauge transformation spaces can only
decrease these norm bounds. This use of the unrestricted Haar norm
is an upper bound, whereas the lower witnesses in Section 4 were
already in the required spaces.

Here is the exact long-time inequality. If \(J\) is either mark and
\(2\le u\le N/2\), the corresponding positive term of (20) is
\[
 \sum_{r,s}
 |\langle r|J|s\rangle|^2
 \lambda_s^{N-u-2}\lambda_r^{u-2}.
\tag{36}
\]
All eigenvalues are at most one. Therefore (36) is at least the
same sum with the factor
\((\lambda_r\lambda_s)^{N-u-2}\).
Normalize its nonnegative weights by \(\|J\|_{\mathrm{HS}}^2\).
The convex function \(y\mapsto y^{-(N-u-2)}\), applied to
\(y=(\lambda_r\lambda_s)^{-1}\), and (31) give

\[
 \boxed{
 (36)\ \ge\
 \frac{\|J\|_{\mathrm{HS}}^{\,2(N-u-1)}}
 {\|K^{1/2}LK^{1/2}\|_{\mathrm{HS}}^{\,2(N-u-2)}}.}
\tag{37}
\]

This is Jensen's inequality for a probability distribution with finite
first moment, supplied by (31). It is valid for the complete countable
eigenbasis and requires no gap or finite spectral restriction.

Equations (20), (25), (29), (32), (35), and (37) now give the explicit
original gauge coefficients

\[
\begin{aligned}
 B(t)&\ge
 \frac{[(3/4)e^{-36\beta N^3}]^{N-t-1}}
 {4^{N-t-2}},\\
 -E(t-1)&\ge
 \frac{[3e^{-36\beta N^3}/(169\beta^2)]^{N-t}}
 {36^{N-t-1}}.
\end{aligned}
\tag{38}
\]

Both inequalities keep every plane in the left-hand side and bound
its complete nonnegative sum by the displayed physical witness.
Substitution in (13) yields

\[
\begin{aligned}
 [m^{12N^4-2t-1}]\widehat\delta
 &\ge
 \frac{3072\,e^{-36\beta N^3(2N-2t-1)}}
 {(10816\beta^2)^{N-t}}\\
 &\ge\frac{3072\,e^{-48\beta N^4}}
 {(10816\beta^2)^{2N/3}},
 \qquad t=N/3.
\end{aligned}
\tag{39}
\]

The simplification uses
\[
 \frac{4(3/4)^{n-1}[3/(169\beta^2)]^n}
 {4^{n-2}36^{n-1}}
 =\frac{3072}{(10816\beta^2)^n},
 \qquad n=N-t.
\]
Together with (8), strict positivity in (39) proves the exact degree
(3), including every finite coupling in (1).

## 6. The absolute normalized anchor on real mass intervals

Factor the complete degree-\(12N^4-2t-1\) polynomial over the complex
numbers, with every root and multiplicity retained. Mark the real
parts of its roots inside \([m_-,m_+]\), together with the endpoints.
There are at most \(12N^4-2t\) gaps. The central closed half of a
largest gap has length at least (5). Each of its points has complex
distance at least
\[
 \frac{m_+-m_-}{4(12N^4-2t)}
\tag{40}
\]
from every root, including roots whose real parts lie outside the
original interval.

The modulus of the full polynomial is its positive leading coefficient
times the product of these distances. Thus (4), (40) give an absolute
lower bound for \(|\widehat\delta|\) on that entire closed interval.
For the original physical partition the existing complete minor bound
and positive thermal normalization give

\[
 0<Z_N(m,\beta)
 \le(8+1/2592)^{6N^4}
       \int dU\,e^{-S_W/g^2}
 \le(8+1/2592)^{6N^4}.
\tag{41}
\]
Dividing by \(Z_N^2\) proves (6) with the original normalization.

The logarithmic derivative of the complete factored polynomial is
the sum of the reciprocals of mass minus each root. Its modulus on
the selected interval is bounded by
\[
 \frac{4(12N^4-2t-1)(12N^4-2t)}{m_+-m_-}.
\]
The original mass-response theorem bounds
\(0\le\partial_m\log Z_N\le6N^4/(1+m)\).
Applying it twice to \(\delta=\widehat\delta/Z_N^2\) proves (7).
Every original source coefficient remains its complete polynomial
numerator divided by the original positive \(Z_N\). The argument
does not alter a source or a Ward contact.

## 7. Simultaneous coupling and the remaining physical estimate

Substituting the actual prescription
\(\beta_N=4\log N/K_0\) into (4) gives the entirely explicit bound

\[
 [m^{12N^4-2N/3-1}]\widehat\delta_N
 \ge
 \frac{3072\,N^{-192N^4/K_0}}
 {[173056(\log N)^2/K_0^2]^{2N/3}}.
\tag{42}
\]

It holds for every fixed positive \(K_0\) at every period in (1)
with \(\log N\ge K_0\). The old discrete exceptional-coupling
argument is not used. The theorem supplies an absolute finite
physical determinant scale on explicit-width regular subintervals
inside every prescribed candidate mass interval, including negative
intervals depending on the regulator and coupling.

The selected interval is still selected using the determinant. No
statement above puts an actual zero of
\(P=\widehat s_2\widehat\tau_1-\widehat s_1\widehat\tau_2\)
in that interval, bounds the physical residual
\(N P/\widehat\delta\), or constructs a compatible interacting
critical trajectory. The new scale is allowed to decrease as the
explicit exponential and powers in (6); no conclusion about an
inverse-power critical signal follows.

At general theta the positive pure-gauge trace arguments (20) do not
apply to the complex phase-weighted coefficient without a separate
estimate. The original theta-zero assessment and the unassessed
general-theta family therefore retain their distinct scopes.
Any proposed refinement of an uncompleted B08 part requires separate
scientific-conjunction and novelty review after this proof has passed
distinct analytic review. No canonical criterion or score is changed
by this note.



