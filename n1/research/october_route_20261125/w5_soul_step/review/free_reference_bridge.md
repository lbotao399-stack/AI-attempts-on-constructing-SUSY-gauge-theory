# Complete free Dirac contraction in an exponential spatial norm

25 November 2026. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, curved_scalar agent.
W5, Issue 119; a bounded free-reference interface result for C15/C17.
Canonical project input: 82be13a88f2fc0b8f30fa39f2201da0fc538b63f.
Route input: PR124 at 17afe8b9a789252b287ff4faab11af546ad16052.
Free-fermion input: PR128 at 6214ef4bd12e1bfae8d15e0c5611489f4ca7ee4f.

The first missing estimate treated here is exponential spatial control of
the **complete Dirac difference** along the actual critical free Wilson
orbit. Every spinor entry, all three adjoint colours, every momentum
alias, and the original temporal boundary condition remain. The
Grassmann algebra and the Gaussian normalization are unchanged.

## 1. Exact input and result

Use the original notation \(a=z=1,\ \mu=0,\ L=3^j\) from
[W4, Sections 1–4][w4]. Its free-family file has Git blob
90f291c7c02118caeefe61dd9f6e2abd41f908fa and SHA-256
7a056952a99fd13145af35b82d5aa468bd80ee69598a092e9a1db077ad959237.
That exact file was independently retrieved from the pinned pull request;
its blob equals the local source used here.

Here and below the norm is the operator norm on all four spinor
coordinates, tensored with the identity on the three adjoint colours.
The original Euclidean Clifford matrices obey
\(\gamma_\nu^\dagger=\gamma_\nu\) and
\(\gamma_\nu\gamma_\rho+\gamma_\rho\gamma_\nu=2\delta_{\nu\rho}I\).
For a spatial integer vector \(x\), write
\(|x|_1=\sum_{\nu=0}^3|x_\nu|\). This is a distance, not a new field.

The following bound holds for every integer \(j\ge1\):
\[
\boxed{
\begin{split}
&\sum_{x\in\mathbb Z^4} e^{\,2^{-26}|x|_1}
 \left\|D_{k-j}(x)-D_{0,1}(x)\right\|\\
&\qquad\le
15\,3^{-j/2}
\left(\frac{1+e^{-2^{-26}}}{1-e^{-2^{-26}}}\right)^4.
\end{split}}
\tag{1}
\]
The symbols on the left are the full Fourier kernels of the operators
in W4. The bound is independent of the thermal period and of the number
of completed steps. Its constant is finite and is displayed without
an uncomputed remainder. The proof also establishes the following
common complex-momentum domain:
\[
\max_\nu|\operatorname{Im}p_\nu|<2^{-24},
\qquad
\|D_{k-j}(p)\|<4,\qquad \|D_{0,1}(p)\|\le4 .
\tag{2}
\]
Complex momentum is the only complexification used in (2). This is not
an inference from a theorem about complex mass.

A bounded covariance difference does not itself supply (1).
The full Dirac operators have an exact analytic cancellation of the
covariance poles, proved in Section 3. No covariance pole is discarded.

## 2. The complete finite filter and all aliases

For odd \(L\), the original centred block has the finite expression
\[
u_L(q)=
L^{-4}\!
\sum_{r\in\{-(L-1)/2,\ldots,(L-1)/2\}^4} e^{\,i r\cdot q}
=\prod_{\nu=0}^3
\frac{\sin(Lq_\nu/2)}{L\sin(q_\nu/2)}.
\tag{3}
\]
The finite sum defines every removable quotient and is entire in
complex \(q\). Symmetry of the complete centred block gives
\(u_L(-q)=u_L(q)\). The continued covariance therefore uses the
analytic product \(u_L(q)u_L(-q)=u_L(q)^2\).
The conjugated quantity \(|u_L(q)|^2\) is used only in estimates.
Finite character orthogonality also gives the exact complex identity
\(\sum_\ell u_L((p+2\pi\ell)/L)^2=1\): the sum of two
centred digits lies between \(-L+1\) and \(L-1\), so its only
multiple of \(L\) is zero.

With every centred alias retained, W4's exact repeated map is
\[
\begin{split}
D_{k-j}(p)^{-1}
={}&\frac{1-L^{-1}}2 I\\
&+L^{-1}
\sum_{\ell\in\{-(L-1)/2,\ldots,(L-1)/2\}^4}
u_L\!\left(\frac{p+2\pi\ell}{L}\right)^2
D_W\!\left(0;\frac{p+2\pi\ell}{L}\right)^{-1},
\\
D_W(0;q)
={}&\sum_{\nu=0}^3(1-\cos q_\nu)I
       +i\sum_{\nu=0}^3\gamma_\nu\sin q_\nu .
\end{split}
\tag{4}
\]
Equation (4) is used as a covariance identity only where its
displayed inverses exist.

Finite Fourier orthogonality applied to (3) gives, for complex \(p\),
\[
\begin{split}
&\sum_\ell
\left|u_L\!\left(\frac{p+2\pi\ell}{L}\right)\right|^2
=L^{-4}\sum_r
e^{-2r\cdot\operatorname{Im}p/L}
\le e^{\,4\|\operatorname{Im}p\|_\infty},\\
&\sum_\ell
\left|
u_L\!\left(\frac{p+2\pi\ell}{L}\right)^2
-u_L\!\left(\frac{\operatorname{Re}p+2\pi\ell}{L}\right)^2
\right|
\le e^{\,4\|\operatorname{Im}p\|_\infty}-1 .
\end{split}
\tag{5}
\]
For the second line, the Euclidean norm of the difference of the
two complete filter vectors is at most
\(e^{2\|\operatorname{Im}p\|_\infty}-1\).
The norms of the two vectors are at most
\(e^{2\|\operatorname{Im}p\|_\infty}\) and \(1\), respectively.
Cauchy–Schwarz applied to the difference of their squares gives
exactly (5). These are finite identities and estimates for all
\(L^4\) aliases.

For real \(q\) in the principal cube, W4's Clifford calculation is
\[
\begin{split}
D_W(0;q)^\dagger D_W(0;q)
={}&2\sum_\nu(1-\cos q_\nu)I\\
&+2\sum_{\nu<\rho}(1-\cos q_\nu)(1-\cos q_\rho)I
\ \ge\ \frac{4|q|^2}{\pi^2}I.
\end{split}
\tag{6}
\]
For a real fine momentum and any complex coarse displacement with
\(\|\operatorname{Im}p\|_\infty<1\), the exact elementary sine and
cosine bounds give
\[
\left\|
D_W\!\left(0;q+i\frac{\operatorname{Im}p}{L}\right)
-D_W(0;q)
\right\|
\le 8\left(e^{\|\operatorname{Im}p\|_\infty/L}-1\right)
\le
\frac{8\|\operatorname{Im}p\|_\infty}
 {L(1-\|\operatorname{Im}p\|_\infty)}.
\tag{7}
\]
The factor \(8\) includes the sine and cosine terms in all four
directions. The last inequality follows from
\(e^t\le(1-t)^{-1}\) for \(0\le t<1\).

## 3. Exact cancellation at every principal complex zero

First take the polydisc \(|p_\nu|\le1/32\) in all four directions.
For a nonzero centred alias, a real component of its fine momentum
has magnitude at least \((2\pi-1/32)/L\). Equations (6)–(7) and
\(\pi>2\) therefore give
\[
\begin{split}
&\left\|
D_W\!\left(0;\frac{p+2\pi\ell}{L}\right)^{-1}
\right\|\le\frac{L}{3}\quad(\ell\ne0),\\
&4-\frac1{32}-\frac8{31}
=\frac{3681}{992}>3.
\end{split}
\tag{8}
\]
Every inverse in the nonprincipal sum is consequently holomorphic
on a neighborhood of this polydisc. Equation (5) gives the complete
contact-plus-nonprincipal bound
\[
\left\|
\frac{1-L^{-1}}2 I+
L^{-1}\sum_{\ell\ne0}
u_L\!\left(\frac{p+2\pi\ell}{L}\right)^2
D_W\!\left(0;\frac{p+2\pi\ell}{L}\right)^{-1}
\right\|
\le\frac12+\frac{e^{1/8}}3
\le\frac{37}{42}.
\tag{9}
\]
For the principal alias, the entire series for sine and cosine give
\[
\begin{split}
\|L D_W(0;p/L)\|
&\le4\left(\frac1{32}\right)
       \left(1+\frac1{64}\right)e^{1/32}
\le\frac{65}{496},\\
|u_L(p/L)^2-1|
&\le e^{1/8}-1\le\frac17.
\end{split}
\tag{10}
\]
The last line uses the full double sum in (3). Each coordinate of
the sum of two centred digits divided by \(L\) has magnitude below
one, so its exponential changes by at most \(e^{4/32}-1\).

Now multiply (4) on the **left** by \(L D_W(0;p/L)\), at points
where the principal inverse exists. Taking the inverse of that
product yields the following exact expression with the original
matrix order:
\[
\begin{split}
D_{k-j}(p)={}&
\Bigg[
 u_L(p/L)^2I
 +L D_W(0;p/L)
 \Bigg\{
 \frac{1-L^{-1}}2 I\\
&\hspace{12mm}
 +L^{-1}\sum_{\ell\ne0}
 u_L\!\left(\frac{p+2\pi\ell}{L}\right)^2
 D_W\!\left(0;\frac{p+2\pi\ell}{L}\right)^{-1}
 \Bigg\}
\Bigg]^{-1}
 L D_W(0;p/L).
\end{split}
\tag{11}
\]
The matrix in square brackets differs from the identity by at most
\[
\frac17+\frac{65}{496}\frac{37}{42}
=\frac{5381}{20832}<\frac13.
\tag{12}
\]
Thus (11) defines a holomorphic full Dirac operator throughout
the polydisc, with
\(\|D_{k-j}(p)\|\le195/992<1\).
No inverse of the principal \(D_W\) occurs in (11).
In particular it is valid when the principal matrix is singular
on a nonzero complex light cone. At the origin it gives the entire
matrix \(D_{k-j}(0)=0\), in agreement with W4.

The following exact control shows why this cancellation is needed.
Choose complex \(p\) by
\[
\begin{split}
p_0/L&=i\,\operatorname{arcosh}\!
             \left(1+\frac1{2^{60}L^2}\right),\\
p_1/L&=\arccos\!
             \left(1-\frac1{2^{60}L^2-1}\right),\qquad
p_2=p_3=0.
\end{split}
\tag{13}
\]
The positive real branches in (13) give
\[
\begin{split}
|\operatorname{Im}p_0|^2
&\le2^{-59}<2^{-48},\\
|p_1|^2
&\le\frac{8L^2}{2^{60}L^2-1}<2^{-48},\\
\left[\sum_\nu(1-\cos(p_\nu/L))\right]^2
 +\sum_\nu\sin^2(p_\nu/L)
&=
\frac1{(2^{60}L^2)^2(2^{60}L^2-1)^2}
-\frac{2^{61}L^2+1}{(2^{60}L^2)^2}\\
&\quad+
\frac{2^{61}L^2-3}{(2^{60}L^2-1)^2}
=0.
\end{split}
\tag{14}
\]
For the first bound use \(\cosh t\ge1+t^2/2\); for the second use
\(1-\cos t\ge2t^2/\pi^2\) and \(\pi<4\).
The scalar part of the principal Wilson matrix is
\([2^{60}L^2(2^{60}L^2-1)]^{-1}>0\).
Consequently this is a nonzero singular full Wilson matrix,
strictly inside the common strip. Equation (11) remains valid.
Indeed, its product with the matrix obtained by reversing the
sign of the entire Clifford term is zero by (14); the traces
of both matrices are twelve times the displayed positive
scalar part, so neither matrix vanishes.
The verifier checks its full twelve-coordinate Clifford products
exactly, including every adjoint colour.

## 4. The rest of the momentum torus

Take \(\operatorname{Re}p\in[-\pi,\pi]^4\),
\(\|\operatorname{Re}p\|_\infty\ge1/64\), and
\(\|\operatorname{Im}p\|_\infty\le2^{-24}\).
Every real centred fine representative lies in the principal cube
and has length at least \(|\operatorname{Re}p|/L\).
Equation (6) bounds its inverse by
\(\pi L/(2|\operatorname{Re}p|)\).
The product of this bound and (7) is at most
\[
\frac{4\pi\,2^{-24}}
 {|\operatorname{Re}p|(1-2^{-24})}
\le\frac{1024}{16777215}<\frac12.
\tag{15}
\]
Every complex fine inverse in the full alias sum exists here.
The resolvent identity bounds its change by twice the square of
its real inverse bound times (7).
Combining this with both lines of (5) gives the full covariance
change, with no dependence on \(L\):
\[
\begin{split}
&\|D_{k-j}(p)^{-1}
       -D_{k-j}(\operatorname{Re}p)^{-1}\|\\
&\quad\le
32\pi\left(e^{4\,2^{-24}}-1\right)
+\frac{16384\pi^2 e^{4\,2^{-24}}\,2^{-24}}
 {1-2^{-24}}\\
&\quad\le
\frac{512\,2^{-24}}{1-4\,2^{-24}}
+\frac{262144\,2^{-24}}
 {(1-4\,2^{-24})(1-2^{-24})}\\
&\quad=
\frac{1101659111296}{70368723206145}
<\frac1{32}.
\end{split}
\tag{16}
\]
Both occurrences of \(D^{-1}\) in (16) refer to the complete
covariance (4) on this nonsingular domain.

For real momenta, each Wilson covariance has nonnegative real
part. The contact in (4) is at least \(1/3\) for \(j\ge1\);
hence the inverse of the complete real covariance has norm at
most \(3\). A second inverse perturbation in (16) gives
\[
\|D_{k-j}(p)\|
\le\frac3{1-3/32}
=\frac{96}{29}<4 .
\tag{17}
\]
If \(\|\operatorname{Re}p\|_\infty<1/64\), then
\(|p_\nu|\le1/64+2^{-24}<1/32\), and (11) applies.
The two expressions agree by the exact matrix identity wherever
their domains overlap. This proves the first bound in (2)
throughout the whole strip.

There is no omitted torus-edge alias. For
\(p\mapsto p+2\pi n\), relabel each complete centred alias modulo
\(L\). The new fine argument differs from the relabelled old
argument by an integer multiple of \(2\pi\).
Both \(D_W(0;q)\) and the finite sum (3) are \(2\pi\)-periodic in
every fine coordinate. The sum (4), and hence its continuation
(11), are therefore periodic across every edge and corner.

## 5. The same invariant family is a holomorphic limit

Use normalized inverse Fourier coefficients
\[
D_{k-j}(x)=
\frac1{(2\pi)^4}\int_{[-\pi,\pi]^4}
e^{\,i p\cdot x}D_{k-j}(p)\,d^4p.
\]
Periodic contour shifts in each of the four directions, followed
by a limit to the boundary of the strip, give
\[
\|D_{k-j}(x)\|\le4 e^{-2^{-24}|x|_1}.
\tag{18}
\]
The entire matrix is integrated; this is not a restriction to
one of its eigenvalues.

W4's equation (18) proves, on the real torus, for the same operators,
\[
\begin{split}
\sup_p\|D_{k-j}(p)-D_{0,1}(p)\|
&\le
6\,3^{-j}
\left[\frac12+\frac{7\pi+\pi^2}{12}\right]\\
&\le25\,3^{-j}.
\end{split}
\tag{19}
\]
Here \(3+(7\pi+\pi^2)/2<25\) follows from \(\pi<4\).
Thus every Fourier coefficient in (18) converges to the
coefficient of the original \(D_{0,1}\).
The same bound (18) passes to those limit coefficients.
For any strictly smaller strip, the complete Fourier series
are dominated by a convergent sum of
\(4e^{-(2^{-24}-\|\operatorname{Im}p\|_\infty)|x|_1}\).
Coefficientwise convergence and that domination prove uniform
convergence on every closed smaller strip.
The series represent the original operators on the real torus
by Fourier inversion, and on the smaller complex strips by
holomorphy.

This constructs a holomorphic extension of the **original**
invariant family at \(\mu=0,z=1,a=1\). The limit has norm at most
four at every point in the open strip, proving the remaining
assertion of (2). No inverse is continued across a light cone
without the multiplication (11), and no meromorphic infinite
covariance sum is assumed to be holomorphic.

Subtracting the Fourier coefficients and using (18)–(19) gives
\[
\begin{split}
\|D_{k-j}(x)-D_{0,1}(x)\|
&\le \min\{25\,3^{-j},\,8e^{-2^{-24}|x|_1}\}\\
&\le15\,3^{-j/2}e^{-2^{-25}|x|_1}.
\end{split}
\tag{20}
\]
The last inequality uses \(\min\{s,t\}\le\sqrt{st}\) for
nonnegative real numbers and \(200<225\).
Multiplication by \(e^{2^{-26}|x|_1}\) and the exact sum
\[
\sum_{x\in\mathbb Z^4}e^{-2^{-26}|x|_1}
=\left(\frac{1+e^{-2^{-26}}}{1-e^{-2^{-26}}}\right)^4
\]
prove (1). In particular the convergence is uniform on the
closed strip of width \(2^{-26}\), with exactly the right side
of (1) as a bound.

Every finite real momentum derivative is also controlled.
For a nonnegative integer derivative order \(m\) and any ordered
list of directions \(\nu_1,\ldots,\nu_m\), (1) gives
\[
\begin{split}
&\sup_{p\in[-\pi,\pi]^4}
\left\|\partial_{\nu_1}\cdots\partial_{\nu_m}
[D_{k-j}(p)-D_{0,1}(p)]\right\|\\
&\qquad\le
15\,m!\,2^{26m}\,3^{-j/2}
\left(\frac{1+e^{-2^{-26}}}{1-e^{-2^{-26}}}\right)^4 .
\end{split}
\tag{21}
\]
Indeed \(\prod_{r=1}^m|x_{\nu_r}|\le|x|_1^m\), and the
exponential series gives
\(|x|_1^m\le m!\,2^{26m}e^{2^{-26}|x|_1}\).
No finite Taylor truncation is used.

The \(j=0\) initial Wilson operator is covered separately.
Equation (6) gives \(\|D_W(0;p)\|\le8\) on the real torus,
so its real difference from \(D_{0,1}\) has norm at most \(10\).
Equation (7) gives its complex norm below \(9\) on the strip.
The difference coefficients are consequently bounded by
\(\min\{10,13e^{-2^{-24}|x|_1}\}\).
Since \(130<225\), the same displayed bounds (1) and (21)
hold at \(j=0\) with the factor \(3^{-j/2}=1\).

## 6. Exact thermal periodization and the October interface

For a finite lattice with side \(n\), the original antiperiodic
temporal condition and periodic spatial conditions give the
full periodized kernel
\[
D^{(n)}(x,y)
=\sum_{\ell\in\mathbb Z^4}(-1)^{\ell_0}
                   D(x-y+n\ell).
\tag{22}
\]
This equality is the discrete Fourier restriction to the
complete thermal momentum grid. It holds for both operators
and their full difference. Absolute convergence follows from
(18)–(20); every spinor and colour coordinate is unchanged.

Let \(\operatorname{dist}_1(x,y)\) be the minimum of
\(|x-y+n\ell|_1\) over integer lifts. For fixed \(x\), all
pairs consisting of a torus site \(y\) and a lift \(\ell\)
cover \(\mathbb Z^4\) exactly once. Since the seam sign has
absolute value one, (1) yields
\[
\begin{split}
&\sup_x\sum_y e^{\,2^{-26}\operatorname{dist}_1(x,y)}
\|D_{k-j}^{(n)}(x,y)-D_{0,1}^{(n)}(x,y)\|\\
&\qquad\le
15\,3^{-j/2}
\left(\frac{1+e^{-2^{-26}}}{1-e^{-2^{-26}}}\right)^4 .
\end{split}
\tag{23}
\]
This bound has no factor of the finite volume and holds at all
periods for which the original odd-centred blocks are defined.
It includes seam-crossing and winding contributions.

For the direct W5 coefficient estimate, use exactly [W1,
Definition N][w1]. Its \(h>0\) is the original field radius,
\(X(I)\) is the set of sites of a canonical monomial
\(\psi_I\), and \(\tau(X(I))\) is the least number of nearest
neighbor links in a connected graph containing those sites:
\[
\|F\|_{h,\alpha}
=|F_\emptyset|+
\sum_{p\ge1}h^p\max_x
\sum_{\substack{|I|=p\\x\in X(I)}}
 |F_I|e^{\alpha\tau(X(I))}.
\]
For two distinct sites this length equals their nearest
neighbor distance; for one site it is zero. Keep the original
unitary charge-conjugation matrix \(C\) and the entire bilinear.
Equations (1) and (23), with \(\alpha=2^{-26}\), imply
\[
\boxed{
\begin{split}
&\left\|
\frac12\psi^{\mathsf T}
C\big[D_{k-j}^{(n)}-D_{0,1}^{(n)}\big]\psi
\right\|_{h,\,2^{-26}}\\
&\qquad\le
48h^2\!
\sum_{x\in\mathbb Z^4}e^{2^{-26}|x|_1}
\|D_{k-j}(x)-D_{0,1}(x)\|\\
&\qquad\le
720h^2\,3^{-j/2}
\left(\frac{1+e^{-2^{-26}}}{1-e^{-2^{-26}}}\right)^4 .
\end{split}}
\tag{24}
\]
To verify the coefficient factor, each site pair retains three
equal adjoint-colour entries and all \(4\times4\) spinor entries.
Each entry of \(C[D_{k-j}-D_{0,1}]\) is bounded by the full
operator norm because \(C\) is unitary. For a fixed root, the
root can be either of the two endpoints. The resulting factor
two cancels the displayed \(1/2\); the remaining count is
\(3\cdot4\cdot4=48\). Both the row and column sums are bounded
by the complete lifted Fourier sum in (24).
At coincident sites the same argument overcounts and remains
valid. Canonical antisymmetrization or cancellations can only
decrease this triangle bound. There is no scalar coefficient
in this bilinear. This is the norm of the complete quadratic
interaction, with no list of extracted channels substituted
for it and no factor of the lattice volume.

The October [BudgetPoint, Regular, and supBounds declarations][masks]
require a fixed finite number of real **gauge-field** derivatives;
the [EBound and KBound declarations][activities] also charge
exponential support size. Equations (1) and (23) supply an
exponential spatial bound for the actual **free** bilinear
remainder, stronger than a finite list of momentum derivatives.
They do not turn momentum derivatives in (21) into gauge-field
derivatives. In particular, this note does not provide:

- a gauge-covariant continuation on every October healthy field
  with the required local supports and derivative budgets;
- the corresponding spatial theorem on the signed interacting
  mass trajectory or for every \((\mu,z,a)\);
- actual conditional gauge correlations, complete source
  descendant bounds, or admission of the full physical next
  output to the October representation;
- an interacting mass-renormalization condition, a normalized
  critical source hierarchy, or any new milestone credit.

The original Majorana Gaussian identity, its Pfaffian
normalizers, the retained-field rescaling, and its Berezin
Jacobian remain those of note 15 and W4. Equations (1)–(24)
do not alter or divide out any of these scalar factors.

## 7. Exact finite certificate and scope

The companion program uses rational arithmetic and a finite
algebra of square roots to check the numerical margins in
(8)–(17), complete centred-filter identities, all torus-edge
alias relabellings at its declared finite levels, and the full
twelve-coordinate Wilson light-cone matrices in (13)–(14).
It records the proof and program hashes in its deterministic
certificate. It runs no approximate quadrature or spectrum
sampling, and does not repeat the earlier W4 finite replay.

The executed exact checks passed:

| Complete finite calculation | Executed count |
|---|---:|
| Character sums at \(L=3,9,27,81\) | 236 |
| Ordered centred-filter pair orthogonality identities | 14,760 |
| Full four-dimensional aliases at \(L=3,9,27\) | 538,083 |
| Oriented torus-edge alias relabellings | 4,304,664 |
| Fine representative length and principal-cube checks | 10,761,660 each |
| Full twelve-coordinate Clifford anticommutator entries | 9,216 |
| Full twelve-coordinate Hermiticity entries | 2,304 |
| Charge-unitarity entries | 576 |
| Both orders of the full Wilson light-cone product | 1,152 entries |

All four light-cone controls are nonzero matrices and lie
strictly inside the common strip. The certificate additionally
records each rational margin, the four complete analytic
filter normalizations, the four absolute-square identities,
and the unchanged full quadratic coefficient count.

Run from the repository root:

    python3 -I -B n1/research/october_route_20261125/w5_soul_step/review/free_reference_bridge_checks.py

The analytic argument proves the statements for all \(j\),
all periods and every alias. A passing finite certificate
checks only its executed identities and inequalities; it
does not supply that uniform proof or a physical source
normalization theorem. Separate AI review is required before
research acceptance.

[w4]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/6214ef4bd12e1bfae8d15e0c5611489f4ca7ee4f/n1/research/october_route_20261125/w4_fermion_rg_map/free/free_invariant_family.md
[w1]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f01793f6d1f7635210d5a1b0de8629b5596e675c/n1/research/october_route_20261125/w1_body_soul/README.md
[masks]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/RG/Masks.lean
[activities]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/RG/Activities.lean

