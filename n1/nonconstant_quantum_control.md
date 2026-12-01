# A certified curved-background determinant with all nonconstant Fourier modes

This calculation integrates the nonzero four-dimensional Fourier modes
of the actual gauge, ghost and gluino Gaussian fluctuation operators in
[the joint one-loop construction](joint_one_loop.md). It keeps their
weights $1/2,-1,-1/4$, the existing generators
$T_i=-\mathrm i\sigma_i/2$, and the existing coupling normalization.
For $h\ne0$ the background has nonzero curvature and is not self-dual.
The explicit benchmark below proves a nonzero combined determinant
correction; non-self-duality alone is not used to infer that value.

**Result.** On a torus of side $L$ in the existing cell units take
$A_j=hT_j$ for $j=1,2,3$ and $A_4=0$, with $|h|L\le1$.
For an integer Fourier cutoff $R\ge1$, remove the explicitly computed
quartic Taylor coefficient of the combined one-loop logarithm. The
remaining infinite sum exists, and the absolute error after the box
$|n_\mu|\le R$ is at most

$$
\boxed{
3\left(\frac{hL}{2\pi}\right)^6
 \left(\frac{32}{R^2}+\frac4{R^4}\right)
+1024\left(\frac{hL}{2\pi}\right)^8
 \left(\frac{16}{R^4}+\frac8{3R^6}\right).
}
\tag{0.1}
$$

At $|h|L=1/2$ and $R=8$ the replay encloses the logarithm between
$-11886716621/10^{15}$ and $-1149215559/10^{14}$, with omitted-mode
error at most $388111761/10^{15}<10^{-6}$.
It sums all 83,520 nonzero modes in that box, using exact rational
intervals. Section 6 also gives normalized smeared Gaussian-insertion
errors with explicit volume and cutoff dependence.

This is a background one-loop result. It does not establish convergence
of the interacting gauge ensemble, a massless physical inverse moment,
or the full quantum master equation. The current
[auxiliary fermion-cutoff theorem](fermion_refinement.md) and
[infrared source estimates](infrared_gluino_sources.md) concern different,
already defined full gauge integrals.

## 1. The background and the precise fluctuation sector

The torus has volume $L^4$. The labels $n\in\mathbb Z^4$ give Fourier
momenta $p=2\pi n/L$. The integer $R$ cuts off these labels; it is not
the number of gauge sites. We integrate the **mean-zero** fluctuations,
so $n=0$ is excluded. Inner products are the existing continuum $L^2$
spin-color and one-form inner products. Opposite momenta are paired
with the original real adjoint structure and Majorana orientation.

Use background Feynman gauge with reference equal to the displayed
background. Its curvature and classical action are

$$
F_{ij}=h^2\epsilon_{ijk}T_k,\qquad F_{i4}=0,\qquad
\int F^a_{\mu\nu}F_a^{\mu\nu}=6L^4h^4,\qquad
S_{\rm YM}=\frac{3L^4h^4}{2g^2}.
\tag{1.1}
$$

For each nonzero momentum let $K_1(p),K_0(p),K_{1/2}(p)$ denote the
matrices of the established operators

$$
(K_1)_\mu{}^\nu=-\nabla^2\delta_\mu{}^\nu-2\Omega_\mu{}^\nu,
\quad K_0=-\nabla^2,
\quad K_{1/2}=\not D^\dagger\not D
=-\nabla^2-\tfrac12\gamma^{\mu\nu}\Omega_{\mu\nu}.
\tag{1.2}
$$

Here $\Omega=\operatorname{ad}F$ and
$\gamma^{\mu\nu}=[\gamma^\mu,\gamma^\nu]/2$, exactly as in
[the curved-background calculation](joint_one_loop.md#2-the-logarithmic-coefficient-on-a-curved-background).
The contribution per full Fourier label is

$$
\Gamma_p^{(1)}(h)=
\tfrac12\log\det K_1(p)-\log\det K_0(p)
-\tfrac14\log\det K_{1/2}(p).
\tag{1.3}
$$

All three matrices are positive in the stated mean-zero sector, as
proved below. At $h=0$ their dimensions $12,3,12$ give
$6\log p^2-3\log p^2-3\log p^2=0$.
The field-independent determinants of $g^{-2}$ and the fixed spin
pairing cancel in this relative logarithm. This is not a rescaling
of any physical field.

### Identification with the stationary joint block on one cell

For $L=1$ the **fixed component average** $B$ in
[the original joint block](joint_bv.md#2-a-smooth-block-with-a-gap-for-fine-fluctuations)
is the ordinary mean. The periodized weight is identically one because
the covering weights form a partition of unity. Hence $P=B^\dagger B$
is the constant-mode projection, and the additions $6P,6P,2P$ vanish
on every mode in (1.3).

The background is not a Yang--Mills solution at $h\ne0$. To make it
stationary for the actual fine action plus Gaussian, set the coarse
gauge field to

$$
(v_A)_j=(h+h^3/3)T_j\quad(j=1,2,3),\qquad (v_A)_4=0,
\tag{1.4}
$$

and set the coarse gluino, ghosts and BV sources to zero. The
Yang--Mills Euler derivative is $2h^3T_j/g^2$; the Gaussian derivative
is $6(h-h-h^3/3)T_j/g^2=-2h^3T_j/g^2$. The gauge-fixing derivative
vanishes at its reference. These constant functions cancel pointwise,
so the Euler equation holds also against nonconstant variations.
Thus on one cell (1.3) is precisely the nonconstant fine fluctuation
factor of this stationary joint block.

This identification uses the fixed component $B$. An average with
background parallel transport is a different operator and is not the
ordinary mean on this curved reference. For $L>1$, (1.3) is the stated
mean-zero continuum background fluctuation sector. The full fixed-cell
joint block then also has nonconstant $P$ contributions, which are not
silently discarded or covered by (0.1).

## 2. Positive Hessians and exact determinant factors

Let $J_i$ be the $3$-by-$3$ matrix $v\mapsto T_i\times v$ in the
orthonormal adjoint coordinates, so $J_i v=e_i\times v$ and
$\sum_{i=1}^3J_i^2=-2\mathbf1$. The ghost matrix is

$$
K_0(p)=(p^2+2h^2)\mathbf1-2\mathrm ih\sum_{j=1}^3p_jJ_j.
\tag{2.1}
$$

The three eigenvalues are $p^2+2h^2$ and
$p^2+2h^2\pm2h|p_{\rm spatial}|$.
The gauge curvature endomorphism on the nine spatial vector-color
components is $2h^2\sum_jJ_j\otimes J_j$. Its eigenvalues are
$-2h^2,2h^2,4h^2$, with multiplicities $5,3,1$.
It is zero on the fourth one-form component.
The spin curvature endomorphism has eigenvalues $-h^2,2h^2$,
with multiplicities $8,4$. These identities follow directly from the
finite matrices and are replayed exactly.

Since $|p|\ge2\pi/L$ and $|h|L\le1$, one has $|h|/|p|<1/6$.
Using the operator norms of the curvature endomorphisms gives

$$
\begin{aligned}
K_0(p)&\ge(p^2-2|h||p|+2h^2)\mathbf1
             \ge\tfrac{13}{18}p^2\mathbf1,\\
K_1(p)&\ge(p^2-2|h||p|-2h^2)\mathbf1
             \ge\tfrac{11}{18}p^2\mathbf1,\\
K_{1/2}(p)&\ge(p^2-2|h||p|)\mathbf1
             \ge\tfrac23p^2\mathbf1.
\tag{2.2}
\end{aligned}
$$

The first quadratic is decreasing for $0\le |h|/|p|\le1/6$.
No unverified background-gap or reflection-positivity hypothesis is
used. These are direct finite-matrix inequalities.

Simultaneous proper spatial and adjoint color rotations preserve the
background and allow the spatial part of $p$ to be aligned with axis
three. Write $r=|p_{\rm spatial}|$. For displaying the polynomials only,
put $a=p^2+2h^2$, $b=hr$, $c=h^2$. The spatial gauge matrix and the
six-dimensional spin block are

$$
\begin{aligned}
&\mathbf1_3\otimes(a\mathbf1_3-2\mathrm ibJ_3)
                  +2c\sum_jJ_j\otimes J_j,\\
&(a\mathbf1_3-2\mathrm ibJ_3)\otimes\mathbf1_2
                  -\mathrm ic\sum_jJ_j\otimes\sigma_j.
\end{aligned}
$$

The remaining fourth vector component is another $K_0$.
The full spin matrix consists of two identical six-dimensional
blocks after ordering the constant spin basis. Their determinants are

$$
\begin{aligned}
\det K_0={}&a(a-2b)(a+2b),\\
\det K_{1,\rm spatial}={}&
 (a-2b-2c)(a+2b-2c)\\
&\times(a^2-2ab-4c^2)(a^2+2ab-4c^2)\\
&\times(a^3+4a^2c-4ab^2-4ac^2-16c^3),\\
\det K_{1/2,\rm half}={}&
 (a-2b-c)(a+2b-c)\\
&\times(a^2-2ab+ac-2c^2)(a^2+2ab+ac-2c^2).
\tag{2.3}
\end{aligned}
$$

These are exact matrix determinants, not a large-momentum expansion.
Introduce the two dimensionless computational arguments
$x=h^2/p^2$ and $z=r^2/p^2$, with $0\le x\le1/36$, $0\le z\le1$.
Equations (1.3) and (2.3) give the explicit expression

$$
\begin{aligned}
\Gamma_p^{(1)}={}&\frac12\log\left\{
\frac{
(1-4xz)
[1+(8-4z)x+(16-16z)x^2-16zx^3]
[1+(10-4z)x+(24-8z)x^2]
}{
(1+2x)[1+(4-4z)x+4x^2]
[1+(2-4z)x+x^2]
[1+(10-4z)x+(33-16z)x^2+(40-16z)x^3+16x^4]
}\right\}.
\tag{2.4}
\end{aligned}
$$

## 3. The required quartic subtraction

The first four Taylor coefficients of (2.4) are exactly

$$
[x]\Gamma_p^{(1)}=0,\qquad
[x^2]\Gamma_p^{(1)}=-9,\qquad
[x^3]\Gamma_p^{(1)}=42-60z,
\qquad
[x^4]\Gamma_p^{(1)}=-336z^2+552z-\frac{375}{2}.
\tag{3.1}
$$

The brackets extract coefficients. The replay expands all seven
logarithms, verifies these polynomials symbolically, and checks the
underlying full Clifford square.
The absence of the $h^2$ term needs the complete multiplet. Keeping
gauge and ghost fluctuations but dropping the Majorana determinant
leaves the nonzero coefficient $6-4z$ at order $x$.

Consequently the quartic term in the Fourier-box logarithm is

$$
-9h^4\sum_{0<|n|_\infty\le R}(p^2)^{-2}.
\tag{3.2}
$$

It cannot be discarded without subtraction. The integer shell
$|n|_\infty=j$ has exactly $64j^3+16j$ points. Since $|n|\le2j$ on
this shell, its sum of $|n|^{-4}$ is at least $4/j$.
Thus the negative term (3.2) is unbounded as $R\to\infty$ for
$h\ne0$.

Its logarithmic coefficient also agrees with the local heat
counterterm already fixed in the repository. In fact

$$
\lim_{R\to\infty}
\frac{\displaystyle\sum_{0<|n|_\infty\le R}|n|^{-4}}{\log R}
=2\pi^2.
\tag{3.3}
$$

To check the coefficient, replace each summand outside a fixed inner
cube by the integral over its centered unit cube. The mean-value
inequality bounds the discrepancy by a constant times $|n|^{-5}$,
whose four-dimensional sum converges. In spherical coordinates the
radial upper endpoint of the outer cube is
$R/\max_\mu|\omega_\mu|$ for $\omega\in S^3$. Its logarithm is
$\log R-\log\max_\mu|\omega_\mu|$. The second term has a bounded
angular integral, and $|S^3|=2\pi^2$. Boundary-cell changes also have
bounded total discrepancy. This proves (3.3).

Using (1.1), the divergent coefficient is therefore the existing one

$$
-\frac{3}{2(4\pi)^2}
\log\frac{\Lambda_{\rm UV}^2}{\mu_{\rm R}^2}
\int F^a_{\mu\nu}F_a^{\mu\nu}
=-\frac{9L^4h^4}{(4\pi)^2}
  \log\frac{\Lambda_{\rm UV}^2}{\mu_{\rm R}^2}.
\tag{3.4}
$$

The required counterterm in $1/g^2$ remains
$6(4\pi)^{-2}\log(\Lambda_{\rm UV}^2/\mu_{\rm R}^2)$.
The Fourier-box boundary may change its finite quartic part relative
to a proper-time subtraction. We do not set that finite part or
change the chosen coupling. Instead the certified observable is the
one-loop logarithm with its **own quartic Taylor term removed**:

$$
\Gamma^{(1)}_{>4,R}(h)
=\sum_{0<|n|_\infty\le R}
 \left[\Gamma_p^{(1)}(h)+\frac{9h^4}{(p^2)^2}\right].
\tag{3.5}
$$

It is unchanged by a finite $F^2$ counterterm. Recovering the complete
renormalized logarithm requires adding the quartic coefficient in the
original chosen subtraction scheme. Equation (3.5) is a specified
remainder of that action, not a replacement normalization.

## 4. An explicit, certified bound on the infinite remainder

The following bound holds on the entire rectangle
$0\le x\le1/36$, $0\le z\le1$:

$$
\left|\Gamma_p^{(1)}+9x^2-(42-60z)x^3\right|
\le1024x^4.
\tag{4.1}
$$

Here is a finite rational certificate for its constant. For each
polynomial factor $P(x,z)$ in (2.4) use

$$
\frac{d^4}{dx^4}\log P
=\frac{P''''}{P}
-\frac{4P'''P'}{P^2}-\frac{3(P'')^2}{P^2}
+\frac{12P''(P')^2}{P^3}-\frac{6(P')^4}{P^4}.
\tag{4.2}
$$

Cover the rectangle by the 256 closed boxes

$$
\frac{i}{288}\le x\le\frac{i+1}{288},\quad 0\le i<8,
\qquad
\frac{j}{32}\le z\le\frac{j+1}{32},\quad 0\le j<32.
$$

The replay evaluates each $P$ and its first four derivatives on each
box, with the elementary interval operations. Every denominator has
a strictly positive lower endpoint. Adding (4.2) with the three
positive and four negative logarithmic signs and factor $1/2$ places
the fourth derivative between $-24576$ and $24576$ on every box.
All endpoints are rational and every rounding is outward on the
dyadic grid $2^{-100}\mathbb Z$. Thus these 256 finite inequalities
certify the continuum bound, including the box boundaries. Taylor's
integral remainder with $4!=24$ and (3.1) proves (4.1).

On any complete hypercubic shell, symmetry under the four coordinate
permutations gives

$$
\begin{aligned}
\sum\frac{p_1^2+p_2^2+p_3^2}{(p^2)^4}
&=\frac34\sum\frac1{(p^2)^3},\\
\sum (42-60z)\frac{h^6}{(p^2)^3}
&=-3h^6\sum\frac1{(p^2)^3}.
\tag{4.3}
\end{aligned}
$$

This is a symmetry of the summed Fourier set, not a pointwise angular
replacement. The cubic coefficient can have either sign at an
individual momentum.

On the shell $|n|_\infty=j$, $|n|\ge j$. The elementary decreasing
series bounds now give

$$
\begin{aligned}
\sum_{|n|_\infty>R}|n|^{-6}
&\le\sum_{j>R}(64j^{-3}+16j^{-5})
 \le\frac{32}{R^2}+\frac4{R^4},\\
\sum_{|n|_\infty>R}|n|^{-8}
&\le\sum_{j>R}(64j^{-5}+16j^{-7})
 \le\frac{16}{R^4}+\frac8{3R^6}.
\tag{4.4}
\end{aligned}
$$

The last inequalities integrate the respective decreasing functions
from $R$ to infinity. Equations (4.1)--(4.4) prove absolute
convergence of (3.5) and (0.1). More precisely the omitted
sixth-order sum is nonpositive. The upper error endpoint therefore
needs only the second term of (0.1); the lower endpoint uses the
negative of both terms. The code uses this asymmetric enclosure.

Let $\varepsilon_R$ be the explicit right side of (0.1). For the
positive determinant factor corresponding to the remainder,

$$
\left|
\frac{\exp[-\Gamma^{(1)}_{>4,R}]}{\exp[-\Gamma^{(1)}_{>4,\infty}]}-1
\right|
\le e^{\varepsilon_R}-1
\le\frac{\varepsilon_R}{1-\varepsilon_R}
\qquad(\varepsilon_R<1).
\tag{4.5}
$$

Thus logarithm error has been converted into a relative error of
the quartic-subtracted determinant factor defined by (3.5).
The finite quartic coefficient in the original subtraction scheme
must still be restored to obtain the complete renormalized factor.

## 5. The constant Gaussian factor on the unit torus

The zero modes were excluded from (1.3), but their factor in the
stationary unit-cell identification is an elementary finite matrix.
The five zero eigenvalues of the unblocked constant gauge matrix
are raised by the existing precision $6$.
The constant fine Hessians have determinants

$$
\begin{aligned}
\det(K_1(0)+6)&=
6^5(6+4h^2)^3(6+6h^2)(6+2h^2)^3,\\
\det(K_0(0)+6)&=(6+2h^2)^3,\\
\det(\not D(0)+2)&=(4+h^2)^4(4+4h^2)^2.
\end{aligned}
$$

Using the Majorana weight $-1/2$ for this unsquared Dirac determinant
and subtracting its value at $h=0$ gives exactly

$$
\begin{aligned}
\Gamma^{(1)}_{\rm constant}(h)
-\Gamma^{(1)}_{\rm constant}(0)
={}&\frac32\log(1+2h^2/3)-\frac32\log(1+h^2/3)\\
&-\frac12\log(1+h^2)-2\log(1+h^2/4).
\tag{5.1}
\end{aligned}
$$

All factors are strictly positive. The replay verifies (5.1) as an
identity of rational determinant ratios. It can be added to the
nonconstant factor with the quartic term treated in the chosen
renormalization scheme. This finite Gaussian calculation does not
replace the non-Gaussian constant-mode integration in
[the reduced quantum theory](zero_mode_quantum.md).

## 6. Normalized Gaussian insertions

Let $\Pi_R$ be the orthogonal Fourier projection onto
$0<|n|_\infty\le R$, and restrict all sources to zero mean.
The normalized covariances of the stated Gaussian sector are
$g^2K_1^{-1}$ on gauge fluctuations, $K_0^{-1}$ for the complex
ghost pair, and $g^2\not D^{-1}C^{-1}$ for the ordered Majorana pair.
These are the original action coefficients. The charge matrix is
unitary, so it does not increase the norm in the last estimate.

On the omitted modes $|p|\ge2\pi(R+1)/L$. From (2.2),

$$
\|K_1(p)^{-1}\|\le\frac2{p^2},\qquad
\|K_0(p)^{-1}\|\le\frac3{2p^2},\qquad
\|\not D(p)^{-1}\|\le\frac3{2|p|}.
\tag{6.1}
$$

For any fixed nonnegative integer $q$ and zero-mean test functions
$f_1,f_2$ with $(-\Delta)^{q/2}f_i\in L^2$, Parseval and
Cauchy--Schwarz give the following absolute errors in their
normalized two-source pairings:

$$
\begin{aligned}
|\text{gauge pairing error}|
&\le2g^2
 \left(\frac{L}{2\pi(R+1)}\right)^{2q+2}
 \|(-\Delta)^{q/2}f_1\|_2\|(-\Delta)^{q/2}f_2\|_2,\\
|\text{ghost pairing error}|
&\le\frac32
 \left(\frac{L}{2\pi(R+1)}\right)^{2q+2}
 \|(-\Delta)^{q/2}f_1\|_2\|(-\Delta)^{q/2}f_2\|_2,\\
|\text{gluino pairing error}|
&\le\frac{3g^2}{2}
 \left(\frac{L}{2\pi(R+1)}\right)^{2q+1}
 \|(-\Delta)^{q/2}f_1\|_2\|(-\Delta)^{q/2}f_2\|_2.
\tag{6.2}
\end{aligned}
$$

Use the Fourier coefficient convention
$\widehat f(p)=L^{-4}\int_{T_L^4}e^{-\mathrm ip\cdot y}f(y)\,d^4y$,
so Parseval reads $\|f\|_2^2=L^4\sum_p\|\widehat f(p)\|^2$.
For example, for the gluino the omitted scalar majorant is
$\frac32g^2L^4\sum_{\rm omitted}|p|^{-1}
 \|\widehat f_1(p)\|\|\widehat f_2(p)\|$.
Extract $[L/(2\pi(R+1))]^{2q+1}$ and apply Cauchy--Schwarz to
$|p|^q\widehat f_1$ and $|p|^q\widehat f_2$. Each Fourier square
sum contributes $L^{-4}$ times the corresponding squared $L^2$
norm, canceling the displayed $L^4$ after taking both square roots.
The other two calculations replace $|p|^{-1}$ by $|p|^{-2}$.
Every covariance normalization has already canceled in the Gaussian
expectation; no partition lower bound is left implicit.

For $2k$ fixed gluino tests, if each full and truncated covariance
entry has modulus at most $M$ and every entry changes by at most
$\epsilon$, the ordered Wick Pfaffian changes by at most

$$
(2k-1)!!\,kM^{k-1}\epsilon.
\tag{6.3}
$$

There are $(2k-1)!!$ pairings. For each product of $k$ entries,
replace one factor at a time to obtain the bound
$kM^{k-1}\epsilon$; taking the sum proves (6.3), with the Pfaffian
signs retained before the absolute bound. The Gaussian bosonic Wick
sum obeys the same bound. The quantities $M,\epsilon$ can be read
directly from (6.1)--(6.2) for the specified tests. This proves a
normalized insertion certificate, not only a determinant estimate.

## 7. Failure controls and replay

Three restrictions are material.

First, omission of the Majorana factor leaves the quadratic term
$6-4z$; omission of the quartic subtraction leaves the explicitly
divergent sum (3.2). A determinant certificate needs both the correct
multiplet and its local counterterm.

Second, the unblocked constant gauge operator has five zero modes.
It cannot be included in a mean-zero Gaussian inverse without the
separate treatment in Section 5. Nor does small curvature alone give
the needed unblocked gauge gap for arbitrary periods. For
$p=(2\pi/L,0,0,0)$ the gauge matrix has an eigenvalue

$$
\frac{2\pi}{L}\left(\frac{2\pi}{L}-2h\right).
$$

It is negative when $hL>\pi$, even along $h\to0$ with $hL$ held at
a constant larger than $\pi$. This concerns the unblocked operator
used in (1.3); it does not contradict a separate gap theorem with a
covariant blocking term. The theorem here imposes $|h|L\le1$ and
proves its own gap. The special self-dual spectral cancellation also
does not apply, since (1.1) is purely magnetic and nonzero.
[Comparison with the self-dual result](self_dual_spectrum.md)

Third, (6.2) assumes the stated test norms. A point source in four
dimensions is not an $L^2$ test, and the omitted coincident bosonic
covariance sum is not controlled by this estimate. Interacting
coincident insertions and the full dynamical massless low spectrum
remain additional quantum questions.

Run

~~~sh
python3 -I -B n1/nonconstant_quantum_control.py
~~~

The replay checks the matrices, their determinant factors, their
constant-mode spectra, the stationary coarse source, all four Taylor
coefficients, the 256 rational remainder boxes, and the hypercubic
angular sum. For the finite sum it brackets $\pi$ by Machin's identity

$$
\pi=16\arctan(1/5)-4\arctan(1/239)
$$

with alternating-series rational enclosures. Every positive logarithm
is evaluated using

$$
\log u=2\sum_{j=0}^{m-1}
 \frac{[(u-1)/(u+1)]^{2j+1}}{2j+1}+\text{remainder},\qquad
|\text{remainder}|\le
\frac{2|(u-1)/(u+1)|^{2m+1}}
     {(2m+1)(1-|(u-1)/(u+1)|^2)}.
$$

Outward rational arithmetic handles the whole expression (2.4).
The three-square multiplicities of the spatial momenta reduce the
number of distinct expressions evaluated, while retaining every
Fourier label with its full multiplicity.
At $|h|L=1/2$, $R=8$, the result is

$$
\begin{aligned}
-\frac{11498604861}{10^{15}}
&\le\Gamma^{(1)}_{>4,8}
\le-\frac{574930243}{5\cdot10^{13}},\\
-\frac{11886716621}{10^{15}}
&\le\Gamma^{(1)}_{>4,\infty}
\le-\frac{1149215559}{10^{14}},\\
|\Gamma^{(1)}_{>4,\infty}-\Gamma^{(1)}_{>4,8}|
&\le\frac{388111761}{10^{15}}<10^{-6}.
\end{aligned}
$$

The corresponding positive-factor relative error is less than
$1/999999$ by (4.5). These intervals certify a strictly nonzero
nonconstant quantum correction. Its nonzero value is not a SUSY Ward
defect: (1.3) is a background fluctuation logarithm, and a Ward test
must also vary the appropriate fields and source terms. The certified
error here is the error from the omitted Fourier modes in this
specified quantity. It does not assert a new continuum gauge
probability or a supersymmetric all-orders quantum limit.
