# Certified quantum truncation error for the reduced Gaussian block

This note controls an actual interacting integral, with its normalization
in the denominator. The sector and action are exactly those of
[the constant-mode quantum integral](zero_mode_quantum.md), Section 3.
The parameter remains $s=|\Lambda|/g^2$ and $\hbar=1$. The Gaussian remains
$3s\|v_A-A\|^2+s(v_\lambda-\lambda)^TC(v_\lambda-\lambda)$.
No field or integration-measure normalization is changed.

**Result.** Truncate the fine bosonic integration to the fixed ball
$\|A\|\le8$. For every $s\ge1$ and $\|v_A\|\le1$, the error in the
complete physical effective action, in the coefficient absolute-sum norm
of its twelve coarse Grassmann components, is at most $2\,10^{-10}$.
The same calculation controls a normalized quadratic insertion, the
body's first coarse derivative, and one specified SUSY boundary insertion.
The constants are certified by exact polynomial and rational arithmetic.
This is a uniform estimate in this dimensionally reduced sector. It does
not include nonconstant four-dimensional modes or the full BV sources.

## 1. The physical body and an exact massive Pfaffian

Use the existing real $4$-by-$3$ matrix $A$, $Q=A^TA$, the twelve-component
fine gluino $\lambda$, coarse fields $(v_A,v_\lambda)$, and
$d(A)=\gamma^\mu\operatorname{ad}(A_\mu)$.
In this note $V(A)$ denotes the existing bosonic polynomial without its
coefficient $s$:

$$
V(A)=\frac14\big[(\operatorname{tr}Q)^2-\operatorname{tr}(Q^2)\big]
=\frac12\sum_{\mu<\nu}\|A_\mu\times A_\nu\|^2.
\tag{1.1}
$$

The invariant adjoint norm is unchanged. All matrix norms below are the
Euclidean operator or Frobenius norms on these fixed coordinates.
The charge matrix is the repository's $C$, extended by the color identity.
Berezin integration uses its existing orientation, dividing the resulting
Pfaffian by $\operatorname{Pf}C$.

The mass-dependent Pfaffian has the exact polynomial identity

$$
\boxed{\frac{\operatorname{Pf}[C(m+d(A))]}{\operatorname{Pf}C}
=m^2(m^2+\operatorname{tr}Q)^2+4\det Q.}
\tag{1.2}
$$

For completeness, proper spacetime and adjoint color rotations preserve
the Pfaffian ratio. A signed singular-value decomposition puts $A$ on
the first three spacetime axes with entries $x,y,z$. Its fourth zero row
allows a sign reversal to be completed to a proper spacetime rotation.
The Dirac matrix on these entries is the color-block matrix

$$
d=\begin{pmatrix}
0&-z\gamma_3&y\gamma_2\\
z\gamma_3&0&-x\gamma_1\\
-y\gamma_2&x\gamma_1&0
\end{pmatrix}.
$$

Using $\gamma_j=\sigma_2\otimes\sigma_j$ for $j=1,2,3$,
$\gamma_4=\sigma_1\otimes\mathbf1$, and the spin charge matrix
$\gamma_2\gamma_4$, the Pfaffian recurrence

$$
\operatorname{Pf}K
=\sum_{j=2}^{12}(-1)^j K_{1j}\operatorname{Pf}K_{\widehat1\widehat j}
$$

gives the following complete polynomial:

$$
\begin{aligned}
\frac{\operatorname{Pf}[C(m+d)]}{\operatorname{Pf}C}
={}&m^6+2m^4x^2+2m^4y^2+2m^4z^2\\
&+m^2x^4+m^2y^4+m^2z^4
 +2m^2x^2y^2+2m^2x^2z^2+2m^2y^2z^2\\
&+4x^2y^2z^2.
\end{aligned}
$$

The signed singular-value reduction proves (1.2) for every real $A$;
the replay evaluates the recurrence symbolically. At $m=0$ it agrees
with the existing massless Pfaffian $4\det Q$.

Set all coarse fermions and BV sources to zero. The fine fermionic
quadratic form is $s\lambda^TC(2+d(A))\lambda/2$. Write $\rho_s(v_A)$
for this positive body of $e^{-W}$, and $\rho_{s,R}(v_A)$ for the same
integral over $\|A\|\le R$. Equation (1.2) gives

$$
\begin{aligned}
\rho_s(v_A)
&=s^6\int_{\mathbb R^{12}}
  \big[64+32\|A\|^2+4\|A\|^4+4\det Q\big]
  e^{-sV(A)-3s\|A-v_A\|^2}\,dA,\\
64
&\le64+32\|A\|^2+4\|A\|^4+4\det Q\\
&\le64\left(1+\frac{\|A\|^2}{2}
              +\frac{\|A\|^4}{16}+\frac{\|A\|^6}{432}\right).
\tag{1.3}
\end{aligned}
$$

The last inequality uses $\det Q\le(\operatorname{tr}Q/3)^3$ for the
three nonnegative eigenvalues of $Q$. It supplies both a positive lower
bound and a polynomial upper bound; no unproved inverse-Dirac moment is
needed in this blocked sector.

## 2. A normalization lower bound with all constants

Let $u$ have twelve independent centered Gaussian entries with variance
$\sigma^2$. For a fixed pair of spacetime rows $\mu<\nu$,

$$
\begin{aligned}
\mathbb E\big(\|w_\mu+u_\mu\|^2\|w_\nu+u_\nu\|^2\big)
={}&\|w_\mu\|^2\|w_\nu\|^2
 +3\sigma^2(\|w_\mu\|^2+\|w_\nu\|^2)+9\sigma^4,\\
\mathbb E\big(((w_\mu+u_\mu)\cdot(w_\nu+u_\nu))^2\big)
={}&(w_\mu\cdot w_\nu)^2
 +\sigma^2(\|w_\mu\|^2+\|w_\nu\|^2)+3\sigma^4.
\end{aligned}
$$

Each of the four row norms occurs in three pairs. Thus (1.1) gives

$$
\mathbb EV(w+u)=V(w)+3\sigma^2\|w\|^2+18\sigma^4.
\tag{2.1}
$$

Choose $\sigma^2=1/(6s)$. For any real center $w$, the quadratic shift is

$$
3s\|w+u-v_A\|^2
=3s\|u\|^2+6s\,u\cdot(w-v_A)+3s\|w-v_A\|^2.
$$

The linear term has Gaussian expectation zero. Applying Jensen's
inequality to the exponential, and retaining the lower bound $64$ in
(1.3), proves

$$
\boxed{\rho_s(v_A)\ge\frac{64\pi^6}{3^6}
 \exp\!\left[-sV(w)-\frac{\|w\|^2}{2}-\frac1{2s}
                 -3s\|w-v_A\|^2\right].}
\tag{2.2}
$$

Indeed the Gaussian integral is $(\pi/(3s))^6$, whose product with
$64s^6$ is the displayed prefactor. The center $w$ need not solve any
stationary equation; a computed center can therefore improve a certified
pointwise bound without assuming exact stationarity.

For a uniform bound on $\|v_A\|\le M$, choose $w=v_A$.
The inequality $\operatorname{tr}Q^2\ge(\operatorname{tr}Q)^2/3$ gives
$V(v_A)\le\|v_A\|^4/6$. Consequently

$$
\rho_s(v_A)\ge\frac{64\pi^6}{3^6}
 \exp\!\left[-\frac{sM^4}{6}-\frac{M^2}{2}-\frac1{2s}\right].
\tag{2.3}
$$

## 3. Certified normalized tails and inserted observables

Fix $R>M\ge0$. The cutoff ball $\|A\|\le R$ is independent of $v_A$.
It is invariant under global $SU(2)$ conjugation. On its complement,
$u=A-v_A$ satisfies $\|u\|>R-M$ and
$\|A\|^2\le2M^2+2\|u\|^2$.

The following explicitly finite analytic majorant is denoted by
`tail_bound` in the formulas below. The Python function with that name
returns a rational upper enclosure of this analytic quantity, not its
exact real value. Its two insertion indices $n,k$ are nonnegative integers.
Define its nonnegative coefficients $b_j$ by the displayed polynomial,
not by an asymptotic expansion:

$$
\begin{aligned}
&\left[1+\frac{2M^2+2t}{2}
       +\frac{(2M^2+2t)^2}{16}
       +\frac{(2M^2+2t)^3}{432}\right]
  (1+2M^2+2t)^n
=\sum_{j=0}^{n+3}b_jt^j,\\
&\operatorname{tail\_bound}(s,M,R;n,k)\\
&\quad=
\frac{\exp[sM^4/6+M^2/2+1/(2s)]}{120}
\sum_{j=0}^{n+3}\frac{b_j}{(3s)^{j+k}}
 \Gamma\big(6+j+k,3s(R-M)^2\big).
\tag{3.1}
\end{aligned}
$$

Here the upper incomplete gamma function at integer shape is exactly

$$
\Gamma(N,x)=(N-1)!e^{-x}\sum_{\ell=0}^{N-1}\frac{x^\ell}{\ell!}.
\tag{3.2}
$$

Writing $d\nu_{s,v_A}$ for the positive probability measure obtained
by dividing the integrand in (1.3) by $\rho_s(v_A)$, the bound is

$$
\int_{\|A\|>R}(1+\|A\|^2)^n\|A-v_A\|^{2k}
             \,d\nu_{s,v_A}
\le\operatorname{tail\_bound}(s,M,R;n,k).
\tag{3.3}
$$

To verify the radial constant, the area of the unit eleven-sphere is
$2\pi^6/\Gamma(6)=\pi^6/60$, and

$$
\int_{R-M}^\infty r^{11+2j+2k}e^{-3sr^2}\,dr
=\frac{\Gamma(6+j+k,3s(R-M)^2)}{2(3s)^{6+j+k}}.
$$

Multiplying by $64s^6\pi^6/60$ and dividing by (2.3) gives (3.1).
Only $e^{-sV}\le1$, the polynomial bound (1.3), and the explicit
normalization lower bound were used.

For brevity in the following inequalities, $\tau$ is the actual lost
body probability and $T$ is the numerical bound with $n=k=0$:

$$
\tau=1-\frac{\rho_{s,R}(v_A)}{\rho_s(v_A)},\qquad
0\le\tau\le T:=\operatorname{tail\_bound}(s,M,R;0,0).
$$

Let $\mathbb E_R$ mean conditioning $\nu_{s,v_A}$ on $\|A\|\le R$.
The exact decomposition into retained and discarded sets gives

$$
\mathbb E f-\mathbb E_R f
=\int_{\|A\|>R}f\,d\nu_{s,v_A}-\tau\mathbb E_R f.
\tag{3.4}
$$

It proves both the bounded-insertion estimate and the actual unbounded
quadratic-insertion estimate

$$
\begin{aligned}
|\mathbb E f-\mathbb E_Rf|&\le2\|f\|_\infty T,\\
|\mathbb E\|A\|^2-\mathbb E_R\|A\|^2|
&\le\operatorname{tail\_bound}(s,M,R;1,0)+R^2T.
\tag{3.5}
\end{aligned}
$$

For $T<1$, the positive body and its logarithm satisfy

$$
0\le1-\frac{\rho_{s,R}}{\rho_s}\le T,\qquad
0\le-\log\rho_{s,R}+\log\rho_s
=-\log(1-\tau)\le\frac{T}{1-T}.
\tag{3.6}
$$

Differentiation in $v_A$ is legitimate under the Gaussian and leaves the
fixed integration boundary unchanged. Since
$\nabla_{v_A}\log\rho_s=6s\,\mathbb E(A-v_A)$, the same formula for
$\rho_{s,R}$, (3.4), and $\|u\|\le(1+\|u\|^2)/2$ yield

$$
\begin{aligned}
\|\nabla_{v_A}(-\log\rho_{s,R}+\log\rho_s)\|
\le6s\left[
\frac{T+\operatorname{tail\_bound}(s,M,R;0,1)}2+(R+M)T
\right].
\tag{3.7}
\end{aligned}
$$

No derivative estimate is inferred merely from closeness of two
functions; (3.7) follows by differentiating their actual integrals.

## 4. All twelve-generator physical fermion coefficients

Keep the coarse gluino $v_\lambda$ and keep the BV sources zero.
The fine fermionic action at fixed $A$ expands as

$$
\begin{aligned}
\frac{s}{2}\lambda^TCd(A)\lambda
  +s(v_\lambda-\lambda)^TC(v_\lambda-\lambda)
={}&\frac{s}{2}\lambda^TC(2+d(A))\lambda
      -2s v_\lambda^TC\lambda+s v_\lambda^TCv_\lambda\\
={}&\frac{s}{2}
 [\lambda-2(2+d(A))^{-1}v_\lambda]^TC(2+d(A))
 [\lambda-2(2+d(A))^{-1}v_\lambda]\\
&+\frac{s}{2}v_\lambda^TC[2-4(2+d(A))^{-1}]v_\lambda.
\tag{4.1}
\end{aligned}
$$

This identity uses $d(A)^TC=Cd(A)$, the existing Majorana transpose.
Berezin translation has unit Jacobian. Therefore the full physical
density is exactly

$$
e^{-W(v_A,v_\lambda)}
=\rho_s(v_A)\,
\mathbb E\exp\!\left[
 -\frac{s}{2}v_\lambda^TC[2-4(2+d(A))^{-1}]v_\lambda
\right].
\tag{4.2}
$$

The truncated density has $\rho_{s,R}$ and $\mathbb E_R$ in the same
formula. This rational spin matrix belongs to the reduced Gaussian
block. Equation (4.2) does not identify it with an arbitrary-background
four-dimensional lattice Dirac matrix.

For real $A$, $d(A)^\dagger=-d(A)$ and $C$ is unitary.
On an eigenvalue $i\omega$ of $d(A)$ the bracketed matrix in (4.2)
has eigenvalue $2i\omega/(2+i\omega)$, of modulus
$2|\omega|/\sqrt{4+\omega^2}\le2$.
Its Frobenius norm squared is at most $12\cdot4=48$.
After multiplication by $C$ it is skew; hence the sum of the squares
of its 66 independent upper-triangle entries is at most 24.

The coefficient absolute-sum norm $\|\cdot\|_1$ means: expand in the
fixed ordered monomials in the twelve entries of $v_\lambda$, then sum
the absolute values of all complex coefficients. It is submultiplicative
because every product monomial is zero or one signed ordered monomial.
The quadratic exponent in (4.2) thus has norm at most

$$
s\sqrt{66}\sqrt{24}=12\sqrt{11}\,s<40s.
\tag{4.3}
$$

The factor $1/2$ in (4.2) is canceled by the two equal contributions of
each independent skew pair. Its exponential stops at the sixth power.
Put

$$
N_s=\sum_{j=1}^{6}\frac{(40s)^j}{j!}.
$$

Write $h$ and $h_R$ for the two normalized Grassmann factors in (4.2).
Both have body one. Their coefficient norms satisfy

$$
\|h-1\|_1,\ \|h_R-1\|_1\le N_s,
\qquad
\|h-h_R\|_1\le2N_s\tau.
\tag{4.4}
$$

The second bound is (3.4) applied coefficientwise to the finite
Grassmann exponential minus one. The constant coefficient cancels.
Since $h-1$ and $h_R-1$ begin at degree two, their logarithms stop at
the sixth power. The exact identity

$$
(h-1)^j-(h_R-1)^j
=\sum_{\ell=0}^{j-1}(h-1)^\ell(h-h_R)(h_R-1)^{j-1-\ell}
$$

gives

$$
\begin{aligned}
\|\log h-\log h_R\|_1
&\le\sum_{j=1}^{6}\frac1j\,jN_s^{j-1}\|h-h_R\|_1\\
&\le2N_s\tau\sum_{j=0}^{5}N_s^j.
\end{aligned}
$$

Combining this with (3.6) proves the complete physical-action bound

$$
\boxed{\|W_R(v_A,v_\lambda)-W(v_A,v_\lambda)\|_1
\le\frac{T}{1-T}+2N_sT\sum_{j=0}^{5}N_s^j.}
\tag{4.5}
$$

This includes the body and all induced two-, four-, six-, eight-, ten-
and twelve-gluino coefficients. No fermion field is treated as a real
random variable.

## 5. A normalized boundary term for a specified SUSY insertion

The same integral supplies an explicit boundary estimate. At
$v_\lambda=0$ and zero BV sources, consider the original reduced
variation

$$
\delta_\xi A_\mu^a=-\lambda^{aT}C\gamma_\mu\xi,
\qquad
\delta_\xi\lambda=-\frac14[\gamma^\mu,\gamma^\nu]
                       [A_\mu,A_\nu]\xi.
\tag{5.1}
$$

It preserves the fine reduced action and has zero Berezin divergence;
these are the variations used in the
[constant-field Ward proof](constant_quartic.md), Section 3.
The Gaussian block at fixed coarse fields need not be invariant.
For one fine gluino insertion $O=\lambda_\beta^b$, the exact Ward
identity on the fine ball is

$$
\langle\delta_\xi\lambda_\beta^b\rangle_R
-\langle\lambda_\beta^b\,\delta_\xi G\rangle_R
=\frac{\mathcal B_R(\lambda_\beta^b)}{\rho_{s,R}(v_A)},
\tag{5.2}
$$

where the expectations include fine Berezin integration,

$$
\begin{aligned}
G&=3s\|A-v_A\|^2+s\lambda^TC\lambda,\\
\delta_\xi G
&=6s(A-v_A)\cdot\delta_\xi A+2s\lambda^TC\delta_\xi\lambda,\\
\mathcal B_R(\lambda_\beta^b)
&=\int_{\|A\|=R}d\sigma\,d\lambda\
 \lambda_\beta^b e^{-S_{\rm red}-G}(\delta_\xi A\cdot n).
\end{aligned}
$$

Here $n=A/R$ is the outward unit normal. The change-of-variables terms
are explicit: the fine flat-coordinate SUSY divergence
is zero, whereas its action variation is the explicit $\delta_\xi G$
in (5.2). This is the finite-domain identity of
[quantum Ward control](quantum_ward_control.md), Section 1.

At fixed $A$, the fine covariance has norm

$$
\|[sC(2+d(A))]^{-1}\|\le\frac1{2s}.
\tag{5.3}
$$

Each column of $C\gamma_\mu$ in the fixed spin convention has
coefficient absolute sum one, as the replay verifies. For one component
$\xi_\alpha$, the normal contraction in (5.1) therefore has coefficient
absolute sum at most $\sum_{a,\mu}|n_\mu^a|\le\sqrt{12}<4$.
Berezin integration of $\lambda_\beta^b\delta_\xi A\cdot n$ inserts
one covariance, so its absolute coefficient is at most $2/s$ times
the positive body surface integrand.

The latter surface integral, divided by the full density $\rho_s$, is
bounded by the following analytic function. The corresponding Python
function returns a rational upper enclosure, as for (3.1):

$$
\begin{aligned}
\operatorname{sphere\_bound}(s,M,R;n)
={}&\frac{(3s)^6}{60}R^{11}(1+R^2)^n
 \left(1+\frac{R^2}{2}+\frac{R^4}{16}+\frac{R^6}{432}\right)\\
&\times\exp\!\left[
 \frac{sM^4}{6}+\frac{M^2}{2}+\frac1{2s}-3s(R-M)^2
\right].
\tag{5.4}
\end{aligned}
$$

This uses the sphere area $\pi^6R^{11}/60$, (1.3), (2.3), and
$\|A-v_A\|\ge R-M$. The denominator in (5.2) is the **truncated**
density. Accordingly its actual normalized boundary coefficient obeys

$$
\boxed{\left|[\xi_\alpha]
\frac{\mathcal B_R(\lambda_\beta^b)}{\rho_{s,R}(v_A)}\right|
\le\frac{2\operatorname{sphere\_bound}(s,M,R;0)}{s(1-T)}.}
\tag{5.5}
$$

Thus the cutoff error in the displayed Ward equation is certified in
the same interacting measure. It is one specified physical insertion
at zero coarse fermion and zero BV sources, not a bound for the complete
source-dependent quantum master equation.

## 6. A certificate uniform for every $s\ge1$

Choose $M=1$, $R=8$. The exponent in (3.1), after using (3.2), is

$$
\frac{s}{6}+\frac12+\frac1{2s}-147s
=-\frac{881}{6}s+\frac12+\frac1{2s}.
$$

Its difference from its value at $s=1$ is

$$
-\frac{881}{6}(s-1)-\frac{s-1}{2s}
\le-\frac{881}{6}(s-1)\qquad(s\ge1).
\tag{6.1}
$$

Each term of the incomplete-gamma polynomial in (3.1) has an $s$ power
$\ell-j-k$, with $0\le\ell\le5+j+k$. Hence every such term is at most
$s^5$ times its $s=1$ value. For every nonnegative pair $n,k$,

$$
\operatorname{tail\_bound}(s,1,8;n,k)
\le s^5 e^{-881(s-1)/6}
       \operatorname{tail\_bound}(1,1,8;n,k).
\tag{6.2}
$$

The fermionic bound satisfies $N_s\le s^6N_1$ and

$$
2N_s\sum_{j=0}^{5}N_s^j
\le s^{36}\,2N_1\sum_{j=0}^{5}N_1^j.
$$

The potentially largest prefactor in (4.5) is consequently $s^{41}$.
Since $\log s\le s-1$ and $41<881/6$,

$$
s^{41}e^{-881(s-1)/6}
\le e^{(41-881/6)(s-1)}\le1.
\tag{6.3}
$$

Thus the full physical bound at $s=1$ controls all $s\ge1$.
This comparison concerns the analytic majorants (3.1) and (5.4).
The program encloses their $s=1$ values once and then uses the proved
comparison. A fixed-degree rational enclosure of the exponential,
evaluated separately at a larger $s$, need not itself satisfy (6.2).
Equation (3.7) has only one extra $s$, so its prefactor is at most
$s^6e^{-881(s-1)/6}\le1$.
The numerator of (5.5) has the factor
$s^5e^{-881(s-1)/6}\le1$, and its denominator is at least $1-T$ at
$s=1$. Equations (3.5) and (3.6) are also bounded by their values at
$s=1$. Monotonicity of all majorants in $M$ extends the result from
$M=1$ to every $\|v_A\|\le1$.

The replay gives the following rational upper bounds, uniform in
$s=|\Lambda|/g^2\ge1$ and $\|v_A\|\le1$:

| Quantity after the fixed cutoff $\|A\|\le8$ | Certified upper bound |
| --- | ---: |
| Lost body probability | $9\,10^{-52}$ |
| Body logarithm error | $9\,10^{-52}$ |
| Complete physical effective-action coefficient absolute-sum error | $2\,10^{-10}$ |
| Error in $\langle\|A\|^2\rangle$ | $2\,10^{-49}$ |
| Euclidean norm of the body-force error (3.7) | $2\,10^{-49}$ |
| Each boundary coefficient in (5.5) | $9\,10^{-50}$ |

These are upper bounds, not numerical quadrature values. In particular
the fine ball of radius eight is certified for physical-action tolerance
$10^{-6}$. Radius seven does not satisfy this particular conservative
upper envelope; this does not assert that its actual error is large.

## 7. Exact replay and the remaining quantum scope

Run

~~~sh
python3 -I -B n1/reduced_quantum_error.py
~~~

The program proves (1.2) on all signed singular values, (2.1) with all
twelve independent means, and the matrix properties used in the boundary
estimate. It constructs the incomplete-gamma polynomials, chooses an
integer cutoff, and checks every displayed numerical bound with rational
arithmetic. For a nonpositive rational exponent $-x$, it uses

$$
e^{-x}\le\left(\sum_{j=0}^{256}\frac{x^j}{j!}\right)^{-1}
\qquad(x\ge0).
$$

For a positive rational exponent it bounds the remaining Taylor series
by a geometric series after its successive-term ratio becomes less than
one. No floating-point quadrature, sampling result, or fitted decay
constant enters the certificate.

The exact uncut reduced Gaussian pushforward already satisfies the QME
proved in [the constant-mode construction](zero_mode_quantum.md),
Section 3. This note adds a constructive cutoff-error estimate for its
physical sector and the stated boundary insertion. The generated
coarse action can contain higher gluino interactions, all included in
(4.5). Controlling its complete QME residual additionally requires
estimates for the relevant antifield and rigid-source coefficients and
their derivatives; these do not follow from (4.5).

Uniformity in $s$ does not add modes to a twelve-mode integral. The
unblocked reduced theory still has the divergent quadratic moment
proved in [Section 2](zero_mode_quantum.md#2-the-flat-direction-moment);
the Gaussian centered at fixed bounded $v_A$ is the reason the present
conditional measure has the stronger moment bounds. Integrating over
all coarse bosonic fields removes that fixed-center confinement and
cannot use $\|v_A\|\le1$ uniformly. Extending these bounds to nonconstant
fields, then to a four-dimensional continuum trajectory, requires new
estimates rather than a change in the name of this sector.
