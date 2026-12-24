# Scalar normalization and the local expansions after substitution

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C15. Li Botao, operator. OpenAI Codex GPT-6 /root,
24 December 2026 UTC. Use [lift (1)–(6)](overlap_full_activities_lift_dec24.md),
[center (1)–(5)](overlap_full_activities_center_dec24.md)
and [rough (2)](overlap_full_activities_rough_dec24.md)
through **f99005f67123760b5e146a5c3765900cc9358008**.

## 1. Output without the selected labels

In [domain (2)](overlap_full_activities_domain_dec24.md)
the incoming constant $v$ is per site. Use $R(V)$ for the
links of [reserve §1](overlap_full_activities_reserve_dec24.md)
with all hard logarithms zero. Set
$$
 \begin{aligned}
 v_{\rm out}&=81v-6\log 3+
             240\log[(2\pi/\beta)^{3/2}J(0)],\\
 W_{\rm out}(V)&=\log\det T_J+
        W(R(V))+\log\operatorname{Pf}(CL)(R(V)).
 \end{aligned}                                                       \tag{1}
$$
The last term uses the same smooth extension of the integrated
lift logarithm even on a forbidden reference. Use domain (2)
with the permanent coefficient $d'/2$, the list of center §1
and the matrix of lift (6). The Gaussian probability measures
will be split by the actual large coordinates. If their
one-coordinate good probability is $p$, add $240\log p$
per outgoing site to (1) at that split. This convention uses
$240$ three-vectors per outgoing site, and all $80$ frame
measures have integral one.

For the determinant in (1) one convenient expansion is
$$
    \log\det T_J
      =-\tfrac12\operatorname{Tr}\log K^0
          +\tfrac12\operatorname{Tr}\log(1+K_J).                    \tag{2}
$$
The second term uses the convergent trace series by (7)
of reserve. Give each entry of $K_J$ the combined finite
support used there. At support exponent at most the reciprocal
of its ball size the unscaled weighted absolute row and
column sums through any one fixed derivative order are
bounded by a polynomial times $\sigma^J$, hence eventually
less than $1/4$. For the first term put $B_0=1-K^0/M_0$.
Use $\log M_0$ times the identity and the negative logarithm
series in $B_0$. For this determinant expansion group the $240$
hard three-vectors of each cell in one Euclidean block. Use its
operator norm, with trace price $720$ per diagonal block. For a chunk of length $n$ the entry bound
is $\sigma^n$, the number of endpoints per row at most
$(2(n+1)l_0+3)^4$. Choose $n$ with their product below
$1/32$. Use support exponent at most the reciprocal of
this ball size and a fixed sufficiently small positive
derivative radius, so the chunk costs less than $1/4$
in both row and column sums. Finite remainders of length
below $n$ and traces are handled by domain §1.
This gives smooth rooted expansions with at least $k+1$
derivatives. For polynomial $l_0$ and inverse-polynomial
gap $1-\sigma$, a polynomial $n$ suffices. For example
doubling $n$ until the displayed strict test succeeds
terminates with such a bound, by $\sigma^n\le e^{-(1-\sigma)n}$.
The derivative counts in reserve §3 show that the reciprocal
derivative radius and the sums at zero derivative radius
are at most polynomial when the finite bounds there are.
One can take the derivative radius to be the reciprocal of
$32$ times one plus the sum of the unscaled positive derivative
bounds on the chunk. Thus (2) uses no infinite expansion
with a whole ball charged at every successive power.

## 2. Scalar and fermion differences

The factors still to integrate in addition to center (2),
(4), the Haar and incoming face factors, the inserted labels
and their Wick evaluations, are the exponential of
$$
 \begin{aligned}
    &W(U)-W(R(V))\\
    &+\log\operatorname{Pf}(CL)(U)
                      -\log\operatorname{Pf}(CL)(R(V))\\
    &+\tfrac12\chi^T C'\big(A_c(U)-A_c(R(V))\big)\chi
                         -\tfrac12\chi^TC'P(V)\chi .                \tag{3}
 \end{aligned}
$$
Here $P$ is the diagonal correction of lift §4. Use the same
frames in each difference. Take the orbit-independent scalar
and matrix references in the tree frame. Their full sums
transform by the given gauge laws. The raw tag entries and
incoming interactions can still use their original frame
variables in all evaluations. Thus (3) is an exact subtraction
including all scalar constants. The second line is a difference
of extended functions. Its recombination at $U$ agrees with
the physical value wherever the first collar is nonzero.
Every forbidden tuple is killed by an original collar factor.
No branch of a logarithm at a zero of that factor is used.

For the first three lines pair corresponding local terms.
For the last line use one term per site. Group terms of the
same support and type before taking the exponential of each.
Let $s_0>0$ and $C_0\ge1$ bound the pre-substitution expansions
as in domain (1), with unscaled derivatives through $k+1$
and including the norms of the matrices $M,H$ of lift (1).
In converting to individual slot coefficients a factor $144$
per site-pair block suffices, and each endpoint can carry at
most one field variable in that block. With retained radius
$r'\ge1$, multiply the bounds for (3) by
$300(1+r')^2$ after allowing both evaluations.
Here and below one can use a smaller $s_0$ and larger $C_0$
to cover the finitely many families together.

We give details of the support and derivative accounting.
Replace the current links by their tree expressions (1) of
center, retaining the frames. Each old site reads a bounded
number of old links and their coarse projections. Allow a
connected neighborhood of size $D_0$ about the projected
site containing every coefficient, flag test, frame and
Gaussian coordinate used in that substitution, and all
vertices of paths joining them. Take $D_0$ also larger than
the number of possible old sites whose neighborhoods contain
any one outgoing site. Such a bound is $81$ times a
four-dimensional ball count with the enlarged finite range.
Then an old support of size $m_0$ has size at most $D_0 m_0$
on the new lattice. The change of root for the sum costs
at most $D_0$. Take $s_{\rm new}D_0\le s_0/4$ in this estimate.

For derivatives use the outgoing radius $1/\sqrt\beta$
or smaller. At a fixed $\phi$ let $t_\phi$ be the maximum
of $|\phi_e|$ on the support in question, taking zero for
an empty list. Derivatives of the incoming link through the
tree substitution, in units of the incoming radius
$\rho_0/\sqrt\beta$, have positive-order sum bounded by
$$
        C_1(1+\rho_0^{-1})(1+R+t_\phi)^{k+1}.                      \tag{4}
$$
Here $C_1$ can be taken polynomial in the finite bounds
through $k+1$, the neighborhood sizes and $k$-dependent
constants, for fixed $k$. In fact on the extended support
$|f_P|\le3R$ and every positive scaled derivative of $f_P$
is bounded by the corresponding derivative of the face
word times a fixed constant. Use the product rule on
$T_J,y,u$ and one explicit $1/\sqrt\beta$ on $v$ in
center (1). The other link factors are fixed products,
and derivatives of a unitary exponential on real arguments
are bounded by the integrals of ordered products of unitaries
and the inserted directions. The left velocities and their
derivatives follow by multiplication by the inverse link.
Frame Haar variables are held fixed. These arguments give
(4) also for derivatives of the smooth extensions on the
specified supports. The same calculation for the coefficient
functions in (3) uses $\rho_0=1$.

For all derivative orders together an old local norm therefore
costs at most
$$
 (k+1)!\big[\,1+C_1(1+\rho_0^{-1})
                         (1+R+t_\phi)^{k+1}\,\big]^{k}              \tag{5}
$$
times its original value, increasing $C_1$ if necessary.
Indeed in an ordered chain rule each differentiated argument
uses a nonempty subset of the $k$ positions. Summing partitions
and their ordered sublists gives this bound with a constant
depending only on $k$, absorbed in $C_1$. Sums of input
locations are already taken in the original ordered norm.
No power per site is needed in (5). Only a differentiated
factor incurs a positive-order price. In particular incoming
$z_X$ need no extra derivatives. When several factors occur
in one product, at most $k$ of them have a positive order.

## 3. Finite and long supports

Classify (3) at a length cutoff $T$ in the original support
size, always treating the local correction as finite.
On an all-small support, with $|\phi_e|\le R$, no flag
on the correction support and $3R/\sqrt\beta<\theta/2$ in
lift §4, the finite
differences in (3) together have unscaled coefficient
sum, with the **gauge derivatives scaled** as in (4),
bounded at each root by
$$
     C_2(1+r')^2(1+R)^{(k+2)^2}/\sqrt\beta .                        \tag{6}
$$
For order zero integrate the derivative along
$\exp(t v_e)R_e$, $0\le t\le1$. Its displacement costs
one factor $(1+R)/\sqrt\beta$ times the finite row bounds.
For higher orders differentiate this same integral, using
the spare derivative. The diagonal correction vanishes if
no nearby face is flagged, by lift §4. The constant $C_2$
is polynomial in $C_0,C_1,D_0$ and the finite row bounds,
for fixed $k$. The preserved support weight follows from
the preceding size inequality. Split each exponential as
one plus its deviation except at the mandatory rough factors.
At a norm below one the deviation costs at most $e$ times
the exponent norm.

On a rough finite support the *zero-order* price of the
exponential is bounded by the exponential of the actual
absolute log-term norm from §2. Charge all finite terms
meeting a prescribed list of large coordinates or flags
by summing those norms over their incident roots. With
$C_0,D_0$ enlarged to include the diagonal correction this
costs at most
$$
          \exp[300 D_0 C_0 (1+r')^2
                         \,(\#\mathrm{coordinates}+\#\mathrm{flags})].
                                                                         \tag{7}
$$
For positive derivatives apply the finite product rule on
that exponential. Keep its zero-order bound and multiply
by a polynomial in the corresponding derivative bounds and
the cardinalities, of fixed degree for fixed $k$.

For the longer terms use the deviation expansion everywhere.
Their rooted zero-order log sums cost at most
$300D_0 C_0(1+r')^2 e^{-s_0 T/2}$, **including** the reduced
weight. At any positive order the log bounds have the
same tail times (5), with $\rho_0=1$. To differentiate an
exponential use only its zero-order bound for the exponential
left over, so the additional cost is polynomial in its
log norms and (5). When taking a product, use these
polynomials on the differentiated factors alone. For
example if the total long zero-order bound is below one
and the first $k$ log bounds with (5) removed have the
same summable majorant, an individual deviation of every
order is bounded by that majorant times
$e(k+1)![1+\text{right side of (5)}]^k$.
Thus the large values of $t_\phi$ in derivative estimates
occur only a bounded number of times in a joined integral.
Their payment is given by the Gaussian reserve. The
zero-order expansion itself is uniformly bounded on all
compact tuples.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
