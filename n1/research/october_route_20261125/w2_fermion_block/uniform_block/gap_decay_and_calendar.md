# A compact one-step covariance and the missing calendar invariant

Task: W2, Issue #116; existing C15 interface, Wilson--Majorana route.
Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra Pro, uniform_block
agent. This is an analytic proof with separate finite checks, not a Lean
verification or a complete C15/C17 theorem.

## 1. Exact inputs and inherited notation

The source note is
[N15 at PR124](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/17afe8b9a789252b287ff4faab11af546ad16052/n1/research/october_recovery_20261125/15_majorana_block.md),
Git blob e1a695158d0d8dc34b9537e7fa439afc77c68f79.
Its definitions of the centered cells, real orthogonal seam-decorated links
W, unitary shifts T, charge matrix C, Clifford matrices, D_W(m), Q, b and
L_op are retained. In particular, Q is the uniform average over all shortest
paths, with endpoint coefficient 1/9 when L=3. All twelve Majorana
coordinates at every site remain present.

The physical normalization is fixed by
[the canonical exact block](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/82be13a88f2fc0b8f30fa39f2201da0fc538b63f/n1/research/stage30_20261124/wilson/exact_blocking.md).
N15's unscaled retained variable and that physical retained variable must
not be identified. Their explicit matching is given in section 5 below.

The polar block is the already defined tilde Q of
[PR111, section 4](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/0d6283ea26755b4393ee75194c68b03fc33a6427/n1/research/october_rg_inheritance_audit_20261125/symmetry/symmetry_audit.md).
It is used only where explicitly stated. It is not silently substituted
for N15's Q.

The constants gamma and alpha below are respectively a proved positive
accretivity margin and an exponential decay rate. Distance between cells
means the nearest-neighbor graph distance on the coarse periodic torus.
For sets of fine sites, use the distance between their parent cells.

## 2. Review of the one-step Poincare and gap calculation

N15's weighted-variance proof is valid. For one cell, the vectors
W(path) psi(x), with weights 1 divided by the number of shortest paths to x,
have total weight 81. Their mean is (Q psi)(X)/9. Orthogonality of every
transport gives the exact identity

\[
\begin{split}
\sum_{x\in B(X)}\|\psi(x)\|^2
={}&\|Q\psi(X)\|^2\\
&+\sum_{x\in B(X)}\frac1{M(x-3X)}
 \sum_{\wp\in\mathcal P(X,x)}
 \left\|W(\wp)\psi(x)-\frac{Q\psi(X)}9\right\|^2.
\end{split}                                                    \tag{1}
\]

Replacing the weighted mean in the last term by psi(3X) only increases it.
For a path of length k=|x-3X|_1, expand the difference as the sum of its k
transported edge differences. Cauchy--Schwarz bounds its squared norm by
k times the sum of their squared norms. At a fixed edge in direction mu,
the probability of occupying the corresponding step position is bounded
by |x_mu-3X_mu|/k. Summing endpoints with the appropriate sign gives

\[
\sum_{r\in\{-1,0,1\}^4,\ r_\mu=1}|r_\mu|=3^3=27.
\]

Each internal edge belongs to one cell. Therefore, on every compact link
configuration and at every seam position,

\[
\|\psi\|^2\le\|Q\psi\|^2+
27\sum_{\mu=0}^3\|(T_\mu-1)\psi\|^2.                         \tag{2}
\]

N15's general constant L^3(L^2-1)/8 is also justified by its same count.
No claim that this is the optimal constant is made here.

The Hermitian part of the actual Wilson operator is

\[
\frac{D_W(m)+D_W(m)^\dagger}{2}
=m+\frac12\sum_{\mu=0}^3(T_\mu-1)^\dagger(T_\mu-1).
\]

For b>0, set gamma to m+min(b,1/54), whenever that number is positive.
Then

\[
\begin{split}
\operatorname{Re}\langle\psi,L_{\rm op}\psi\rangle
&=m\|\psi\|^2+\frac12\sum_\mu\|(T_\mu-1)\psi\|^2+
b\|Q\psi\|^2\\
&\ge m\|\psi\|^2+\min(b,1/54)
 \left(\|Q\psi\|^2+27\sum_\mu\|(T_\mu-1)\psi\|^2\right)\\
&\ge\gamma\|\psi\|^2.
\end{split}                                                   \tag{3}
\]

In finite dimension this implies

\[
\|L_{\rm op}^{-1}\|,\ \|(L_{\rm op}^\dagger)^{-1}\|
\le\gamma^{-1}.                                               \tag{4}
\]

For the physical kernel, b=1. The concrete uniform window is

\[
|m|\le\frac1{108},\qquad
\operatorname{Re}L_{\rm op}\ge\frac1{108}I,\qquad
\|L_{\rm op}^{-1}\|\le108.                                   \tag{5}
\]

This is a statement about the bare Wilson input. It has no dependence on
the volume, the real compact field, or the temporal seam position.

There is also a useful operator norm bound. The two spin projectors in
each directional hopping term are orthogonal and commute with T_mu, so

\[
\begin{split}
&\left(\frac{1-\gamma_\mu}{2}T_\mu+
       \frac{1+\gamma_\mu}{2}T_\mu^\dagger\right)^\dagger
 \left(\frac{1-\gamma_\mu}{2}T_\mu+
       \frac{1+\gamma_\mu}{2}T_\mu^\dagger\right)=I,\\
&\left\|1-\frac{1-\gamma_\mu}{2}T_\mu-
             \frac{1+\gamma_\mu}{2}T_\mu^\dagger\right\|\le2,\\
&\|D_W(m)\|\le |m|+8,\qquad
\|L_{\rm op}\|\le |m|+8+b.
\end{split}                                                   \tag{6}
\]

Thus (5) also has norm bound 9+1/108, strictly below 10.

### Applying the gap to the existing polar block

At ratio three, averaging the 24 coordinate orders agrees exactly with
N15's average over shortest paths: a path using k nonzero coordinate
directions occurs 24/k! times in the coordinate-order sum. Consequently,
the uncorrected block in PR111 is exactly N15's Q.

The root endpoint contributes I/81 to QQ^T, while contraction gives the
upper bound:

\[
\frac1{81}I\le QQ^T\le I.
\]

For the already defined polar block,

\[
\widetilde Q^T\widetilde Q
=Q^T(QQ^T)^{-1}Q\ge Q^TQ,\qquad
\widetilde Q\widetilde Q^T=I.                                \tag{7}
\]

Equation (2) and the gap (3)--(5) therefore hold with tilde Q as well.
Its exact covariance, charge compatibility, locality inside a cell, and
unchanged physical kernel normalization were proved in PR111. The scalar
contact-composition theorem of the canonical exact block now applies to
this centered coisometry through its stated algebraic hypotheses. That
composition theorem is inherited prior work, not a new result here.

## 3. Exponential decay with explicit uniform constants

Let f(X) be the distance from cell X to the parent cells of B, and let
multiplication by exp(alpha f(parent(x))) act on fine fields. This is a
bounded invertible diagonal matrix on every finite torus. It commutes with
the mass, the diagonal Wilson term, and Q^TQ, since that last operator
connects only points inside one cell. The same is true for tilde Q.

A fine nearest-neighbor step changes f by at most one. Its weighted
multiplier changes by at most exp(alpha)-1. Each of the eight directed
Wilson hopping operators has norm at most one; hence

\[
\left\|e^{\alpha f}L_{\rm op}e^{-\alpha f}-L_{\rm op}\right\|
\le8(e^\alpha-1).                                           \tag{8}
\]

Use

\[
\alpha=\log(1+\gamma/16).
\]

Then the right side of (8) is gamma/2. Factor the perturbed operator as
L_op times I plus its product with the perturbation. The geometric inverse
series converges with norm at most two, proving

\[
\left\|(e^{\alpha f}L_{\rm op}e^{-\alpha f})^{-1}\right\|
\le\frac2\gamma .
\]

On B the multiplier is one. On A its inverse is bounded by
exp(-alpha dist(A,B)). Therefore

\[
\boxed{\ 
\|1_A L_{\rm op}^{-1}1_B\|
\le\frac2\gamma
\exp\!\left[-\log(1+\gamma/16)\operatorname{dist}(A,B)\right].
\ }                                                        \tag{9}
\]

The same proof applies to the adjoint inverse. In window (5), (9) is

\[
\|1_A L_{\rm op}^{-1}1_B\|
\le216\exp\!\left[-\log(1729/1728)\operatorname{dist}(A,B)\right].
                                                               \tag{10}
\]

All norms act on the entire spin-color space. These are operator bounds
between arbitrary sets, not entrywise checks or a count of sampled fields.

## 4. A volume-independent complex neighborhood for the raw block

This section concerns N15's raw shortest-path Q, not its polar correction.
Keep a real compact background fixed. Complexify its adjoint links in
SO(3,C), so the reverse adjoint matrix is both its transpose and its inverse;
the unchanged real spin-structure sign preserves that property. Require each
oriented link transport differs from its real value by at most epsilon in
operator norm; include both orientations in this hypothesis. Spin-structure
signs are unchanged. The analytic Majorana block is Q(z)^T Q(z), with
transpose, not conjugate transpose. Thus C L_op(z) remains skew, as required
for its Pfaffian below.

Every ratio-three shortest path has length at most four. Telescoping its
product and using link norms at most 1+epsilon gives

\[
\|\Pi(z)-\Pi\|\le(1+\epsilon)^4-1,\quad
\|Q(z)-Q\|\le(1+\epsilon)^4-1,\quad
\|Q(z)\|\le(1+\epsilon)^4.                                  \tag{11}
\]

For the middle inequality, the block row Cauchy--Schwarz factor is
sqrt(81)/9=1. Different rows have disjoint supports. Transposition
preserves the complex Euclidean operator norm, so

\[
\begin{split}
\|Q(z)^TQ(z)-Q^TQ\|
&\le\|Q(z)-Q\|(\|Q(z)\|+\|Q\|)\\
&\le\big((1+\epsilon)^4-1\big)\big((1+\epsilon)^4+1\big)\\
&=(1+\epsilon)^8-1.
\end{split}
\]

The eight Wilson hoppings give

\[
\|L_{\rm op}(z)-L_{\rm op}\|
\le8\epsilon+b\big((1+\epsilon)^8-1\big).                    \tag{12}
\]

For 0<=epsilon<=1, the binomial expansion implies

\[
(1+\epsilon)^8-1
=\sum_{q=1}^8{8\choose q}\epsilon^q
\le\epsilon\sum_{q=1}^8{8\choose q}=255\epsilon .
\]

Thus

\[
\epsilon\le\min\!\left(1,\frac{\gamma}{2(8+255b)}\right)
\quad\Longrightarrow\quad
\|L_{\rm op}(z)^{-1}\|\le\frac2\gamma.                       \tag{13}
\]

For (5), epsilon=1/56808 is admitted. In these coordinates the inverse
is holomorphic and its determinant and Majorana Pfaffian are nonzero
throughout the neighborhood. This provides an actual uniform analytic
neighborhood; it does not identify its norm with October's full activity
norm or control a complete interacting output.

If complex mass variation is also required, it suffices to reserve
|delta m|<=gamma/4 and epsilon<=gamma/[4(8+255b)], with epsilon<=1.
The sum of the two perturbations is again at most gamma/2.

The weighted proof also extends to the fixed-mass complex neighborhood:
each hopping has norm at most 1+epsilon. Choosing

\[
\alpha=\log\left(1+\frac{\gamma}{32(1+\epsilon)}\right)
\]

pays a further gamma/4, leaving

\[
\|1_A L_{\rm op}(z)^{-1}1_B\|
\le\frac4\gamma e^{-\alpha\operatorname{dist}(A,B)}.         \tag{14}
\]

## 5. The physical dilation cannot be omitted from the iteration

N15 uses a retained variable with kernel

\[
b^{-6V_c}
\exp[-b(\chi-Q\lambda)^TC(\chi-Q\lambda)/2].
\]

Its scalar constant-mode map is b m/(b+m). At b=1 set
chi=sqrt(3) chi', exactly as N15 Q5 Remark(ii). The corresponding Berezin
Jacobian is 3^(-6V_c), giving the canonical physical kernel

\[
3^{-6V_c}
\exp[-3(\chi'-Q\lambda/\sqrt3)^TC(\chi'-Q\lambda/\sqrt3)/2].
                                                               \tag{15}
\]

The physical operator after the step is therefore

\[
3-3Q(D+Q^TQ)^{-1}Q^T.                                      \tag{16}
\]

This is the existing normalization, not a new one. Repeating N15's
unscaled map would define a different retained-field representation and
different numerical mass parameters. It cannot be used to infer a gap
for the physical map without the displayed conversion.

## 6. An exact thermal flat-field test of the mass calendar

There is an actual compact thermal background on which all calculations
below are exact rational scalar identities. Set all spatial links to I.
Set temporal links to I except on the temporal seam, where every link is
i sigma_3. Every plaquette equals I. The seam-decorated adjoint transport
there is

\[
(-1)\operatorname{Ad}(i\sigma_3)
=(-1)\operatorname{diag}(-1,-1,1)
=\operatorname{diag}(1,1,-1).
\]

The first two color directions therefore have covariantly constant
thermal sections. All four spinor components are allowed. The nontrivial
temporal holonomy is retained; this is not a replacement of thermal
boundary conditions by periodic boundary conditions.

For these sections, every path transport sends its endpoint value to
the root value. Consequently Q psi=9 psi_c, Q^T psi_c=psi/9,
QQ^T=I and the polar correction equals Q. This remains true at every
ratio-three level using the ordered coarse transports of the same fixed
fine background.

If D_r has scalar value m_r on these sections and its fluctuation inverse
exists, (16) gives

\[
m_{r+1}=3-\frac3{1+m_r}
=\frac{3m_r}{1+m_r}.                                       \tag{17}
\]

Induction gives, whenever the preceding steps exist,

\[
m_r=\frac{2\,3^r m_0}{2+(3^r-1)m_0}.                       \tag{18}
\]

Indeed substituting (18) in (17) yields numerator 6*3^r*m_0
and denominator
2+(3^r-1)m_0+2*3^r*m_0=2+(3^(r+1)-1)m_0.

Choose m_0=-1/121. Its bare fine operator satisfies

\[
\operatorname{Re}L_{\rm op}
\ge\left(\frac1{54}-\frac1{121}\right)I
=\frac{67}{6534}I>0.
\]

Nevertheless its constant-sector physical values are

\[
-\frac1{121},\quad-\frac1{40},\quad-\frac1{13},
\quad-\frac14,\quad-1.                                    \tag{19}
\]

If the first four full Schur steps exist, the fifth fluctuation
D_4+Q_4^TQ_4 has a zero mode. If an earlier full Schur inverse fails,
the asserted all-step admission has already failed. Thus a fixed
negative bare interval allowed by the one-step gap does not by itself
admit arbitrarily many physical substeps. This test is on an actual
flat compact Wilson background with the original thermal prescription.
It does not refute a correctly tuned critical trajectory.

On this sector, positivity of all j fluctuation denominators on the
branch connected to m_0=0 is exactly

\[
m_0>-\frac2{3^j-1}\quad(m_0<0).                            \tag{20}
\]

More quantitatively, a required margin 1+m_r>=gamma, with 0<gamma<1,
is equivalent on that branch to

\[
m_0\ge
-\frac{2(1-\gamma)}
       {3^r(3-\gamma)-(1-\gamma)}.                         \tag{21}
\]

An attainable finite-calendar condition is obtained by fixing 0<rho<1
and requiring every |m_r|<=rho for 0<=r<=j. The free constant-mode
condition is exactly the following interval for the bare value:

\[
\boxed{\ 
-\frac{2\rho}{(2+\rho)3^j-\rho}
\ \le m_0\le\
\frac{2\rho}{(2-\rho)3^j+\rho}.
\ }                                                       \tag{22}
\]

To check (22), solve (18) at r=j for m_j=-rho and m_j=rho.
For 0<m_r<1, (17) is larger than m_r. For -1<m_r<0,
its magnitude is larger. Thus the terminal bounds enforce all earlier
bounds; monotonicity of (17) on (-1,infinity) gives the converse.
The physical mass condition and its backward adjustment are essential
parts of the induction, even on this exactly solvable background.

## 7. The sufficient uniform invariant for an effective input

A gap assumption alone is not a locality theorem. For an effective D_r
one must also bound its hopping/interaction kernel. A precise sufficient
invariant is the following, on the same admitted mass domain:

1. Re(D_r+Q_r^TQ_r)>=gamma I, with one positive gamma independent of r.
2. For some alpha_0>0, both the row and column sums of
   exp(alpha_0 d(x,y)) times the operator norms of D_r(x,y) are at most J,
   with one finite positive J independent of r and volume.
3. Q_r connects points only inside the next centered cell.

Here d is the current lattice graph distance, and J is the displayed
weighted kernel budget, not a bound on an unspecified continuum limit.
The block multiplier in section 3 changes by at most d(x,y) between
fine sites x,y. For 0<=alpha<=alpha_0, convexity gives

\[
|e^{\alpha(f(x)-f(y))}-1|
\le e^{\alpha d(x,y)}-1
\le\frac{\alpha}{\alpha_0}
       (e^{\alpha_0d(x,y)}-1).
\]

The row/column Schur bound therefore gives

\[
\|e^{\alpha f}D_re^{-\alpha f}-D_r\|
\le\frac{\alpha}{\alpha_0}J.
\]

Set alpha=alpha_0 min(1,gamma/(2J)); then the resolvent argument gives

\[
\|1_A(D_r+Q_r^TQ_r)^{-1}1_B\|
\le\frac2\gamma e^{-\alpha\operatorname{dist}(A,B)}.         \tag{23}
\]

This proves decay uniform in all substeps for every family actually
satisfying these three inequalities. A reference family with
Re(D_(0,1),r+Q_r^TQ_r)>=gamma_0, a perturbation of operator norm at most
rho+epsilon, and gamma_0>rho+epsilon has
gamma=gamma_0-rho-epsilon. The full perturbation must also pay the same
weighted kernel budget J. This is the precise W4/W5 input that must be
preserved; its preservation is not asserted by (23).

The present packet proves that input for one actual bare step, including
its complex chart. It does not prove a complete all-scale interacting
reference family, the tuned mass trajectory, or preservation of the
whole Grassmann/source activity norm. Those remain the exact missing
suppliers for W2 and C15/C17.
