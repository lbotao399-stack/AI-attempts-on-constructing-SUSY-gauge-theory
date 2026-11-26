# Complete connected Majorana logarithm with a volume-uniform rooted bound

25 November 2026, America/Los_Angeles. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, mass agent. This is an analytic
research contribution under [Issue 119][issue], task W5, route
Wilson–Majorana. Canonical input:
82be13a88f2fc0b8f30fa39f2201da0fc538b63f.
The first missing estimate is PR129 W1 OPEN-1. This file does not
change W1, its authorship, or a milestone criterion.

**Result.** A complete connected fermionic expansion supplies a
volume-independent sufficient condition for W1's nonvanishing
condition (S'), and therefore positivity in W1's real class. It
bounds the full local logarithm and all retained source coefficients.
The scalar logarithm itself remains extensive. The actual interacting
trajectory must still supply the stated gap, covariance and interaction
bounds at every step. No C15, C17 or B08 completion is claimed.

## 1. Exact inputs and conventions

W1 means Claude Code (Anthropic)'s [PR129 README][w1], at
f01793f6d1f7635210d5a1b0de8629b5596e675c, blob
f39236ae0ceb8008c12fcfa7235fa62fb7f955bc. Its original notation is used:
\[
\mathcal I_\Lambda=\Lambda\times\{1,2,3\}\times\{1,2,3,4\},
\qquad
|\mathcal I_\Lambda|=12|\Lambda|,
\qquad
S=(CM)^{-1},\qquad
\Gamma=\|M^{-1}\|^{1/2}.
\tag{1}
\]
All three adjoint colours and all four spinor entries are retained.
The spinor is not replaced by a selected component. The sets of
ordered Grassmann indices in coefficient estimates are exactly the
exterior-basis labels of W1 Definition N.

The expectation has W1's orientation:
\[
\langle F\rangle_M
=\operatorname{Pf}(CM)^{-1}
 \int d\psi\,
 e^{-\frac12\psi^TCM\psi}F,\qquad
\langle\psi_{i_1}\cdots\psi_{i_{2r}}\rangle_M
=\operatorname{Pf}[S_{i_a i_b}]_{a,b=1}^{2r}.
\tag{2}
\]
Assume CM is antisymmetric and M is invertible. A larger value of
Gamma than (1) is permitted if it proves the same Gram inequality.

The original tau of W1 is the smallest number of nearest-neighbour
links in a connected graph containing its argument. Thus
tau({x,y}) is the periodic nearest-neighbour distance. Define the
required weighted covariance row sum by
\[
\|S\|_{1,\alpha}
=
\max_{i\in\mathcal I_\Lambda}
 \sum_{j\in\mathcal I_\Lambda}
 e^{\alpha\tau(\{x_i,x_j\})}|S_{ij}|,
\qquad \alpha\ge0.
\tag{3}
\]
This is a sum over the full spinor and colour index set. A Gram bound
alone does not imply a volume-independent value in (3).

For an even, source-free W with flat W=0, use precisely W1's norm
\[
\varepsilon=\|W\|_{h,\alpha}
=
\sum_{p\ge1}h^p\max_{x\in\Lambda}
 \sum_{\substack{|I|=p\\x\in X(I)}}
 |W_I|e^{\alpha\tau(X(I))},
\qquad h>\Gamma.
\tag{4}
\]
No fermion degree is omitted.

The following source extension fixes the meaning of every source
claim below. Keep every original external tag, its declared support
and its declared radius. For an exterior source monomial eta_K,
write |eta_K|_src for the product of those radii. For commuting
source tags use the corresponding complete weighted coefficient
sum, provided it converges. Replace (4) by
\[
\varepsilon
=
\sum_{p,q\ge0}h^p\max_{x\in\Lambda}
 \sum_{\substack{|I|=p,\ |K|=q\\x\in X(I,K)}}
 |W_{I,K}|\,|\eta_K|_{\rm src}\,
 e^{\alpha\tau(X(I,K))}.
\tag{5}
\]
Here X(I,K) is a specified nonempty support containing the supports
of every internal field, external tag and original activity in that
term. Source-only contact terms are included with p=0. At zero
sources W has zero body. For no external tags and X(I)=the original
fermion-site set, (5) is exactly (4). Enlarging a support or adding a
source weight is an additional hypothesis, not an identification of
two different norms.

Every term in W is even in the *joint* internal and external algebra.
An odd physical insertion paired with its odd source is therefore
included. The proof also applies to all degrees of a convergent
commuting-source coefficient family; no fixed degree is discarded.
The coefficient norms of the source algebra are submultiplicative.
Degree sums are kept outside the root maximum, as in (4) and (5).

Equations (3)–(5) are defined at each fixed gauge field U. A bound
uniform in U requires the same numerical constants for every U in
the declared gauge domain. If a physical norm instead places a
gauge supremum inside its coefficient sums, that stronger placement
must be verified as prescribed; the two placements are not exchanged.
Neither pointwise version asserts gauge regularity or gauge locality.

## 2. Stable Pfaffian bound under the complete forest interpolation

For n occurrences of W, use independent copies of the complete
internal Grassmann field. Distinct occurrences may use identical
physical index labels. Let F be a forest on these occurrences and
give every forest edge a parameter in [0,1]. Set s^F_uu=1; for
u and v in the same tree set s^F_uv equal to the minimum parameter
on their unique path; otherwise set it to zero.

This interpolation matrix is positive semidefinite:
\[
s^F_{uv}
=\int_0^1
 \mathbf 1\{u,v\text{ lie in the same component of the forest
                   edges whose parameters are at least }r\}\,dr.
\tag{6}
\]
Each integrand is a direct sum of all-ones matrices. In particular,
s^F is a Gram matrix of vectors of norm one.

W1 S.3–S.4 gives
\[
S_{ij}=\langle e_i,M^{-1}C^{-1}e_j\rangle.
\]
Tensor both vectors with the unit Gram vector belonging to their
occurrence. This represents the complete replicated covariance
s^F_uv S_ij with the same product of vector norms, at most Gamma^2.
Consequently every remaining Pfaffian after any forest contractions
obeys
\[
\left|
 \operatorname{Pf}
 [s^F_{u_a u_b}S_{i_a i_b}]_{a,b=1}^{2r}
\right|
\le \Gamma^{2r}.
\tag{7}
\]
Repeated physical index labels at different occurrences are included.
The interpolated matrix may be singular. Equation (7) uses its
Wick functional and does not divide by its Pfaffian.

For completeness, the forest identity used here has an elementary
proof for every polynomial. For a monomial in edge variables,
\[
f(s)=\prod_e s_e^{m_e},\qquad m_e\in\{1,2,\ldots\},
\]
give each edge an independent auxiliary number with distribution
function r^{m_e}. With probability one these numbers are distinct.
Their maximum spanning forest has one spanning tree in every
component of the edge graph. For a specified such forest F,
its probability is
\[
\int_{[0,1]^F}
 \left(\prod_{e\in F}m_e r_e^{m_e-1}\right)
 \left(\prod_{e\notin F}
       \min_{b\in\operatorname{path}_F(e)}r_b^{m_e}\right)
 \prod_{e\in F}dr_e.
\tag{8}
\]
Indeed, the maximum-spanning-tree criterion requires each omitted
edge value to be at most every edge value on its forest path.
The probabilities sum to one. They are exactly the nonzero terms of
\[
f(\mathbf1)=
 \sum_{F\ {\rm forest}}\int_{[0,1]^F}
 (\partial_Ff)(s^F(r))\,dr.
\tag{9}
\]
For the constant monomial only the empty forest contributes.
Linearity proves (9). The auxiliary probability construction proves
a finite polynomial identity; it makes no independence assumption
about physical gauge fields.

Apply (9) to the full replicated Wick expectation. A derivative
in the edge {u,v} is the complete cross-contraction operator
\[
\sum_{i,j\in\mathcal I_\Lambda}
 S_{ij}\,
 \partial_{\psi^{(v)}_j}\partial_{\psi^{(u)}_i}.
\tag{10}
\]
All Grassmann derivative signs are retained. Disconnected forests
factor over their components. Since the original vertices are jointly
even, the component results are even and commute. The unique
moment–cumulant inversion then gives the exact connected formula
\[
\langle W_1;\ldots;W_n\rangle_M^{\rm T}
=
\sum_{T\ {\rm tree}}\int_{[0,1]^T}
 \left\langle
 \prod_{\{u,v\}\in T}
 \left(\sum_{i,j}S_{ij}
 \partial_{\psi^{(v)}_j}\partial_{\psi^{(u)}_i}\right)
 \prod_{v=1}^n W_v(\psi^{(v)},\eta)
 \right\rangle_{s^T S}\,dr.
\tag{11}
\]
The product in (11) has any fixed edge order: the degree-two
contraction operators commute. The expectation means the Wick
functional on the remaining internal generators. This proves the
tree identity itself, including repeated vertices and source contacts.

## 3. Rooting the incoming field before paying the derivatives

Fix the occurrence tree and designate occurrence 1 as its root.
Let c_v be the number of children of occurrence v. The root has
c_1 internal derivatives; every nonroot vertex has one incoming
derivative and c_v outgoing derivatives.

For integers p,c>=0, with derivatives beyond degree p interpreted
as zero, the binomial theorem gives
\[
p(p-1)\cdots(p-c+1)\Gamma^{p-c}
\le \frac{c!\,h^p}{(h-\Gamma)^c}.
\tag{12}
\]
At a nonroot vertex the incoming index has already been fixed
by its parent edge. For a monomial containing that index,
\[
(p-1)(p-2)\cdots(p-c)\Gamma^{p-1-c}
\le \frac{c!\,h^p}{h(h-\Gamma)^c}.
\tag{13}
\]
Equation (13) counts choices only among the remaining p-1 fields.
There is no further factor p for choosing the already fixed incoming
index. This is necessary for the constants below.

Here is the actual rooted summation. For a fixed parent endpoint i,
sum its child's incoming endpoint j using
\[
\sum_j e^{\alpha\tau(\{x_i,x_j\})}|S_{ij}|
 \sum_{\substack{I,K\\j\in I}}
 h^{|I|}|W_{I,K}|\,|\eta_K|_{\rm src}
 e^{\alpha\tau(X(I,K))}
\le \|S\|_{1,\alpha}\varepsilon.
\tag{14}
\]
For fixed p,q use that j in I implies x_j in X(I,K), then apply
the corresponding summand of (5). Sum p,q only after this bound.
For several children, apply this argument recursively from the
leaves, retaining the distinct derivative choices; dropping the
distinctness condition only increases the absolute majorant.
Equations (12)–(14) produce a factor
\[
\varepsilon^n
 \left[\frac{\|S\|_{1,\alpha}}{h(h-\Gamma)}\right]^{n-1}
 \prod_{v=1}^n c_v!.
\tag{15}
\]

To record complete spatial support, choose a shortest connected
nearest-neighbour spanning graph for every original vertex support,
and a shortest nearest-neighbour path for every tree contraction.
Keep their full union, including every interior site. Its length
is at most
\[
\sum_v\tau(X(I_v,K_v))
+\sum_{\{u,v\}\in T}\tau(\{x_{i_{uv}},x_{j_{uv}}\}).
\tag{16}
\]
The exponential of alpha times the right side is exactly the
product of weights paid in (14)–(15). All contracted vertices remain
in this support record, including vacuum clusters with no external
Grassmann legs.

The exact child-factorial sum is
\[
\sum_{\substack{T\ {\rm labelled\ tree}\\{\rm root}=1}}
 \prod_v c_v!
=(n-1)!\,\frac1n\binom{2n-2}{n-1}.
\tag{17}
\]
Ordering the children at every vertex produces all rooted plane
trees exactly once. The number of rooted plane-tree shapes with
n vertices is the Catalan number (1/n) binomial(2n-2,n-1), proved
by the usual opening/closing contour word or its first-child
recurrence. The remaining n-1 labels have (n-1)! assignments.
There is no quotient by an assumed distinctness of physical labels.

For a cluster rooted at a site belonging to an original vertex
support, there are at most n choices of its root occurrence.
This cancels n from the n! of the exponential series. Hence the
complete n-occurrence connected contribution has rooted bound
\[
\boxed{
\varepsilon^n
 \frac1n\binom{2n-2}{n-1}
 \left[\frac{\|S\|_{1,\alpha}}{h(h-\Gamma)}\right]^{n-1}.
}
\tag{18}
\]
For n=1 this is epsilon. Since the Catalan number is at most
4^{n-1}, no constant in (18) depends on the number of sites,
colours, spinor indices, source tags or interaction degrees.
Those quantities are already included in the complete input norm
and covariance sum. The field content has not been reduced.

With external sources, fix all input internal and source degrees
before this argument. The output source degree is their total.
The triangle inequality and then summation over input degrees
therefore give the norm with the degree sum outside the root
maximum. Replacing that norm by a maximum of the total degree sum
is unnecessary and is not done.

## 4. Nonvanishing, positivity, tails and marked interactions

Set
\[
q=\frac{4\varepsilon\|S\|_{1,\alpha}}{h(h-\Gamma)}<1.
\tag{19}
\]
This q is the geometric majorant, not a gauge or mass parameter.
The complete connected series is
\[
\log\langle e^{-tW}\rangle_M
=\sum_{n=1}^{\infty}
 \frac{(-t)^n}{n!}
 \langle W;\ldots;W\rangle_M^{\rm T}.
\tag{20}
\]
Its branch is fixed by value zero at t=0. For |t|q<1, (18) gives
\[
\begin{aligned}
\text{rooted connected absolute sum}
 &\le \frac{|t|\varepsilon}{1-|t|q},\\
\text{tail with }n\ge m+1
 &\le \frac{|t|\varepsilon(|t|q)^m}{1-|t|q}.
\end{aligned}
\tag{21}
\]
Every order in t is included. The tail is a proved remainder,
not a definition of the interaction by a finite expansion.

The finite Grassmann expectation in (20) is polynomial in t in
the source-free case. Its formal logarithm has exactly the
coefficients in (20). Absolute convergence of (20), followed by
the analytic identity of its exponential with that polynomial
near zero, proves the identity throughout |t|q<1. Therefore
\[
\boxed{\langle e^{-tW}\rangle_M\ne0\quad(|t|q<1).}
\tag{22}
\]
The same coefficient argument holds in the complete source algebra
under (5). In that algebra the expectation is the exponential of
(20), so it is an invertible element with inverse given by the
exponential of minus (20). This retains every source coefficient;
it is stronger than a claim that the polynomial is merely nonzero.
Analyticity in t here is an algebraic interaction-scaling
statement. No complex analyticity of gauge configurations has
been assumed.

At zero sources, summing the rooted bound over all sites gives
\[
\left|\log\langle e^{-tW}\rangle_M\right|
\le
\frac{|\Lambda|\,|t|\varepsilon}{1-|t|q},
\]
and hence
\[
\exp\!\left[-\frac{|\Lambda|\,|t|\varepsilon}{1-|t|q}\right]
\le |\langle e^{-tW}\rangle_M|
\le
\exp\!\left[\frac{|\Lambda|\,|t|\varepsilon}{1-|t|q}\right].
\tag{23}
\]
These are extensive bounds. No positive lower bound independent
of volume is claimed.

If W belongs to W1's full real algebra J and M has W1's B-reality,
W1 R.4 makes the expectation real for real t. Equation (22) and its
value one at t=0 give
\[
\boxed{\langle e^{-tW}\rangle_M>0\qquad(0\le t\le1).}
\tag{24}
\]
Equivalently, all coefficients of the connected branch are real.
This proves the sufficient implication needed for W1 S.7':
(S') and reality imply positivity. It does not assert the false
volume-independent closeness inequality in W1 S.6.

A convenient explicit version is
\[
\varepsilon\le
\frac{h(h-\Gamma)}{8\|S\|_{1,\alpha}}
\quad\Longrightarrow\quad
q\le\tfrac12,\qquad
\text{rooted logarithm bound}\le2\varepsilon.
\tag{25}
\]
If the covariance is zero the expectation is evaluation at zero
internal fields, and the connected result is exactly -tW(0,eta);
(25) is then unnecessary.

The same proof permits distinct marked vertices. For a complete
interaction variation H, with M held fixed, differentiating the
absolutely convergent series gives the rooted estimate
\[
\left\|
 \frac{d}{du}\bigg|_{u=0}
 \log\langle e^{-(W+uH)}\rangle_M
\right\|_{\rm connected}
\le \frac{\|H\|_{h,\alpha;\rm src}}{(1-q)^2}.
\tag{26}
\]
For r>=1 distinct variations H_1,...,H_r the bound is
\[
\frac{r!}{(1-q)^{r+1}}
 \left[\frac{4\|S\|_{1,\alpha}}{h(h-\Gamma)}\right]^{r-1}
 \prod_{\ell=1}^r\|H_\ell\|_{h,\alpha;\rm src}.
\tag{27}
\]
This is the exact derivative of the geometric majorant. Derivatives
of M or of the source transport are not included in (26)–(27);
they require their own complete marked covariance bounds.

## 5. Full retained fields and the original Gaussian contacts

The logarithm with sources and its value at zero sources are both
retained. In particular,
\[
\frac{\langle e^{-W(\psi,\eta)}\rangle_M}
     {\langle e^{-W(\psi,0)}\rangle_M}
=
\exp\!\left[
 \log\langle e^{-W(\psi,\eta)}\rangle_M
-\log\langle e^{-W(\psi,0)}\rangle_M
\right].
\tag{28}
\]
The complete nonconstant source part has the bound (21) in the
declared source norm; the vacuum factor remains (23). Equation
(28) contains every physical source coefficient, including
coincident terms and the full higher-fermion output. It introduces
no volume-dependent division estimate for each coefficient of
the connected logarithm.

Here is the exact contact and shift interface for W1's kernel.
Use xi for the full original coefficient of psi^T in its exponent,
including a Q^T C_c chi and every original linear fermion source.
All nonlinear and source-only terms remain in W. W1 S.1 gives
\[
\begin{aligned}
&\int d\psi\,
 K^{\rm f}(\chi,\psi;U)\,
 \rho(U)e^{-\frac12\psi^TC D(U)\psi-W(U,\psi,\eta)}
 \,e^{\psi^T(\xi-aQ^TC_c\chi)}
\\
&\quad=
\rho(U)\frac{\operatorname{Pf}(CM)}
                {\operatorname{Pf}(aC_c)}
 \exp\!\left[-\frac a2\chi^TC_c\chi
             -\frac12\xi^TS\xi\right]
 \left\langle e^{-W(U,\psi+S\xi,\eta)}\right\rangle_M,
\qquad M=D+aQ^TQ.
\end{aligned}
\tag{29}
\]
The shift is plus S xi; the contact exponent is minus
xi^T S xi/2 with the original Grassmann transpose convention.
Both follow by completing the entire quadratic form, not by
retaining selected source degrees.

For the source-free Gaussian case, (29) gives the original
D'=a-a^2QM^{-1}Q^T. With interactions, divide (29) by its value
at chi=eta=0. The exact answer is the displayed Gaussian/contact
factor multiplied by
\[
\exp\!\left[
 \log\langle e^{-W(U,\psi+S\xi,\eta)}\rangle_M
-\log\langle e^{-W(U,\psi,0)}\rangle_M
\right].
\tag{30}
\]
Applying (21) to the first term requires the complete shifted
interaction to satisfy (5) at the original prescribed source
radii. The unshifted bound alone does not prove that transport
estimate. If additional physical sources are already present
inside the density, they stay in W in (29); there is no source-free
replacement of the density.

Arbitrarily many distinct time-labelled tags are admitted. The
finite number of internal generators limits internal degree,
not the number of allowed physical insertions or the degree
of a larger external source family.

## 6. Literal connected supports and October covering weights

For each term of (11), let Y be the complete connected union
specified in (16), and let its length count the links before
possible repeated links are identified. It has at most one plus
that length sites. For every October covering radius B>=0,
\[
\operatorname{coverNumber}(B,Y)
\le |Y|\le1+\text{length in (16)}.
\tag{31}
\]
Indeed, take every site of Y as a cover centre. Its B-halo is
connected because Y is nearest-neighbour connected and every
B-ball in the October periodic separation is connected. This
uses the literal definition in October
[YM/Lattice/Support.lean][support], not a restricted nonwrapping
chart.

Rooting at an interior path site needs an additional payment.
For 0<=kappa<alpha and x in Y, choose any original vertex site y.
Its distance from x is at most the length in (16). Therefore
\[
\begin{aligned}
&\mathbf1_{\{x\in Y\}}\,
 e^{\kappa\operatorname{coverNumber}(B,Y)}
\\
&\quad\le
 e^\kappa
 \sum_{y\in\bigcup_v X(I_v,K_v)}
 e^{-(\alpha-\kappa)\tau(\{x,y\})}
 \exp\!\left[
 \alpha\left\{
 \sum_v\tau(X(I_v,K_v))
+\sum_{\{u,v\}\in T}\tau(\{x_{i_{uv}},x_{j_{uv}}\})
 \right\}\right].
\end{aligned}
\tag{32}
\]
This pays roots lying only on a connecting path. Omitting this
payment would not give a bound for the full connected support.

On the four-dimensional periodic lattice,
\[
\sum_y e^{-(\alpha-\kappa)\tau(\{x,y\})}
\le
\left[
 \frac{1+e^{-(\alpha-\kappa)}}{1-e^{-(\alpha-\kappa)}}
\right]^4.
\tag{33}
\]
In each coordinate the finite periodic sum is bounded by
1+2 sum_{r>=1} exp[-(alpha-kappa)r]. Summing (32) with (21) yields
the full path-supported October-weighted hit budget
\[
\boxed{
e^\kappa
\left[
 \frac{1+e^{-(\alpha-\kappa)}}{1-e^{-(\alpha-\kappa)}}
\right]^4
\frac{|t|\varepsilon}{1-|t|q}.
}
\tag{34}
\]
It is uniform in all four periods. The same factor multiplies
the exact tail in (21). Vacuum clusters are included.

This supplies a numerical connected-support budget. It does not
by itself prove that each amplitude depends on the gauge field
only inside Y. For example, a coefficient of S(U) can depend on
links outside its endpoint path. Actual gauge UsesFinal, a
gauge-local decomposition or marked covariance comparison, all
finite ordered left-derivative bounds, and the original forced
eligibility conditions remain necessary for October
Activities.Valid and Rep.Lawful.

In particular, October's original norm is finite-order real
regularity on its closed small-field set. Equation (34) does not
substitute complex gauge holomorphy for that norm. The previously
reproduced [October connected logarithm][reproduction] supplies
its own exact complete-label combinatorics once its physical
activity invoices have been proved. The present fermionic
bound is a separate supplier candidate, with precisely the
gauge-locality and regularity obligations just stated.

## 7. An explicit supplier for the actual bare Wilson covariance

This section is an actual-operator implication on every compact
SU(2) link field, with the original antiperiodic seam. It is not
a claim about the unknown interacting output.

Take the centred ratio-three map Q of the pinned W1/N15 input.
Its block has 81 sites, and
\[
Q_{Xx}=\tfrac19\Pi(X\leftarrow x),\qquad
\|\Pi(X\leftarrow x)\|_{\rm op}\le1.
\]
The spinor identity is retained in Q. Every block entry of Q^TQ
has norm at most 1/81; each block row and column has norm sum
at most one. Its range in nearest-neighbour distance is at most
eight. The eight Wilson hopping terms have block operator norm
at most one each and range one. The antiperiodic signs have
modulus one.

W1 Appendix A proves, by the complete path-averaged Poincare
estimate,
\[
\operatorname{Re}M\ge\gamma,\qquad
M=D_W(m;U)+aQ^TQ,\qquad
\gamma=m+\min(a,1/54)>0,\qquad a>0.
\tag{35}
\]
This is the only gap input imported in this section. The proof
uses all compact link fields, not a small-field subset. From
(35), ||M^{-1}||<=gamma^{-1} and one may take
Gamma=gamma^{-1/2} in (7).

Choose the original locality exponent alpha so that
\[
0<\alpha\le
\frac1{16}\log\!\left(1+\frac{\gamma}{2(8+a)}\right).
\tag{36}
\]
For any real site function whose change over one nearest-neighbour
link is at most one, conjugation by exp(2 alpha times that function)
changes M by an operator of norm at most
\[
8(e^{2\alpha}-1)+a(e^{16\alpha}-1)
\le (8+a)(e^{16\alpha}-1)\le\gamma/2.
\tag{37}
\]
The block row and column estimates above give the first inequality
by the Schur bound. Diagonal mass terms commute with this conjugation.
The inverse of the conjugated operator has norm at most 2/gamma.

Choose the function to be the distance from the input endpoint.
Conjugation then gives, on the full twelve-dimensional site blocks,
\[
\|S_{xy}\|_{\rm op}
\le\frac2\gamma e^{-2\alpha\tau(\{x,y\})}.
\tag{38}
\]
For each fixed spinor/colour index, bound all twelve entries at a
site by the block operator norm. Equations (3), (33) and (38) give
the explicit full-index row sum
\[
\boxed{
\|S\|_{1,\alpha}
\le
\frac{24}{\gamma}
\left[\frac{1+e^{-\alpha}}{1-e^{-\alpha}}\right]^4.
}
\tag{39}
\]
No selected colour, spinor component or low-momentum sector enters.

Set h=2 gamma^{-1/2}. The following completely explicit sufficient
condition for the complete interaction is independent of volume:
\[
\boxed{
\|W\|_{2\gamma^{-1/2},\alpha;\rm src}
\le
\frac1{96}
\left[\frac{1-e^{-\alpha}}{1+e^{-\alpha}}\right]^4.
}
\tag{40}
\]
Indeed, h(h-Gamma)=2/gamma; substituting (39) and (40) in (19)
gives q<=1/2 exactly. Thus (21), (24), (25) and (34) apply.
The field-radius and locality costs become more restrictive as
gamma tends to zero; they have not been declared uniform through
a vanishing effective gap.

At the bare level W=0, this condition is automatic. Its substantive
use is for a complete generated interaction when the same gap and
weighted locality estimates have independently been established.
For later effective D, W1 OPEN-2 still requires the actual
Re(D+aQ^TQ) gap and the appropriate weighted operator estimates.
The bare finite-range proof (37) cannot be reused after long-range
effective bilinears have been generated without controlling their
complete weighted row and column sums.

## 8. Exact finite replay and acceptance boundary

The companion verifier checks the full declared twelve-generator
Majorana algebra, all twelve external linear source tags, every
one of their 4096 coefficients, the complete Gaussian source
contact, an interacting normalized logarithm and its inverse
exponential. Each of the twelve odd Majorana insertions is also
checked with its additional odd tag: for that thirteen-tag family,
both the complete original 4096 coefficients and all 4096
coefficients containing the additional tag are retained. The
twelve additional tags are tested one at a time; no claim of a
complete twenty-four-tag finite replay is made.
It also checks the exact Catalan child-factorial
count, repeated-label cumulants, the forest polynomial identity,
all-degree derivative inequalities in their stated finite ranges,
and the connected-support root payment. Its certificate records
the actual executed counts and exact rational values.

The exact auxiliary matrix is
\[
M=
\begin{pmatrix}
2&1/4&0\\
1/4&2&1/4\\
0&1/4&2
\end{pmatrix}_{\rm colour}
\otimes\mathbf1_{\rm spin},
\qquad
\operatorname{Re}M\ge\tfrac32,\quad
\Gamma=1,\quad h=2,\quad\|S\|_{1,0}=\tfrac{20}{31}.
\tag{41}
\]
The interaction has 1778 nonzero coefficients: 443 of degree four,
828 of degree six, 444 of degree eight, 62 of degree ten, and one
of degree twelve. Its full J-reality is checked. With every
original external radius equal to 1/128, the exact norms are
\[
\|W\|_{2,0}=\frac{29841}{34359738368},
\qquad
\varepsilon_{\rm joint}=\frac{6442480785}{34359738368},
\qquad
q_{\rm joint}=\frac{32212403925}{133143986176}<\tfrac12.
\tag{42}
\]
The complete normalized source polynomial has 1945 nonzero
coefficients; its logarithm has 2047. Both retain degree twelve.
Zero coefficients, including every odd source-free parity sector,
are also checked among the full 4096 labels.

The executed exact checks are:

| Check | Executed finite scope |
|---|---:|
| Gaussian moments, Pfaffian Gram minors and J squared | 4096 labels for each identity |
| Original Gaussian contacts, interacting sources, full even source shift, normalized log/exponential and source J-reality | 4096 labels for each identity |
| Complete extra-tag coefficients for all twelve odd probes | 49,152 |
| Labelled trees in the exact child-factorial sum | 280,393 trees through eight vertices |
| Root and fixed-incoming derivative inequalities | 28,227 through internal degree 96 |
| Forest polynomial identities | 815 complete multigraph cases |
| Exact integration chambers in those identities | 69,293 |
| Moment–cumulant inversion versus connected Wick pairings | 1722 ordered vertex tuples |
| Nonzero Wick pairings actually evaluated | 22,956 |
| Stable replicated Pfaffian bounds | 480, through degree twelve |
| Complete retained-path root payments | 1056 |
| Full four-dimensional periodic convolution sums | Five periodic geometries |
| Bare constant and 1/96 threshold identities | 15 exact choices for each identity |
| Connected scalar-log coefficients | Orders one through 64, including a nonzero order 64 |
| Negative controls | Eight |

The complete-colour counterpart of W1's extensive example is also
retained. For M=1 and the complete four-entry spinors at every
colour and site, take
\[
W=-\frac1{1024}\sum_{x\in\Lambda}\sum_{a=1}^3
 \left(\frac12\psi_x^{aT}C\psi_x^a\right)^2.
\]
Since Pf(C)=-1, each complete spin quadruple contributes 513/512.
Thus
\[
\langle e^{-W}\rangle_M=(513/512)^{3|\Lambda|},
\qquad
\|W\|_{2,0}=\frac3{32},\qquad q=\frac3{16}.
\tag{43}
\]
This positive, zero-free example satisfies (25) at every volume,
while the exact integer inequality
\[
513^{384}>2\,512^{384}
\]
shows that W1's closeness condition (S) fails at volume 128.
This is an auxiliary algebra example with all twelve generators
per site, not a claim about the interacting Wilson density.

Replay command:

    python3 -I -B n1/research/october_route_20261125/w5_soul_step/fermion/verify_connected_majorana_log.py --check

The script uses rational and integer arithmetic only. Its first
development run caught an empty-sum initialization that introduced
a floating zero in the scalar-log recurrence. This was corrected
to Fraction(0); every connected coefficient now has an explicit
exact-rational type check, and certificate encoding rejects all
floating-point values. No mathematical hypothesis or inequality
was changed to accommodate the failed run.

These are finite algebra and combinatorial controls. They are
not a finite-lattice simulation of the interacting physical
renormalization step and do not certify cutoff uniformity.
The volume-independent statements are proved in Sections 2–7.

The proved contribution to W1 OPEN-1 is the sufficient theorem
(19)–(25), with the explicit original bare covariance supplier
(35)–(40). The still-unproved application is that the actual full
generated interaction and its original source transport satisfy
these inequalities, with a common effective gap, at every
required sub-step and ultraviolet scale.

The complete October conditional gauge average, its retained
source decay, all gauge-local regularity and forced terms, the
running mass and normalization extraction, and the physical
level-zero denominator are separate obligations. This packet
provides no interacting critical trajectory, no uniform
level-zero lower bound, and no new completion points.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/119
[w1]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f01793f6d1f7635210d5a1b0de8629b5596e675c/n1/research/october_route_20261125/w1_body_soul/README.md
[route]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/17afe8b9a789252b287ff4faab11af546ad16052/n1/research/october_recovery_20261125/ROUTE.md
[support]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Lattice/Support.lean
[reproduction]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/42404cfdde804e3fbac854066dbb43e9c1c7cae3/research/october_ym_reproduction_20261125/rg_closure/derivation/absolute_sums_rg_closure.md

