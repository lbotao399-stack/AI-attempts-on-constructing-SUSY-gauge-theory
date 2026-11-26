# Fixed spatial rate for every number of marks in the actual replica graph

25 November 2026, America/Los_Angeles. Author: GPT-6 Astra Pro,
fixed-rate research agent.
Human operator: Li Botao. Task: B08 / Issue 149. Status: new first-block
supplier; **not a proof of B08 and not a cumulant theorem**.

## 1. Exact inputs and the claim

The inputs are the complete first-block compact law and its exact
two-replica construction at commit
`dd8b8f0bfa02826bef7d94f874f9f5609e1be24b`:

| Input | Path under `n1/research/stage40_followup_20261124/` | Git blob |
|---|---|---|
| Exact replica extension and simultaneous occurrence bound | `quartic/replica_swap_percolation.md` | `c9db9cd7a42cb2d58c61f27532d07cdc54209645` |
| Actual law and finite-range whitening | `quartic/finite_range_whitening_and_actual_law.md` | `6acfb3b93f7eb81027cc1a3a44627203b7ce51e5` |
| Complete compact logarithm atoms | `compact/global_compact_inverse_logarithm.md` | `26922ad399eb3af3e6b6218646b56d5688234a32` |

The source paths are recorded verbatim in the source manifest accompanying
the previous B08 packet. The calculations below use the inputs' constants
`a,s,J,B,t_0,A,B_T,B_H,B_R,q,epsilon_N,rho,R_0,kappa` without replacing
the underlying measure, kernel, mass interval, or source family. In
particular, `R_0=20`, `0<q<1`, and

\[
 \kappa=\min\{\eta/8,a/16\}>0,
 \qquad b(R)=4(2\lceil R\rceil+3)^4,
 \qquad \epsilon_N=B_T(N+2)^4q^{(N+1)/2}.
 \tag{1}
\]

The only new scalar parameter, \(\vartheta_N\), is the weight assigned to
the number of vertices in a dominating random component. It is an
auxiliary estimate, not a field, source, coupling, or change to the action.
All original spinor sources and forest Haar variables remain as in the
inputs.

This is the original forest and normalized 81-path first-block law. It
is not identified with the centered October block used in the separate
gauge-alignment calculation.

After choosing one fixed integer `N` below, the result is

\[
 \boxed{
 \mathbb E\exp\!\left[
    \vartheta_N\#\{j:i\leftrightarrow j
                 \text{ in the connected geometric cover}\}\right]
       \le e^{2\vartheta_N}.}
 \tag{2}
\]

The cover contains every actual open two-replica component. It is made of
connected sets in the fine link graph. Consequently, for every integer
`n >= 1`, every fine-link root `i_1`, and the actual replica connection event,

\[
\boxed{
\begin{aligned}
&\sum_{i_2,\ldots,i_n}
 \exp\!\left[\frac{\vartheta_N}{4}
       \min_T\sum_{\{r,s\}\in T}
                     \operatorname{dist}(i_r,i_s)\right]
 \mathbb P(i_1\leftrightarrow\cdots\leftrightarrow i_n)\\
&\hspace{12mm}\le
 e^{3\vartheta_N/2}(n-1)!
                    \left(\frac2{\vartheta_N}\right)^{n-1}.
\end{aligned}}
\tag{3}
\]

Here `T` runs over the labeled spanning trees on the `n` occurrences.
Repeated sites are allowed, and their mutual distances are zero. The
summation can be over the original integrated sites; the proof bounds the
larger sum over all geometric fine-link vertices. For `n=1` the left side
is one, and the displayed bound remains valid. The exponent
`vartheta_N/4` is strictly positive and independent of `n`, volume, mass
in the input interval, and coarse field in the input family.

Equation (3) is a statement about connected indicators in the actual
two-replica extension. It is **not** an identification of normalized source
cumulants with those indicators.

## 2. A component-size estimate from simultaneous occurrence probabilities

Consider any finite vertex set and any finite family of labeled supports
of size at least two. Different labels with the same support remain
different. Suppose every specified family of distinct active labels has
probability at most the product of the corresponding nonnegative
weights `w_X`:

\[
 \mathbb P(X\text{ active for every }X\in\mathcal A)
          \le\prod_{X\in\mathcal A}w_X.
 \tag{4}
\]

The labels need not be independent. If, for a positive real number
`vartheta`,

\[
 \sup_i\sum_{X\ni i}w_Xe^{2\vartheta|X|}\le\vartheta,
 \tag{5}
\]

then

\[
 \mathbb E e^{\vartheta\#\{j:i\leftrightarrow j\}}
                  \le e^{2\vartheta}.
 \tag{6}
\]

**Proof.** In each realization, explore the component of `i` using a
fixed total ordering of the labels and vertices. Retain an active support
when it meets the discovered set and adds at least one undiscovered
vertex. Continue until no such support remains. The retained labels are
distinct, their union with the root is the whole component, and they
form a connected family. The empty retained family represents an isolated
root.

Partition the realizations by the retained family. For each family its
probability is at most the probability that all its labels are active;
(4) bounds that probability by the product of its weights. Thus the
expectation in (6) is bounded by the sum of these products times
`exp(vartheta * cardinality of the union)`, over connected retained
families.

Encode a retained family by a rooted incidence tree. Attach each retained
support to a previously discovered vertex in its intersection with the
discovered set. Attach one child occurrence for every other vertex of
that support. When a vertex has already occurred, the extra occurrence
is retained as a leaf; all later descendants use its first occurrence.
This is a finite tree, including when the original supports overlap in
several vertices. Its support labels recover the retained family, so the
encoding is injective. Its number of vertex occurrences is at least the
cardinality of the union.

At one vertex, the outgoing support labels in such a tree are distinct.
Sum instead over all ordered lists of outgoing labels, divide a list of
length `k` by `k!`, and allow repeated labels. Every tree with distinct
outgoing labels still occurs with its full weight: the `k!` orderings
cancel that denominator. The additional trees have nonnegative weights.
Only this enlarged positive tree sum permits repeated labels; the
probability estimate (4) was used solely for the original distinct
labels.

For a finite height bound, induction proves that the total weight of
these rooted trees is at most `exp(2 vartheta)`. The isolated root has
weight `exp(vartheta)`. If every child subtree has weight at most
`exp(2 vartheta)`, the sum at a root of type `i` is at most

\[
\begin{aligned}
 e^\vartheta
 \sum_{k=0}^{\infty}\frac1{k!}
 \left(\sum_{X\ni i}
             w_Xe^{2\vartheta(|X|-1)}\right)^k
 &=e^\vartheta
   \exp\!\left(\sum_{X\ni i}
             w_Xe^{2\vartheta(|X|-1)}\right)\\
 &\le e^{2\vartheta}.
\end{aligned}
\tag{7}
\]

Increasing the height bound includes every finite encoded tree and
proves (6). This proof uses no conditional domination assertion. For a
countable label family, first retain finitely many labels. The component
cardinalities increase under exhaustion; monotone convergence proves the
same statement when (5) is uniform. This also covers coincident support
labels. Singletons can be omitted because they do not enlarge a
component. This proves (6).

## 3. Connected geometric covers of the actual supports

Use the fine link graph from the whitening input, with unit graph edges.
For geometric purposes its vertices include all fine links. A forest link
appearing as a geometric vertex introduces no new integration variable
and does not alter a forest Haar integral.

For a short interaction with at least two original transformed sites,
choose the first site in a fixed ordering as its anchor. Replace its
support **only in the dominating graph** by the radius-`D_N` link ball
about that anchor. The original support is contained in this ball. The
ball is connected and has at most `b(D_N)` vertices. A singleton factor
has exactly zero opening probability under site exchange and requires
no such cover.

If the original short support contains a bad site `i`, its anchor is
within distance `D_N` of `i`, and its entire cover is contained in the
radius-`2 D_N` ball about `i`. We therefore use this larger connected
ball for a bad-site label.

For a long Pfaffian atom on a connected fine vertex support `Y`, take
the union of radius-`R_N+2` link balls about the four positively oriented
links starting at every vertex of `Y`. This contains the entire
transformed dependence, is connected, and has cardinality at most
`4 b_N |Y|`. At a fixed geometric link root, the possible fine vertices
of `Y` that can account for inclusion in this cover lie in a vertex
ball with at most `b_N` vertices. These are the same conservative cover
counts used in the input proof.

Retain the exact independent uniforms of the replica construction.
An open short support either has a bad site, or its uniform is at most
`q_X=min(1,4v_X)`. The actual open graph is consequently contained in
the union of the following connected covers:

* the radius-`2 D_N` ball at every site bad in either replica;
* the anchored ball for every short label whose uniform is at most `q_X`;
* the connected long cover for every long label whose uniform is at most
  `q_X`.

The original hard compact-domain factors are among these short factors.
Their value is never removed or changed. On a bad support the first
item covers an opening probability equal to one. On an all-good support
the original good-support estimate applies.

For distinct bad centers and distinct uniform labels, their simultaneous
probability is bounded exactly by

\[
 (2p)^{\text{number of bad centers}}
                     \prod_{X\text{ a uniform label}}q_X,
 \qquad p=B e^{-t_0r_N^2/A^2}.
 \tag{8}
\]

Thus (4) holds for the connected cover, with weight `2p` for a bad ball
and `q_X` for a uniform label. It is not necessary for the bad sites to
be independent or conditionally rare.

## 4. Noncircular auxiliary choices

For each positive integer `N`, define in the following order

\[
\begin{aligned}
 R_N&=NR_0,\qquad b_N=b(R_N+2),\\
 \vartheta_N&=\min\left\{1,\frac{a}{32b_N}\right\},\\
 L_N&=\max\left\{
  1,
  \left\lceil\frac2a
       \log\!\left(\frac{1024Jb_N^2e^{2\kappa(R_N+2)}}a\right)
                                                    \right\rceil,
  \left\lceil\frac4{3a}
       \log\!\left(\frac{64b_NJ}{\vartheta_N}\right)
                                                    \right\rceil
                              \right\},\\
 L_N^{\rm short}&=\max\{162,L_N\},\\
 D_N&=2R_N+2L_N^{\rm short}+R_0+4,\qquad n_N=b(2D_N),\\
 r_N^2&=1+\frac{A^2}{t_0}
  \left[\log\!\left(\frac{128B n_N^2}{\vartheta_N}\right)
           +4\kappa D_N+2\vartheta_N n_N\right].
\end{aligned}
\tag{9}
\]

The previously used symbols `L_N,D_N,n_N,r_N` here denote stronger
auxiliary choices for the same exact construction. No compact field
configuration or Pfaffian atom is discarded at `L_N`: the cutoff only
selects which of two estimates pays for an atom.

Take the least positive integer satisfying

\[
 \boxed{
 B_R\epsilon_N\le\frac12,
 \qquad
 8n_N e^{2\vartheta_N n_N}r_N^2B_HB_T\epsilon_N
                          \le\frac{\vartheta_N}{16}.}
\tag{10}
\]

This integer exists. To check the dependence, the definitions give the
following exact limits:

\[
\begin{aligned}
 \lim_{N\to\infty}\frac{b_N}{N^4}&=64R_0^4,\\
 \lim_{N\to\infty}N^4\vartheta_N&=\frac{a}{2048R_0^4},\\
 \lim_{N\to\infty}\frac{L_N}{N}&=\frac{4\kappa R_0}{a},\\
 \lim_{N\to\infty}\frac{D_N}{N}
             &=R_0\left(2+\frac{8\kappa}{a}\right),\\
 \lim_{N\to\infty}\frac{n_N}{N^4}
             &=1024R_0^4\left(2+\frac{8\kappa}{a}\right)^4,\\
 \lim_{N\to\infty}\vartheta_N n_N
             &=\frac a2\left(2+\frac{8\kappa}{a}\right)^4,\\
 \lim_{N\to\infty}\frac{r_N^2}{N}
             &=\frac{4\kappa A^2R_0}{t_0}
                            \left(2+\frac{8\kappa}{a}\right).
\end{aligned}
\tag{11}
\]

The ceiling changes the quotient by `N` by at most `1/N`. Logarithms of
`b_N`, `n_N`, and `1/vartheta_N` divided by `N` tend to zero. In
particular,

\[
\begin{aligned}
&\lim_{N\to\infty}
 \frac{8n_N e^{2\vartheta_N n_N}r_N^2B_HB_T\epsilon_N}
 {\vartheta_N N^{13}q^{(N+1)/2}}\\
&\quad=
 \frac{2^{26}\kappa A^2B_HB_T^2R_0^9}{a t_0}
 \left(2+\frac{8\kappa}{a}\right)^5
 \exp\!\left[a\left(2+\frac{8\kappa}{a}\right)^4\right].
\end{aligned}
\tag{12}
\]

This is finite, and `N^13 q^((N+1)/2)` tends to zero. The two left
sides of (10), with the second divided by `vartheta_N`, therefore tend
to zero. All choices in (9)--(10) precede the coupling choice and are
independent of volume and the individual coarse field.

For this one `N`, retain the exact change `u=v+g T_N phi` and put

\[
\begin{aligned}
 C_G&=7000+2\rho^{-3},\\
 F_N&=16b_N^2L_N^{\rm short}e^{\kappa D_N},\\
 G_N&=C_GB_T^3r_N^3+16B_Tr_N+(B_Tr_N/s)J.
\end{aligned}
\tag{13}
\]

Inside the entire original positive curvature/coupling rectangle,
including `g^2 A_2 <= c`, restrict the coupling by

\[
 \boxed{0<g\le\min\left\{
 \frac{\rho}{B_Tr_N},\quad
 \frac{s}{2B_Tr_N},\quad
 \frac{\vartheta_N}
  {16n_Ne^{2\vartheta_Nn_N}F_NG_N}
                                \right\}.}
\tag{14}
\]

Every denominator is finite and positive. Hence (14) leaves a strictly
positive interval. It does not depend on source degree.

## 5. Paying all four types of cover

For bad balls, at most `n_N` labeled balls contain a given root, each
has at most `n_N` vertices, and (9) gives

\[
\begin{aligned}
 \sup_i\sum_{\substack{\text{bad-ball labels}\\X\ni i}}
                 w_Xe^{2\vartheta_N|X|}
 &\le2p n_Ne^{2\vartheta_Nn_N}\\
 &=\frac{\vartheta_N}{64n_N}
                  e^{-t_0/A^2-4\kappa D_N}
 \le\frac{\vartheta_N}{64}.
\end{aligned}
\tag{15}
\]

For long supports, `|X| <= 4 b_N |Y|` and
`8 vartheta_N b_N <= a/4`. The complete compact atom bound gives

\[
\begin{aligned}
 \sup_i\sum_{\substack{\text{long covers}\\X\ni i}}
                 q_Xe^{2\vartheta_N|X|}
 &\le4b_NJ e^{-3aL_N/4}
 \le\frac{\vartheta_N}{16}.
\end{aligned}
\tag{16}
\]

All field values, including every hybrid outside the small chart, enter
this estimate; the underlying exponentiated real link is compact.

For short independent covers, an anchor of a cover containing `i` lies
within distance `D_N` of `i`. There are at most `b(D_N) <= n_N` choices.
Every original nonsingleton support anchored at a vertex is included in
the original rooted support sum there. The existing short-interaction
and quadratic bounds therefore imply respectively

\[
\begin{aligned}
 \sup_i\sum_{\substack{\text{short nonquadratic covers}\\X\ni i}}
                 q_Xe^{2\vartheta_N|X|}
 &\le n_N e^{2\vartheta_Nn_N} F_NG_Ng
 \le\frac{\vartheta_N}{16},\\
 \sup_i\sum_{\substack{\text{quadratic covers}\\X\ni i}}
                 q_Xe^{2\vartheta_N|X|}
 &\le8n_N e^{2\vartheta_Nn_N}r_N^2B_HB_T\epsilon_N
 \le\frac{\vartheta_N}{16}.
\end{aligned}
\tag{17}
\]

In applying the original rooted estimates, dropping the factors
`(|X|-1) exp(kappa diam X)` decreases each term because only original
nonsingleton supports occur. The exact linear factors and diagonal
single-site factors stay in the law and contribute no openings.

Adding (15)--(17) gives the single, degree-independent criterion

\[
 \boxed{
 \sup_i\sum_{\substack{X\ni i\\|X|\ge2}}
                w_Xe^{2\vartheta_N|X|}
       \le\frac{13\vartheta_N}{64}<\vartheta_N.}
\tag{18}
\]

Equations (4)--(7) now prove (2). The original pair estimate also remains
available with its original `kappa`: the first ceiling in (9) pays its
long-support bound, (10) and (14) strengthen its quadratic and short
bounds, and (9) strengthens its bad-ball tail bound. Thus
`S_kappa <= 1/4` for the original replica domination as before.

## 6. Fixed-rate all-mark summation

For a finite connected geometric cover component with `s` vertices,
choose an ordinary graph spanning tree. It has `s-1` unit edges. Doubling
its edges gives a closed walk of length `2(s-1)`. Shortcutting that walk
through any specified list of marked vertices and discarding one edge
gives a labeled spanning tree whose total graph-distance length is at
most `2(s-1)`. Repeated marks are joined by zero-length edges. Therefore

\[
 \min_T\sum_{\{r,s\}\in T}\operatorname{dist}(i_r,i_s)
                            \le2(s-1).
\tag{19}
\]

This factor two is necessary in general: three leaves of a unit star
have minimum spanning tree length four, whereas their connected cover
has three edges. A diameter bound alone would not supply (19) with a
degree-independent rate.

Within one realization, the sum in (3), with the cover connection event,
is at most

\[
\begin{aligned}
 s^{n-1}e^{\vartheta_N(s-1)/2}
 &\le(n-1)!\left(\frac2{\vartheta_N}\right)^{n-1}
              e^{\vartheta_Ns-\vartheta_N/2}.
\end{aligned}
\tag{20}
\]

The inequality follows from the single `(n-1)`st nonnegative term of
the exponential series for `exp(vartheta_N s/2)`. Taking expectation
and applying (2) proves (3). The same proof also gives

\[
\begin{aligned}
 &\mathbb P(i_1\leftrightarrow\cdots\leftrightarrow i_n)
  \le e^{\vartheta_N}
       \exp\!\left[-\frac{\vartheta_N}{2}
           \min_T\sum_{\{r,s\}\in T}
                         \operatorname{dist}(i_r,i_s)\right],\\
 &\mathbb E\left[\left(\#\{j:i\leftrightarrow j
                      \text{ in the cover}\}\right)^n\right]
       \le n!\,\vartheta_N^{-n}e^{2\vartheta_N}.
\end{aligned}
\tag{21}
\]

All statements concern the full normalized first-block law. The bad
sector is paid by its actual simultaneous tails, not removed.

## 7. What remains open

The preceding B08 packet bounded actual fixed-degree connected kernels
through a longest-edge cut and lost a factor `n-1` in the spatial
exponent. Equation (3) proves that a fixed positive spatial exponent
for every number of marks is available at the level of the **actual
two-replica geometric connectivity**, on one positive common domain.

The missing inference is not a geometric estimate. Conditional on
unordered site pairs, open supports, and orientations modulo component
exchange, the exact construction supplies independent fair component
exchanges. It does not make the unordered data independent between
components. Consequently, averaging a conditional connected expression
does not in general give the connected expression of the averaged law.
An all-order source-cumulant or source-logarithm identity that pays these
remaining correlations is still required.

Directly replacing two replicas by `n` replicas does not close this gap
with the preceding constants. For a factor `b_X=exp(-Phi_X)` and
`|Phi_X| <= v_X`, independent permutations of the replicas at every site
give only

\[
 \mathbb P(X\text{ open}\mid n\text{ replicas})
                   \le1-e^{-2nv_X}\le2nv_X.
\tag{22}
\]

The linear dependence on `n` is attained in the exponent. On a binary
two-site support, take `b_X=exp(v_X phi_1 phi_2)` and even `n`, with half
the replicas `(1,1)` and half `(-1,-1)`. The initial product is
`exp(n v_X)`; permuting the second-site values makes every replica
oppositely aligned and gives `exp(-n v_X)`. Thus the exact opening
probability is `1-exp(-2 n v_X)`. A site bad in one of `n` replicas also
costs `n p` in the simultaneous union bound. The two-replica criterion
(18) therefore cannot be asserted uniformly for this direct
many-replica construction.

No all-degree source norm, trajectory propagation, extracted mass
trajectory, scalar-normalization identity with the physical retained
integral, or full rough coarse-field remainder has been established by
(2)--(22). There is no score change and no claim that B08 is closed.

## 8. Verification scope

`verify_actual_cluster_cardinality.py` uses exact rational arithmetic for
finite labeled hypergraphs, including overlapping supports, cycles,
parallel labels, and dependent active sets obeying (4). It checks the
finite component exponential bound through a rational sufficient
condition, checks the geometric factor two and all-mark counting, and
checks the sharp many-replica opening example. The analytic proof of
(9)--(18) is not replaced by that finite verifier. In particular, the
verifier does not purport to evaluate the astronomical input whitening
constants or to establish a later-block spectral gap.
