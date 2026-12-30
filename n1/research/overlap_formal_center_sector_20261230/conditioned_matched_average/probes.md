# How the matched law changes with history length

Use CF = conditioned_first_defect at
`c58ea1dab5f8e20f96645ed08d7d4223796eb34f`, matching (T1)–(T5)
and probes (H1). Keep the full top laws $P_{\mathcal I},P_{\mathcal A}$,
fixed events, extra kernels and hard determinant at the physical
height $t$. Keep the same rank functions for every history length.
Write $X,Y$ for independent top fields before matching. The pure
corrected gauge law $G$ gives independent uniform rank bins on
the chosen $d=V/8$ links by the separated conditional Haar construction
of CF/probes. No such independence under either top law is assumed.
Use the second moment input with its fixed-side hypotheses
$$
  G w_T^2\le e^{CVs_*},\qquad w_T=dP_T/dG,\qquad
  s_*=(1+\log\beta)^{33}\beta^{-3/2}.
$$

## Distribution and normalization

Let $K$ count the matching bins among all $d$ links,
$z_i=q\mathbf1_{H_i(X)=H_i(Y)}-1$, $D=qK/d-1$ and
$\alpha=C_0 q s_* /(1+\log q)$ for sufficiently large $C_0$.
Here $a,b$ are the growth exponents of (T1), $a+b<1/2$ and
$\alpha=o(1)$. Write $E_m$ for expectation in $\Omega_m/P(m)$.
Conditional on the fields the design samples the $K$ matches
uniformly without replacement. The normalized field density
relative to the independent top pair is $W_m/P(m)$ where
$$
 W_m=q^m\binom Km/\binom dm,\qquad P(m)=E W_m .
$$
For all integer lengths from zero to $m_n+2$,
$$
 e^{-C m s_*}\le P(m)\le e^{C m\alpha},\qquad
     \Pr_m(|D|>2\alpha)\le e^{-cN}.                               \tag{P1}
$$
The lower estimate is independent of $q$. Every node is defined.

**Distinct labels.** At $1\le j\le N$ uniform distinct labels,
the absolute value of the mean of the product of their $z_i$ is at most
$\alpha^j$, averaging both labels and fields. To gain the log
in $\alpha$, on one uniform $q$-point space for $1<p\le2$
take $h\ge0$, $E h=1$. Then
$$
 \|h\|_p^2-1\ge (p-1)E[h\log h]
        \ge c(p-1)(1+\log q)\operatorname{Var}(h)/q .
$$
Use $u^{p-1}\ge1+(p-1)\log u$ and $2/p\ge1$. Next $h\le q$ and
$\phi(u)=u\log u-u+1\ge c(1+\log q)(u-1)^2/q$ on $[0,q]$.
Use compactness through $e^2$ with the limiting ratio at one,
then $\phi(u)\ge u\log u/2$ and decreasing $(\log u)/u$ above.
Thus $h\mapsto E h+\sqrt\theta(h-E h)$ contracts $L^p$ into $L^2$
for $\theta=c(p-1)(1+\log q)/q$ with small $c$, by homogeneity
and positivity. Tensorize by Minkowski as in CF/probes (H6).
On the product bins this multiplies Walsh level $j$, counting
nonconstant links, by $\theta^{j/2}$.

The density of each top law on all bins has $L^p$ norm at most
$e^{Cj}$ for $p=1+j/(d s_*)$ by conditional contraction and
interpolation. Sum squared coefficients at level $j$ and divide
by $\binom dj\ge(d/j)^j$. For a uniform $j$-subset the expected
sum of squares over characters nonzero on every chosen label
is thus at most $\theta^{-j}(j/d)^j e^{Cj}\le\alpha^j$.
Cauchy between laws proves the assertion since $z_i$ sums the
products of identical nonzero characters.

**Repetitions.** Expand $E D^N$ using $N$ independent uniform
labels ($N$ even). Given the equality pattern the distinct labels
are uniform without replacement. Multiplicity $r\ge2$ gives
$z_i^r=A_r z_i+B_r$ with both coefficients bounded by $2q^{r-1}$
by evaluating at $-1,q-1$. Expand and use the distinct-label
estimate. Each singleton costs $\alpha$ and each multiplicity
$r\ge2$ costs at most $4q^{r-1}\le\alpha^r(Cq/\alpha^2)^{r-1}$.
The chance of $j$ repeats is at most $(N^2/d)^j$ by a union bound
on repeat positions and successive conditioning. Thus
$$
 E D^N\le\alpha^N\sum_{j=0}^{N-1}(CN^2 q/(d\alpha^2))^j
       \le 2\alpha^N
$$
since $q/\alpha^2$ is polylogarithmic. Markov gives exponential
concentration before matching. This proves $P(m)>0$ since $K$
exceeds every required length on the good event.

## Change of measure by one further match

Put $R_m=q(K-m)/(d-m)$ and $\ell_m=P(m+1)/P(m)=E_m R_m$.
On the matched support $K\ge m$ the next density relative to
the current law on fields is $R_m/\ell_m$, possibly zero.
Since $R_{m+1}=((d-m)R_m-q)/(d-m-1)$,
$$
 \ell_{m+1}-\ell_m=
 \frac{(d-m)\operatorname{Var}_m R_m}{(d-m-1)\ell_m}
     -\frac{q-\ell_m}{d-m-1}.                                     \tag{P2}
$$
To bound $\ell_0$ from below let $u,v$ be the two one-label
marginal densities relative to uniform, for a fixed label.
Pointwise
$(u-1)(v-1)\ge-C[\phi(u)+\phi(v)]$ by the compact quadratic
estimate through $e^2$ and $\phi(u)\ge u$ above $e^2$ when
$0\le v\le1$, and symmetrically. The sum of marginal relative
entropies within each law is at most the relative entropy on
all bins by the product reference and the chain rule. This in
turn is bounded by $\log G w_T^2=O(d s_*)$ by data processing
and Jensen. Since $\ell_0$ averages the uniform integral of
$uv$ over labels, $\ell_0\ge1-C s_*$. Now (P2) gives
$\ell_m\ge1-C s_*-C m q/d\ge1-C' s_*$ throughout.

Multiplication proves the lower bound in (P1). The upper bound
follows by expanding $W_m$ as the design average of the product
of $1+z_i$, with each support size $j$ costing at most
$\binom mj\alpha^j$. The tail in (P1) now follows by
$W_m/P(m)\le q^m e^{C m s_*}=e^{o(N)}$.
The same arguments hold through $m_n+4$. On the good event
$|R_m-1|\le2\alpha+O(m q/d)$, and $R_m\le q$ on the support.
Thus uniformly through $m_n+1$, $|\ell_m-1|\le C\alpha$ and
$\operatorname{Var}_m R_m\le C\alpha^2$. More strongly,
summing (P2) gives
$$
       \sum_{m=0}^{m_n}\operatorname{Var}_m R_m\le C\alpha .       \tag{P3}
$$
This uses $m_n q/d=o(\alpha)$ and does not accumulate a separate
$O(\alpha^2)$ bound at every step.

## The part of the matched score controlled by this change

Use $f=f_s$ of CF (T2) with $s=1,2$ independent copies of
the pair as there. More generally take any fixed design-independent
test of those fields with finite bounded AC norm in $x$ at each
cutoff. Write $E_m^{(s)}$ for the expectation on the independent
copies, $F_m=E_m^{(s)}f$, and
$$
 h(K_1,\ldots,K_s)=E_0^{(s)}[f\mid K_1,\ldots,K_s],\quad
 B_m^2=E_m^{(s)}\|h-F_m\|_{\rm AC}^2,\quad
 L_m=\ell_m^{-s}\prod_{i=1}^s R_m(K_i) .
$$
The same $h$ applies at every length because the tilt depends
only on the counts. All fluctuations at fixed counts
cancel exactly from
$$
   F_{m+1}-F_m=E_m^{(s)}[(L_m-1)(h-F_m)].                        \tag{P4}
$$
The squared norm of the scalar score $L_m-1$ in probability
$L^2$ equals $(1+\operatorname{Var}_m R_m/\ell_m^2)^s-1$.
Cauchy, (P3) and the individual variance bound therefore give,
for $m_0\le M\le m_n$ and $r=M-m_0$,
$$
 \|F_M-F_{m_0}\|_{\rm AC}
 \le C\min(\sqrt\alpha,\sqrt r\,\alpha)
             \left(\sum_{m=m_0}^{M-1}B_m^2\right)^{1/2}.           \tag{P5}
$$

For $M=m_j$, $m_0=m_*$, $r=m_* j^2$. Even if $B_m$ is large,
split $h-F_m=A_m+T_m$ radially in the AC norm at radius $\beta^c$,
so $\|T_m\|=(\|h-F_m\|-\beta^c)_+$. No new tilt is used.
By the same proof, for any $0\le c<3/4-(a+b)/2$ and
$1/4+(a+b)/2+c<\theta<1$,
$$
 \left\|F_{m_j}-F_{m_0}
       -\sum_{m=m_0}^{m_j-1} E_m^{(s)}[(L_m-1)T_m]\right\|_{\rm AC}
 \le C\sqrt{m_*\alpha}\,j\,\beta^c=O((1+j)^\theta).              \tag{P6}
$$
Indeed $n=O(\beta/\log\beta)$ and the strict exponent gap absorbs
$(1+\log\beta)^{33/2}$. Replacing $T_m$ in this formula by a
bound on its second moment is optional. A sufficient hypothesis
for full (T4) would be $F_{m_0}=O_{\rm AC}(1)$ and
$\sum_{m=m_0}^{m_j-1}B_m^2\le C m_* j^2\beta^{2c}$ for all
$j\ge1$. This allows fluctuations of arbitrary size within
a given match count. One can replace $B_m$ by the norm of the
part aligned with $L_m-1$, namely the AC norm of the expectation
in (P4) divided by the scalar score's probability $L^2$ norm,
taking zero for a constant score.

If only a bounded **absolute weighted sum** in CF (T2) is needed,
the part from $A_m$ has total cost $o(1)$ even for
$0\le c<1-a-b$. In fact the second branch of (P5) applied to
that part costs $C m_* j^2\alpha\beta^c$ at node $j$.
Use the CF bound $|\lambda_j|\le C j^{-2}e^{-j^2/(2n)}$ for
$j\ge1$. By (P1) and $n m_*\alpha=o(1)$ the weights with
$P(m_j)^s$ still retain $e^{-j^2/(4n)}$. Summation therefore
costs $O(m_* \alpha\beta^c\sqrt n)=o(1)$.

## A sharper test on count differences

For the same $f_s$, introduce a second independent sample from
the current $s$-copy law. Use primes on its scores and set
$\Delta=\sum_i|D_i-D_i'|$ on the two count vectors. Symmetrizing
(P4) gives
$$
 F_{m+1}-F_m=\tfrac12 E[(L_m-L'_m)(h-h')].
$$
Split $h-h'=A+T$ radially in AC norm at $\beta^c\Delta$ with
$c\ge0$. This single split is identical for all lengths.
On the event $|D_i|,|D_i'|\le2\alpha$ for every copy one has
$|L_m-L'_m|\le C\Delta$ by the product difference formula
since each $R_m$ is affine in $D$ with slope $d/(d-m)$.
Moreover $E\Delta^2\le C\operatorname{Var}_m R_m$ by independence.
On its complement use (P1), $|L_m|\le Cq^s$ and
$\Delta\le s q$. Consequently the cost of $A$ in each step
is at most $C\beta^c\operatorname{Var}_m R_m+O(e^{-c' N})$.
Summing gives the unconditional bound
$$
 \left\|F_{m_j}-F_{m_0}
    -\tfrac12\sum_{m=m_0}^{m_j-1}E[(L_m-L'_m)T]\right\|_{\rm AC}
 \le C\beta^c\alpha\min(1,m_*j^2\alpha)\quad(j\ge1).              \tag{P7}
$$
Here each expectation uses the matched samples at its own length.
For any
$$
 c<9/4-a/2-3b/2
$$
this is $O(j^\theta)$ with some $0\le\theta<1$. Indeed
$\min(1,u)\le u^{\theta/2}$ and one may take
$c<3/2-b+(3/2-a-b)\theta/2$. For the absolute weighted sum
as above the same part costs $O(\beta^c\alpha^2 m_*\sqrt n)=o(1)$
whenever $c<5/2-a-2b$.

Thus a falsifiable sufficient estimate for (T4), in addition
to the bounded baseline, is
$\|h-h'\|_{\rm AC}\le\beta^c\Delta$ on the above good counts
of positive probability with $c<9/4-a/2-3b/2$. The exceptional
terms cost exponentially little since $\|f_s\|_{\rm AC}\le C V^2$.
One may instead test just the signed large-slope residual of
(P7). These tests do not assume any symmetry of the laws under
arbitrary label permutations. All estimates concern expectations
over designs. Neither the baseline nor the remaining correlations
at large centered fluctuations or large slopes are controlled here.
