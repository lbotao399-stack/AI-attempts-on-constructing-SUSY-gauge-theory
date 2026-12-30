# What may be conditioned on before matching individual ranks

This compares the actual rank histograms with the pure-gauge
histograms **after** other links have been observed. It controls
part of the covariance in a matched average. In the opposite
direction there is a common empirical-count event of polynomial
probability where conditioning all links except the matched links
is badly biased. This obstruction is at the level of the exterior
law. The first spectral deficit averaged against that law is a
separate question.

Use CF = conditioned_first_defect at
$c58ea1dab5f8e20f96645ed08d7d4223796eb34f$. Take CF/README
and CF/matching (T1)–(T4) including their assumptions. In a fixed
flux label put $G=\mu_B/G_B$, $P_T=P_t^T$, $T=\mathcal I,\mathcal A$.
These are the two separately normalized, fixed-event, single-height
laws with the full hard factor. The signs of the four AP seams,
the opposite Weyl heights including all accidental kernels and
the original one-Majorana normalization are as in CF.
The only density estimate used here is CF/probes (H1),
$$
 G[w_T^2]\le e^{C D},\quad w_T=dP_T/dG,\quad D=V s_*,
 \qquad s_*=(1+\log\beta)^{33}\beta^{-3/2},\qquad
 \beta\asymp\log N,\quad V=N^4.
$$
This input includes the lower integral on the actual event, in
particular the retained protected tube. All results below also
hold after restricting either $P_T$ to a further event of probability
at least $N^{-C'}$ and renormalizing. This changes the second
moment bound by at most $N^{2C'}$, absorbed by its exponent.
The events must be fixed independently of the design. No such
further restriction is needed for the upper bounds.

Let $d=V/8$ and use the CF/probes parallel link class with prescribed
transverse parities. Use fixed per-link incident corrected plaquette
trace ranks under the conditional pure gauge law, recorded in $q$
dyadic bins as in CF/raw, with $q$ and lengths as in CF (T1).
The raw label at each link depends only on that link and the
links outside the class. Indeed no face uses two class members,
and the face factors use only the corrected plaquettes. Under $G$
the labels are independent uniform given all links outside the
class. This statement uses the conditional cumulative ranks of
the continuous traces. It would generally fail for equal-width
bins of the untransformed traces.

## 1. A conditional bound including earlier matched observations

Reserve a set $R$ of $r_0$ class links, and let $Z$ include all
links off $R$. Here $r_0$ counts unrevealed links and is unrelated
to $r=h+2$. One may coarsen $Z$ arbitrarily. The reserve may
be fixed in advance. For the original uniform designs one can
first sample an ordered prefix of $m_0$ distinct labels, impose
the ordinary equality of their raw readings and then, independently
of fields given this prefix design, choose a uniform reserve among
the unused labels. Include the prefix readings in $Z$. With a
uniform ordered suffix of $l$ labels from $R$, the combined design
has exactly the original uniform distribution prior to matching.
Use $m_0+l\le m_n$ of (T1), $r_0\ge 2 m_n$, allowing $m_0=0$.
At fixed prefix design use the **same** reserve for both fields.

For a single sector at fixed design so far, write $Q_T=P_T(\cdot\mid Z)$
and $G_Z=G(\cdot\mid Z)$. For every fixed $A>0$, except on a
$P_T$-probability $\le e^{-A D}$ set of histories,
$$
  Q_T\ll G_Z,\qquad
  G_Z[(dQ_T/dG_Z)^2]\le e^{C_A D}.                              \tag{B1}
$$
Indeed $p=G_Z[w_T]$ and $b=G_Z[w_T^2]$ satisfy
$P_T\{p<e^{-aD}\}\le e^{-aD}$ and
$P_T\{b>e^{aD}\}\le e^{(C-a/2)D}$ by Markov under $G$ and
Cauchy with $w_T$. Take $a$ large and use $b/p^2$.
This also proves (B1) for any fixed reserve and any coarsening
retaining the independence of future labels under $G_Z$.
Use separate $Z$ values and separate conditional laws on
the two sides. At fixed prefix and reserve designs, condition
also on equality of the prefix ranks. Given the two histories
that equality is known, and the two conditional fields are
independent under $Q_{\mathcal I}\otimes Q_{\mathcal A}$.
The histories themselves can have different distributions.
The cost of bad histories in the **design-averaged** measure,
after any or all matches and normalization, is still at most
$e^{-A D/2}$ eventually. Indeed the total matching multiplier
is at most $q^{m_n}=e^{o(D)}$, and a lower bound on the
design-averaged normalizer is given in §3.

For the suffix design $S$, write $H_S$ for its raw labels,
$U$ for the uniform law on $q^l$ strings, and
$p_T^S=dQ_T(H_S)/dU$. On every pair of good histories let
$$
 \alpha=C_A q D/r_0,\qquad \epsilon_l=(1+\alpha)^l-1 .
$$
With a sufficiently large constant the following hold,
$$
 \begin{aligned}
 E_S\|p_T^S-1\|_{L^2(U)}^2&\le\epsilon_l,\\
 E_S|\Gamma_S-1|&\le\epsilon_l,\qquad
       \Gamma_S=U[p_\mathcal I^S p_\mathcal A^S].
 \end{aligned}                                                     \tag{B2}
$$
In particular the conditional collision mass changes by at most
$\epsilon_l$ in design mean absolute error, an estimate on the
product of the two distortions. The bad histories just excluded
give no uniform estimate for a fixed prefix design of extremely
small conditional mass.

For fixed AC scores $F_T$, let $\bar F_T=Q_T F_T$,
$h_T=Q_T\|F_T-\bar F_T\|_{\rm AC}$ and
$F_T^S=E_{Q_T}[F_T\mid H_S]$ (zero where undefined).
Scores can depend on the given history but must be independent
of the future design, with $|F_T(0)|$ and the absolute derivative
bounded by a fixed polynomial in $N$ almost everywhere, as for
$U_1,U_2,U_1^2$ in CF. For any fixed $B>0$,
$$
 \begin{aligned}
 E_S\left\|U[p_\mathcal I^S p_\mathcal A^S
        (F_T^S-\bar F_T)]\right\|_{\rm AC}
       &\le \epsilon_l (h_T+N^{-B}),\\
 E_SU[p_\mathcal I^S p_\mathcal A^S
        \|F_T^S-\bar F_T\|_{\rm AC}]
       &\le\sqrt{\epsilon_l(1+\epsilon_l)}(h_T+N^{-B}).
 \end{aligned}                                                     \tag{B3}
$$
The first bound uses cancellation in readings before taking
absolute values, even at fixed suffix design. In particular
take $F_T=U_1$ in each sector and subtract. The matched integral
of $f_1$ in (T4), conditional on the two histories and averaged
over the suffix, differs from
$(E_S\Gamma_S)(\bar F_\mathcal I-\bar F_\mathcal A)$ by at most
$\epsilon_l(h_\mathcal I+h_\mathcal A+2N^{-B})$. If
$\epsilon_l<1/2$ one can divide by $E_S\Gamma_S$. These statements
keep the exact weight on histories and do not divide per reading.

### Proof of (B2) and (B3)

Work in $G_Z$ and put $w=dQ_T/dG_Z$. For a real scalar $f$ of
polynomial bound independent of $S$, define
$B_S=p_T^S E_{Q_T}[f\mid H_S]$. At support size $j\ge1$ the
Walsh coefficient for each choice of positions and nonzero
frequencies is $G_Z[w f\chi(H_S)]$. Apply the proof of CF/probes
(H6) with groups of size one, fixed nonzero frequencies and $r_0$
candidate labels. Since $j\le m_n\ll D$, set $\theta=j/D$.
The mean square over designs is bounded by
$$
   (2j/(r_0\theta))^j
   \|w f\|_{1+\theta,G_Z}^2
  \ \le\ (C_A D/r_0)^j(Q_T|f|+N^{-B-2})^2.
$$
For the second inequality interpolate between $L^1$ and $L^2$
with $L^2$ exponent $2\theta/(1+\theta)$. Increase the first
norm to $Q_T|f|+N^{-B-2}$, so the ratio of the second norm
to this number is at most $e^{C'_A D}$ by (B1) and the
polynomial bound. The interpolation thus costs $e^{O_A(j)}$.
This proof uses the level bound of (H6) itself, before its
averaging in $Z$. Summing $\binom lj(q-1)^j$ choices and using
Parseval gives
$$
 E_S\|B_S-Q_T f\|_{L^2(U)}^2
       \le\epsilon_l (Q_T|f|+N^{-B-2})^2 .
$$
For $f=1$ enlarge $C_A$ to absorb the harmless factor,
giving the first part of (B2). The second part follows by
subtracting one from both densities and Cauchy in $S,U$.

Use this same estimate for the initial value and derivatives
of $F_T-\bar F_T$, which have conditional mean zero. Their
weighted projections give the initial value and derivatives
of $p_T^S(F_T^S-\bar F_T)$. In the first line of (B3), subtract
one from the other density because these projections integrate
to zero at every design. Cauchy in $S,U$ with (B2) then costs
$\epsilon_l$ times the stated first moment after integration in
the AC variable. Without subtraction use $1+\epsilon_l$ for
the mean square of the other density and apply Cauchy to
the absolute integrand. This proves (B3), using Tonelli also
for signed integrals by polynomial boundedness.

### Size of the gain

Take the first node $l=m_*=\lceil\beta^a\rceil$, or this
many further links following an arbitrary matched prefix
within the size limit. For $0<\gamma<1/2-a-b$ reserve
$r_0\asymp d\beta^{-\gamma}$. Thus all but a vanishing
fraction of the links may be observed. Then
$\epsilon_l\le\beta^{a+b+\gamma-3/2+o(1)}=o(1/\beta)$.
The within-history change in the signed score costs $o(1)$
if $E(h_\mathcal I+h_\mathcal A)=O(\beta)$ under the normalized
prefix history law, by (B3). For a single further link the
corresponding exponent is $b+\gamma-3/2$.
These are conditional implications. No such fluctuation bound
is assumed for the spectral score. Even when the within-history
error is small the weighted difference of the two history
means still remains. In particular replacing their weight by
one in a growing score can lose absolute precision.
Applying the short increment estimate separately after long
prefixes does not give a constant independent of the number
of increments.

## 2. Why taking the reserve to be just the sampled mask fails

There is an explicit common empirical restriction of polynomial
probability under which revealing the entire exterior of the
sampled mask leads to almost mutually singular exterior laws
before and after imposing rank equality.

Use the first bit of the raw rank, $B_i=\mathbf1_{\{\text{rank}_i
\ge1/2\}}$, and set $K=\sum_{i=1}^d B_i$. Use here the original
top laws before any further restriction. For each $T$ choose the
least mode $k_T$ of $K$ under $P_T$, and let
$$
        E=\{K\in\{k_\mathcal I,k_\mathcal A\}\},\qquad
        \widetilde P_T=P_T(\,\cdot\mid E).
$$
This is a common measurable gauge-invariant event, independent
of the sampled design. Use the same two integers at all heights
if applying it as an additional fixed restriction. We use only
top-height probabilities. In particular we do not require
either restricted zero-height integral to be positive.
Both $P_T(E)\ge1/(d+1)$. The level choices are in the central
region $k_T=d/2+O(d\sqrt{s_*})$ by the concentration argument
in §3. Knowledge of these levels as inputs is unnecessary for
the existence statement.

For any $m_*\le m\le m_n$ let $S$ be the ordered uniform design.
Record $S$ and all links except the sampled links in each field.
Write $\mathscr H$ for this joint exterior. Let $\mathbb P$
be the law of $S$ and two independent fields with laws
$\widetilde P_\mathcal I,\widetilde P_\mathcal A$.
Define
$$
 \Gamma(\mathscr H)=
    \mathbb E_{\mathbb P}[q^m\mathbf1_{H_S(X)=H_S(Y)}
                                      \mid\mathscr H],\qquad
       \widetilde P(m)=\mathbb E_{\mathbb P}\Gamma .
$$
Under each $\widetilde P_T$ the conditional histogram of $H_S$
on a given exterior has total variation distance from uniform
at least $1-C/\sqrt m$ and chi-squared divergence at least
$c\sqrt m-1$, almost surely. Indeed the exterior determines
the sum of first bits outside the sampled mask, say $L_T$,
because no class face meets two class links. On the sampled
mask the sum therefore belongs to $\{k_\mathcal I-L_T,
k_\mathcal A-L_T\}$. Under uniform readings the two levels
together have probability $\le C/\sqrt m$ by the central
binomial bound. The claims follow by support and Cauchy.

The pair version gives
$$
 \mathbb P\{\Gamma>0\}\le C/\sqrt m,\qquad
 E_{\mathbb P}(\Gamma/\widetilde P(m))^2\ge c\sqrt m.            \tag{B4}
$$
In particular the exterior total variation distance from the
independent law is $\ge 1-C/\sqrt m$ after normalized matching.
The second bound uses the first and positivity in §3.
To prove the first, a necessary condition for equality of
the two readings is
$$
 L_\mathcal I-L_\mathcal A\in
 \Delta=\{0,k_\mathcal I-k_\mathcal A,k_\mathcal A-k_\mathcal I\}.
$$
Since the two **full** counts also differ by an element of
$\Delta$, on this exterior event
$\sum_{i\in S}(B_i(X)-B_i(Y))\in\Delta-\Delta$ almost surely.
It suffices to bound the probability of this last event under
$\mathbb P$.

Under $G\otimes G$ the differences on the $d$ labels are
independent with probabilities $1/4,1/2,1/4$ on $-1,0,1$.
With probability $1-e^{-c d}$ each of the three proportions
lies within $1/16$ of its mean, by the bounded-variable
exponential estimate. This still holds with possibly smaller
$c>0$ under the independent restricted laws by (H1), Cauchy,
$D=o(d)$ and the polynomial cost of the two restrictions.
Given such a pair of fields, compare the sampled differences
with $m$ independent draws from the empirical proportions.
The probability of a repeated label in those draws is at most
$m^2/(2d)=o(1/\sqrt m)$. In the independent draws, except with
probability $e^{-c'm}$, a fixed positive fraction are nonzero.
Conditional on their number, the signs of nonzero draws are
independent with bias bounded away from both endpoints.
Every atom of their sum has probability $O(1/\sqrt m)$ by
the binomial bound. For example integrate the modulus of the
characteristic function of the positive count, using
$|1-p+p e^{iu}|^2=1-4p(1-p)\sin^2(u/2)$ and the linear
lower bound for the sine on $[0,\pi/2]$. Summing over the
bounded number of possibilities proves (B4).

This example is supported on polynomial-weight selections even
after imposing the actual raw matches. Write $\Omega_m/P(m)$
for the original normalized measure of CF (T1)–(T4) before
imposing the empirical restriction. Then
$$
 \frac{\Omega_m[\mathbf1_E(X)\mathbf1_E(Y)]}{P(m)}
       =P_\mathcal I(E)P_\mathcal A(E)
                    \frac{\widetilde P(m)}{P(m)}
       \ge N^{-8-o(1)}                                             \tag{B5}
$$
by §3. If both modes coincide the argument is unchanged.
The sets $E$ do not assert that an index class is independent
of the histogram. The obstruction concerns any proposed
extension of (B2) down to the sampled mask with robustness
to polynomial-probability conditioning. Even if a collision
normalizer is near one, its distribution over full exteriors
can be poorly controlled under such conditioning. Neither
(B4) nor (B5) proves a large first spectral mean on these
events, or a violation of (T4).

## 3. Normalization used in the comparisons

For clarity this gives the short estimates needed for (B1)
and (B5). For the original or further polynomially restricted
laws uniformly through $m_n$ one has
$$
      e^{-C(m q s_*+q m^2/d)}
          \ \le\ P(m)\ \le\ e^{C m q s_*}=N^{o(1)} .             \tag{B6}
$$
The bound at zero is one. For the upper bound apply (B2)
with $R$ all labels and empty $Z$, when the second moment
bound is deterministic. For the lower bound let $J$ be the
number of agreements on all $d$ labels for the independent
fields. At length one (B2) gives $q E J/d\ge1-C q s_*$.
Conditional on the fields the design average of the multiplier
is $q^m\binom Jm/\binom dm\ge[q(J-m)_+/d]^m$. Jensen gives
$(1-C q s_*-q m/d)^m$ as a lower bound eventually, proving
(B6) since $q s_*=o(1)$ and $m_n q s_*=o(\log N)$ at
$a+b<1/2$. Thus the exceptional-history costs and (B5) do
not rely on a lower bound for any particular design or exterior.

Finally under $G$ the count $K$ is binomial $(d,1/2)$. For a
proportion deviation $u$ either tail is bounded by $e^{-2du^2}$
by the centered Bernoulli exponential moment (its log has
second derivative at most $1/4$ under any exponential tilt).
This proof also works for indicators in the three-category
comparison above. Under $P_T$ the cost of taking the square
root of that tail in Cauchy is a prefactor $e^{C D}$ by (H1).
At $u=C'\sqrt{s_*}$ with $C'$ sufficiently large the resulting
tail is much smaller than $1/(d+1)$, giving the stated control
of the modal choices.

## 4. A shorter count and an unrestricted-law version

The obstruction survives recording much less than the exact
empirical count. Write $J_0\ge 2$ for a modulus. In §2 choose
the two modal residues of $K\bmod J_0$ in place of modal counts
and define the corresponding common event. Both original
probabilities are at least $1/J_0$. For a fixed polynomial
upper bound on $J_0$ the previous second moment and normalization
arguments apply. The joint probability in (B5) is now at least
$$
 J_0^{-2}\exp[-C(mq s_*+q m^2/d)] .
$$
On the two restricted laws before matching,
$$
 \mathbb P\{\Gamma>0\}\le
             5/J_0+C/\sqrt m .                                    \tag{B7}
$$
For example taking $J_0=\lceil\sqrt{m_n}\rceil$ gives common
events fixed across the entire node family. Their matched pair
probabilities are at least $N^{-o(1)}$, while the right side of
(B7) tends to zero. Alternatively choose any large fixed modulus.
At the first node the matched probability is then bounded below
by a positive constant and the matched exterior law stays far
from the independent one.

In fact with the **unrestricted** $P_T$ of (T4), add $K\bmod J_0$
for each field to the observed exterior, using no further
restriction. The corresponding bound on the probability of
positive conditional collision mass is $1/J_0+C/\sqrt m$.
The extra observations depend on the sampled labels as well.
They fall outside the assumptions for (B1)–(B3). In this case
a necessary condition is that the two actual sample sums agree
modulo $J_0$. On the restricted laws with only unsampled links
observed, the argument in §2 uses $\Delta-\Delta$ modulo $J_0$,
a set of at most five residues. This explains both constants.

Indeed, the same typical empirical proportions and sampling
comparison as in §2 apply. For a binomial count on $k\ge c m$
independent trials of bias bounded away from zero and one, each
residue modulo $J_0$ has probability $\le 1/J_0+C/\sqrt m$.
Use discrete Fourier inversion and bound the nonconstant
terms by
$$
 \frac{2}{J_0}\sum_{j\ge1}\exp(-c' m j^2/J_0^2)
           \le C/\sqrt m .
$$
For the **difference** of the sampled first bits, one can
apply this argument directly to the independent three-valued
draws of §2. If their probabilities at $-1,0,1$ are $p_a$,
then
$$
 \left|\sum_a p_a e^{iua}\right|^2
   = 1-4\sum_{a<b}p_a p_b\sin^2((a-b)u/2)
   \le 1-c''\sin^2(u/2).
$$
The neighboring values with positive mass matter here, since
doubling a fixed-parity sign count could lose a residue class.
This proves (B7) and its unrestricted-law variant. They are
comparisons of history distributions, without any lower bound
on a spectral covariance against those distributions.
