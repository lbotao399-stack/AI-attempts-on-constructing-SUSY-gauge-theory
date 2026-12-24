# Absolute comparison in the original vacuum units at zero mass

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C14.2, C18, D01.2 and E13.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [the exterior test](overlap_current_split_entire_dec24.md)
at **108e51169a8ec184b26a92d71f3cf6856ac9dc4f**.
The norm here keeps absolute values at each fine field
before the gauge integral. For a polynomial $X$ still
containing the vacuum factor, use
$$
   \mathcal N_m(X)=\frac1{Z_m}\int
        \sum_{S\ {\rm ordered\ subsets}} r_S |X_S(U)|\,d\mu_\beta(U),
           \qquad r_S=\prod_{i\in S\ {\rm tags}}r_i .
$$
As in that test, variation on a list may replace the
absolute value where specified. This is an integrated
absolute norm on the **undivided** polynomial. There is
no absolute continuity requirement relative to $p_m$.

## 1. The comparison on expanding thermal tori

Use $\eta=10^{-8}$, $n=16\cdot3^{j+c_0}$, all the
stated sources and physical powers. Take
$$
       0\le m\le1,\qquad 2n\le N=32\cdot3^i,\qquad
                   N/n\le C_0 \beta^{\eta/4} .                      \tag{1}
$$
This includes a sequence of unbounded physical periods.
With the Taylor rule at $\tau=a^{1/5}\beta^{-1/3}$,
$\mathcal Z_{\rm ext},\mathcal Z_{\rm low}$ as in
[entire (4)](overlap_current_split_entire_dec24.md), we have
$$
 \boxed{\begin{aligned}
   \mathcal N_m(\mathcal Z_{\rm ext}-\mathcal Z_{\rm low})
    &\le C_R\ell^C\beta^{-1/3}\min\big(
        \mathcal N_m(\mathcal Z_{\rm low}),
        \mathcal N_m(\mathcal Z_{\rm ext})\big)
           +e^{-c n^4\ell\beta^{-3-\eta}} .
 \end{aligned}}                                                      \tag{2}
$$
One may use no marks or retain a common unordered list
of the $|D|$ heights through $\tau/4$ on **all** fine
ordinary and current contractions, without distinguishing
the types of the two ends. On higher slots one may
additionally mark the fine ordinary–ordinary block alone.
Mixed equation contacts and noise remain unmarked.
In the common low list take $m\le\tau/4$ so the removed
multiplier is zero there. For $m>\tau/4$ one may instead
use the ordinary–ordinary list on all heights and no
common list. These conventions preserve the undivided
kernel coefficients in the massless limit at each
fixed spacing. The distinction about the ends is
essential in §2.

Both polynomials in (2) may also be multiplied by the
same bounded gauge function of modulus at most one, or
by the exponential removing the exact equation–current
block, or both. The latter block in left-source order
has entries $a^{-2}v_i^T C^{-1}v_j$ with equation first
by [chain (1)–(2)](overlap_joint_kernel_dec24.md).
Removing it in this comparison keeps its exact value
available as a separate factor. There is no claim that
this block itself has bounded physical size.

Take the common event $\mathcal G$ in [entire (2)](overlap_current_split_entire_dec24.md),
now using the original torus for the count with threshold
$16n^4\beta^{-3-\eta}$ in each of the tests. Then for
every $0\le k\le12V$,
$$
 \frac1{Z_m}\int_{\mathcal G^c}p_m^{[k]}\,d\mu_\beta
                 \le e^{C k\ell-c n^4\ell\beta^{-3-\eta}} .        \tag{3}
$$
Indeed repeat the binomial estimate of [tiles §1](overlap_current_flow_tiles_dec24.md)
on the original grid, with the threshold just stated.
The number of candidate cubes divided by the smallest
number of required failures in a color is at most
$C(V/n^4)\beta^{3+\eta}\le C'\beta^{3+2\eta}$.
The same pure exponent $P_0=10$ works. Take the union
over the polynomial number of tests. By
[sea (1)](overlap_current_flow_sea_dec24.md) the log cost
besides $C k\ell$ is at most
$C V\beta^{-3-2\eta}\le C' n^4\beta^{-3-\eta}$.
This is absorbed after the square root, proving (3).
The interior counts for the projection are exactly those
needed for the common good event. In particular the
bound on the **error factor** on this event does not
require a nonzero vacuum integrand.

## 2. All exterior degrees on the exceptional set

The following finite estimate makes the rank dependence
in (3) usable without a bound on source degree. First
take $m>0$. Include the equation correction at the start.
Separate the quadratic exponential of equation contacts
and noise, and consider the remaining ordinary and
current tags. Let $Y$ denote their fine contraction
exponential times $p_m$. Then on any ordered subset $S$
of $k=2l$ such tags, with $w_i$ the fine columns with
their physical multipliers as in [filter §3](overlap_current_split_filter_dec24.md),
$$
 \boxed{\displaystyle
      |Y_S|_{\rm var}
            \le \frac{l^l}{l!}\, p_m^{[2l]}
                                \prod_{i\in S\ {\rm tags}}\|w_i\|_2 .} \tag{4}
$$
Use factor one at $l=0$ and zero if $2l>12V$.
This estimate is for the following choice only. First mark **all** the fine pairs with
their singular value, as an unordered common list.
Expand in orthonormal skew pairs for $CD_m$ within the
spectral subspaces of $|D|$. The antiunitary supplied
by the charge preserves the singular spaces, as in
[marked coefficients (1)–(2)](overlap_clover_bands_dec23.md).
Equivalently use the singular decomposition of the skew
matrix itself, since $|CD_m|=|D_m|$ and the spaces
agree for $m<1$. At $m=1$ the charge alone preserves
the decomposition into these pairs in the sense that
$C^{-1}$ maps the conjugate space onto the original one.
For one set of $l$ distinct pairs the exterior
coefficient is a single $2l$-row determinant on those
columns times the signed product of the inverse singular
values once per pair. Multiplication by $p_m$ cancels the
selected factors and leaves at most $p_m^{[2l]}$.
To sum the absolute determinants, scale each nonzero
row to norm one. Let $d_i$ be the sum of squared
entries in the two columns of the $i$-th skew pair.
Then $\sum d_i=2l$. The product of the two column
norms is at most $d_i/2$. Hadamard and expansion of
$(\sum d_i/2)^l$ yield the factor in (4).

Each selection cancels its denominators before taking
$m$ to zero. More explicitly, for a fine skew pair with
singular value $\sigma>0$ the charge and polar transform
give a unit skew coefficient in suitable unitary axes.
The orthonormal blocks can be fixed continuously as
$m$ decreases to zero: on each positive $|D|$ space the
normalized skew form extends continuously, and on the
kernel the form before normalization is just $m C$.
One can choose an orthogonal pair from a fixed limiting
unit vector and its image under the corresponding
antiunitary, projecting the remaining limiting vectors
off that pair and continuing finitely many times.
Alternatively the sum on a common spectral list is
read by taking the corresponding powers of scalar
variables attached to the full eigenspaces. At zero
the contribution on the kernel is the top skew volume
if every kernel pair is selected and zero otherwise.
All remaining denominators are nonzero. The overall
phase agrees by positivity of $p_m$ at $m>0$. Thus
(4) passes to the undivided limit, including degeneracies.
Forgetting any heights by a common rule is a pushforward
and only decreases the variation.

For the stated additional marks on ordinary–ordinary
pairs at heights $s>\tau/4$, multiply the resulting
polynomial by the exponential of the difference between
the marked and unmarked fine ordinary–ordinary quadratic
on those heights. This operation leaves all the common
low marks in place. Each entry of that difference has
variation at most $8 a\|v_i\|_2\|v_j\|_2/\tau$ by
Cauchy–Schwarz on the disjoint spectral subspaces and
$|D_m|\ge |D|$. For $m>\tau/4$ the same estimate applies
to all heights using $|D_m|\ge m$. These costs on (1)
are at most $C a\beta/\tau$ because there are only
$C\beta$ ternary widths. No entry bound of this kind
at zero justifies labeling one type of edge **alone**
on the kernel. For example on a single skew pair take
two ordinary and two current columns, each ordered pair
the same two basis vectors. Their four-word Pfaffian is
$1-1=0$ in unit inverse coordinates. Label just the
ordinary–ordinary contraction by $z$ and the answer
becomes $z-1$. On an inverse block of size $1/m$ the
wrong labeling now costs $m^{-2}$ before multiplication
by the Pfaffian. By contrast the common labeling gives
$z^2(1-1)=0$. This test illustrates the need for preserving
the cancellation, independently of any additional kernel
multiplicities in the physical problem.

For clarity on (1), the $C\beta$ width bound and the
unit balls imply $\|w_i\|_2\le C a^{-3/2}\sqrt\beta$
on all relevant ordinary and current tags. The weight sum
over subsets of size $k$ is at most $(3R)^k/k!$. Thus
(3)–(4), $l^l/l!\le e^l$ and summation in $k$ give
$$
 \mathcal N_m(\mathbf1_{\mathcal G^c}Y)
       \le \exp\big(C_R a^{-3/2}\beta^C
                              -c n^4\ell\beta^{-3-\eta}\big) .
$$
This bound concerns the common or forgotten list in (4).
Multiplication by the additional marking factor above
costs at most $\exp(C_R a\beta/\tau)$. The equation
contacts and shared noise are the exact other blocks
of the chain. Their exponential costs at most
$\exp(C_R(1+a^{-2}\beta))$ by the column estimates and
[the noise square sum (3)](overlap_joint_kernel_dec24.md).
The same bound suffices for removing the equation–current
block. The factors removing $Q(K)$ or $J(P)$ cost at most
$$
       \exp\big(C_R(a^{-3}\beta/\tau+\beta^{8/3})\big)
$$
by $\|K\|\le C/\tau$ and the deterministic bound on
$E$ in [jets (2)](overlap_current_split_jets_dec24.md).
Every one of these log costs is absorbed in the negative
rate since $3+1/5<4$ and $an$ is fixed. Products use the
ordinary submultiplicative exterior norm on each field.
It follows that **both** polynomials on the complement
cost at most $e^{-c' n^4\ell\beta^{-3-\eta}}$ in
$\mathcal N_m$, including the optional factors.

## 3. On the common event and with arbitrary period

On $\mathcal G$ the proof of entire §1 bounds the two
factors $e^{\pm E}-1$ by $C_R\ell^C\beta^{-1/3}$ in
the sum of weighted coefficient suprema. Apply the
two directions of entire (4) **without dividing by the
vacuum at a field**. The polynomials $Q(K),J(P)$ carry
no marks. On the common low slots at $m\le\tau/4$,
$|M|\le\sqrt2\tau/4$, so $K$ is zero as required.
This proves (2) with the indicated markings. Its
consequence for boundedness is two-sided. Uniform control
at every fixed radius on one of these polynomials implies
uniform control on the other with a vanishing difference.
The tail beyond degree $k$ is bounded by $2^{-k}$ times
the corresponding bound with doubled radii. Nothing in
this argument proves the needed bound on the remaining
low coefficients on $\mathcal G$.

There is also an absolute version at **all** periods,
including mass zero, at a slightly larger cutoff. Use
$\tau'=a^{1/5}\beta^{1/4}$ in the first row of filter (2)
and the same Taylor orders. Keep the same list convention
with $\tau'$ instead of $\tau$. The deterministic bound
of jets §3 is now
$$
      C a(\tau')^{-5}\beta=C\beta^{-1/4}
         \quad\text{and}\quad
      C a(\tau')^{-3}\beta=C a^{2/5}\beta^{1/4}.
$$
All locality and smooth approximation bounds there apply
since $\tau'$ is larger and still vanishes. The local
column argument is uniform in the number of widths.
Thus the weighted coefficient suprema of $e^{\pm E}-1$
sum to at most $C_R\beta^{-1/4}$ everywhere. For each
$i\ge j+c_0$ one obtains
$$
 \boxed{\displaystyle
 \mathcal N_m(\mathcal Z_{\rm ext}-\mathcal Z_{\rm low})
   \le C_R\beta^{-1/4}
      \min\big(\mathcal N_m(\mathcal Z_{\rm ext}),
               \mathcal N_m(\mathcal Z_{\rm low})\big) .}          \tag{5}
$$
This last bound uses no probability of an exceptional
set and holds with any common exterior multiplier in
both expressions, by the same fieldwise factorization.
In (2) and (5), total variation on the full fine
gauge space dominates variation after observing any
retained gauge coordinates.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
