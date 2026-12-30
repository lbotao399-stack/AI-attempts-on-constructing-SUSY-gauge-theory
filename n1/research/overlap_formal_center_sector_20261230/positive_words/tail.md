# Positive-word bounds without the occupied comparison

Assume only the F prescription and pressure inputs, at fixed $d=3^i$,
$N=32\cdot3^{j+i}$, $a^{-1}=32\cdot3^j$,
$\beta\asymp\log N$ and $z_h>0$. These results concern **every**
closed $B$, whether or not a flat connection exists. Keep (W1) and
(W2) of [moments](moments.md). In particular these are statements
about the specified local rows, with no mass or cutoff subtraction.

## 1. Pressure pays for the large orders of R8 itself

Use $0^0=1$. Set $r=k+q$, $s_0=(1+\log\beta)^{33}\beta^{-3/2}$,
$V=N^4$, $a=d/N$. Denote by $\sigma_i$ the singular values of
$D$ ordered increasingly once per skew pair. Use
$H_r=\prod_{i>r}\sigma_i$. Then for every $1\le r\le 6V$,
$$
 0\le I_{\sigma,k,q}
 \le \binom{n_\sigma}{k}\frac{(C_d\beta)^k}{\sqrt{k!}}
      \,\beta^r \exp(CVs_0).                           \tag{P1}
$$
Indeed on each surviving subset in (W2), the product
$p_*\prod_{i\in A'}\kappa_i^2$ deletes all $s$ zeros and two copies
of each selected $t_i$ from the full singular product and inserts
$1-t_i^2\le1$ in their place for each selected quartet.
Since $s+2j=r$ this is $\le H_r$. For each fixed $S$ there is
**no multiplicity cost in $q$**. The opposite kernel lines are
compulsory and each mixed selection fixes its opposite selection.
Sum the nonnegative minors in (W2), extending the column set to
all choices of $k$ complete lines on the $\sigma$ side. This sum
is $\sqrt{\det(T_S T_S^\dagger)}$ by the paired Cauchy–Binet formula
of L/words (R1) at unit weight, equivalently by taking the Pfaffian
of $T_S J T_S^T$ in paired frames. Rank loss gives zero. By the
all-field argument of L/words (R7), the result is at most
$(C_d\beta)^k/\sqrt{k!}$. For clarity, approximate the $2k$ profiles
on a common physical mesh of step $C_d i^{-1/4}$ for the $i$-th
singular value in decreasing order. For large enough $i$ use at
most $i/2$ column-spin-cube choices with the mesh constant chosen
large. The Hilbert–Schmidt error is
$O_d(\sqrt{k\beta}\,i^{-1/4})$, using the uniform clover or polar
bound pointwise. The $i$-th singular value is therefore
$O_d(\sqrt{k\beta}\,i^{-3/4})$. For the bounded initial indices
use the whole Hilbert–Schmidt norm. Multiplication yields
$(C_d k\beta)^k/((2k)!)^{3/4}\le(C'_d\beta)^k/\sqrt{k!}$.
This uses no projection. Finally use
$$
 H_r\le \beta^r C(\beta^{-1}),\qquad
 C(u)=\prod_{i=1}^{6V}\max(\sigma_i,u),\qquad
 \int C(\beta^{-1})\,d\mu_B/z_h\le e^{CVs_0}
$$
from F/pressure (3), (5) and §1 as in L/projection (4).
This estimate uses the actual clipped integral. Dropping the
components with $s>h$ by replacing the gauge integral with an
expectation of a quotient under the leading tilt would be invalid.

For a sufficiently large constant $C_*$, at all sufficiently fine
cutoffs and uniformly in **both** counts and all the physical rows,
$$
 r\ge C_* V s_0/\log N
 \quad\Longrightarrow\quad
 I_{\sigma,k,q}\le
 e^{-r\log N}\binom{n_\sigma}{k}(2ka)^{2k}
                     (q/a^2)^q/q!.                                 \tag{P2}
$$
Terms beyond either chiral dimension or available label count
are zero. For the rest, suppress the common binomial in the comparison.
The log of the desired R8 scale with $Q=1$, before the extra exponential,
is at least
$$
 2r\log(1/a)+2k\log(2k a^2)
 \ \ge\ 2r\log(1/a)-1/(e a^2).
$$
Use $q!\le q^q$ and minimize $x\log x$ on $[0,\infty)$ with its
continuous value at zero. For the upper bound drop the factorial
improvement. The polynomial powers of $\beta$ in (P1) cost
$O_d(r\log\log N)$.
Now $a^{-2}=o(r\log N)$ and $CVs_0\le(C/C_*)r\log N$.
Taking $C_*>2C$ suffices after the onset. This proves (P2).
The high-order control here is on the actual **unfiltered** words
including their opposite-line sum. It does not require a low-list
projection or a factorial gain from smooth profiles. It leaves a
growing range of lower orders uncontrolled.

## 2. No physical pair

At $k=0$, (W2) forces $s_\sigma=j=0$, $s_\tau=q$. Thus, with
the signed-index restriction of [S1](susceptibility.md),
$$
 I_{\sigma,0,q}=z_{q,-q}^{\sigma}/z_h .                             \tag{P3}
$$
For a fixed sign, the bound in R8 at all these orders is equivalent
up to polynomial constants to boundedness of the **one-sided,
index-restricted** series
$$
 \frac{1}{z_h}\sum_{q=0}^{3V}
             \left(\frac{a^2}{P(\beta)}\right)^q z_{q,-q}^{\sigma}
 \le C_d
$$
for some polynomial $P\ge1$. One direction follows by positivity,
the other by $q^q/q!\le e^q$ and $P\ge 2eQ$. The polynomial
and constants here may depend on the side. For $q=h$ the normalized
value is at most one. For $q<h$ or $q\not\equiv h\bmod2$ it is
zero. The index restriction eliminates mixed-quartet mass selections.
Their empty factors $\prod_i t_i^2$ remain. This series is not the
positive-mass sea partition function. In particular its tail
estimate (P2) does not control other index sectors contributing to
the same mass coefficient.

## 3. A class of actual single-pair profiles for odd vacuum

Take $h=1$, $k=1,q=0$. No pressure or multiscale inputs are needed
here beyond eventual $z_1>0$. Use the positive translation blocks
of [S2–S3](susceptibility.md). For each cutoff there is a common set
$\mathcal E_N$ of AP momenta with
$$
 |\mathcal E_N|\le C_d\,(\beta/a^2)^{2/3}
$$
such that **all** twelve column tests of either chirality satisfy
R8 with $Q=1$ on the unit $C^1$ profiles whose conjugated samples
vanish in Fourier space on $\mathcal E_N$. The set can even be
taken common to all 28 odd classes at that coupling. Take the union
of the exceptional blocks of (S3) at threshold $a^2$ over these
finitely many tests and use the trace count there. The weighted
Parseval estimate then gives $I_{\sigma,1,0}\le C_dn_\sigma a^2$.
The exceptional set depends on the law, never on a sampled field.
Equivalently one can include both signs of each momentum so the
same condition holds on unconjugated samples.

These linear constraints have complex codimension at most
$2|\mathcal E_N|$ per Weyl profile. In any fixed open subball of
the support the space of possible samples has dimension
$\gtrsim_d a^{-4}$ before the norm restriction, by disjoint smooth
bumps at the sample sites. Nonzero profiles in the common nullspace
may be rescaled into the unit ball. This does not show that a fixed
smooth profile independent of $N$ avoids the exceptional frequencies.
The maximum in (S3) remains the full single-pair obstruction.
