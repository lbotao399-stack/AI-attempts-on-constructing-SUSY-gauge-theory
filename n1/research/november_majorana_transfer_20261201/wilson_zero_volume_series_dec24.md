# All exterior degrees and inverse powers of the Wilson singular marks

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270).
Wilson–Majorana C14.2, C18, D01.2, D02.2 and D10.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [the thermal action and insertions](wilson_zero_volume_target_dec24.md)
and [spectrum (1)–(2)](wilson_zero_volume_spectrum_dec24.md)
at **4e0bedfc4a075ec379cb9bce844c01cab478c1c6**.
In particular $0\le m\le1/2592$, $i\ge j$ with no upper
bound and $Z_1$ is always the original thermal denominator.

## 1. Statement

Use the projection $P$ on a prescribed support of $M\le C_1 a^{-4}$
sites. Every tag may choose its own column in this support as
a measurable function of all links. Allow all paths, all spin
and color slots and all repeated sites. Require only counting
norm at most $B$, initially any fixed $B\ge1$.
Use left equation tags $\xi$ followed by ordinary tags $\zeta$
and the [undivided corrected polynomial and singular lists
(1)](wilson_clover_bands_dec23.md), denoted by $Z$.
Its part at the empty list is
$$
       p\,e^{-\xi^T M_{\rm mix}\zeta},\qquad
            (M_{\rm mix})_{ij}=v_i^T C^{-1}v_j .
$$
The external labels $i,j$ in this entry distinguish equation
and ordinary rows. The transpose in the entry is bilinear.

Use any nonnegative radii of total at most $R$ on finite or
countable lists. Take the sum of exterior coefficient variations
weighted by the products of the occurring radii. For each
ordinary singular mark $s>0$ also multiply its absolute weight by
$\max(1,s^{1-q})$, including every repetition, with $1\le q\le4$.
Call the result $\|\cdot\|_{r,q}$. At $q=1$ this is the original
variation, including the marks at zero. For larger $q$ take
the increasing limit with the extra weights capped at a finite
constant, using that cap at zero. This adds a test of the
absolute integrability of the original measures. No singular
value or mass in the action changes.

For $\beta$ sufficiently large at fixed $R,B$,
$$
 \boxed{\begin{aligned}
 \frac1{Z_1}\int\sup\|Z-p\,e^{-\xi^T M_{\rm mix}\zeta}\|_{r,q}
                                      \,d\mu_{\rm g}
                       &\le C_{R,B}\,a\beta^q,\\
 \frac1{Z_1}\int\sup\|Z[\text{some }s\le b_1/\beta]\|_{r,q}
                                      \,d\mu_{\rm g}
                       &\le C_{R,B}\,e^{-c'\beta^2}.
 \end{aligned}}                                                     \tag{1}
$$
Here $b_1$ is the constant of spectrum (1).
The supremum permits every indicated finite test, including
the radii, before integration. At finite cutoff use countable
dense sets in each finite list and then take the union in
the lengths. The same estimates pass to countable series by
exhaustion. Even before integration the empty-list exponential
has norm at most $e^{2RB}$ after removal of $p$. This follows
from the Gram bound $B^{2l}$ on a mixed determinant of order
$l$, with radii sum at most $R^{2l}/(l!)^2$.

The variation estimates include arbitrary choices of disjoint
sharp bands, after summing the original atoms landing in each
band with their original signs, and arbitrary bounded gauge
observations of modulus at most one. For weighted bands apply
the weights at the original marks before grouping. The equations
still have their original self-subtraction. The estimate on
nonempty lists applies also in the absence of any equations.

## 2. A bound at each order

On an invertible field use the unitary skew form
$CD=Q(\bigoplus_{j\ {\rm pairs}} s_j J)Q^T$ with
$J=\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)$.
For $2k$ specified ordinary source tags let $V_0$ stack
their rows $v_i^T$. By the undivided formula cited in §1
the ordinary contribution of a set $I$ of $k$ pairs,
divided by $p$, has modulus
$$
            a^k|\det(V_0\overline Q_I)|
                            \prod_{j\in I\ {\rm pairs}}s_j^{-1}.
$$
On singular fields before division use instead the product
of the unselected singular values and the original phase,
including all kernel pairs in a surviving term. The set
of singular fields is null even under the pure measure
by spectrum (1). The divided calculation thus gives exactly
the undivided integral for every finite weight cap. Group
equal singular lists as in the cited formula. Their variation
can only decrease under this grouping. This argument applies
to all elementary divisors at coincidence, at zero mass as
well as positive mass.

In the two columns for pair $j$ of $V_0\overline Q$ absorb
$\max(s_j^{-1},s_j^{-q})^{1/2}$ in each column.
Let $b_j$ be half the sum of their new squared lengths.
Set
$$
 S=1+\|P|D|^{-q}P\|,\qquad
 S_0=\|P|D|^{-q}\Pi_{b_1/\beta} P\| .
$$
The columns of $\overline Q$ are the right singular vectors.
Thus $\sum_{j\ {\rm pairs}} b_j\le k B^2 S$, and the sum restricted to
$s_j\le b_1/\beta$ is at most $k B^2 S_0$.
The column Hadamard bound costs $\prod_{j\in I}b_j$.
Consequently for $k>0$ the sum over pair sets, with the
factor $a^k$ retained, is at most
$$
        (e a B^2)^k S^k,\qquad
        k(e a B^2)^k S_0 S^{k-1}                                  \tag{2}
$$
respectively without and with a required low mark.
Indeed in the second bound select one low pair first.
The other $k-1$ choices cost at most
$(\sum_{j\ {\rm pairs}} b_j)^{k-1}/(k-1)!$. Use $k^k/k!\le e^k$.
All sums over $j$ in this paragraph count skew pairs.

## 3. Large orders including the finite-volume tail

In fact the same two right sides in (1) bound the
$L^2(\mathbb P_m)$ norms of the respective suprema
**after** division by $p$. This also holds in
$L^2(\mathbb P_{\rm g})$ for the divided variables.
We prove these stronger estimates, using either law.
The first moments under $\mathbb P_m$ give (1).

First let $4q k\le cV/2$ with $c$ of spectrum (1).
By spectrum (2), since $\log(12 M)\le C\beta$,
$$
     \|S\|_{L^{4k}}\le C(\beta+\sqrt k)^q,\qquad
     \|S_0\|_{L^4}\le C e^{-c'\beta^2}.                            \tag{3}
$$
For the second estimate use the same integral for $x^{-q}$,
stopping at $b_1/\beta$ and adding
$(\beta/b_1)^q\Pi_{b_1/\beta}$. Throughout the first range of
spectrum (1) absorb $12M$ in half the exponential. The
remaining Gaussian integral after the change $t\mapsto1/t$
starts at $\beta/b_1$. The second range costs at most
$C N^{2q}e^{-c''V}$ by the same integration, so (3) follows.
Constants can be taken uniform for $1\le q\le4$.
Hölder gives the required second moments in (2).
The sum over all tag choices supplies $R^{2k}/(2k)!$.
Thus the $L^2$ cost at order $k$ without the mixed
exponential is bounded by
$$
   \left(\frac{C R^2 a B^2(\beta+\sqrt k)^q}{k^2}\right)^k
                   \le (C' R^2 a B^2\beta^q)^k .                   \tag{4}
$$
For a low mark there is also the factor $Ck e^{-c'\beta^2}$,
increasing the constant in (4) if necessary.
The restriction $q\le4$ in (4) is sufficient for the
displayed geometric bound.

If $4q k> cV/2$ do **not** use an unrestricted $4k$th
moment of the smallest inverse. The deterministic heat
count in [cubes §3](wilson_zero_volume_cubes_dec24.md)
bounds the number of singular slots below $t_*=b_0/N^2$
by a fixed integer $L_0$ on every field. For each subset
in §2 the product of all inverse weights is at most
$$
        t_*^{-qk}\max\left(1,(t_*/s_{\min})^{q L_0}\right),
               \qquad s_{\min}=\min_{j\ {\rm pairs}}s_j .
$$
The last maximum has bounded second moment. Indeed for $u>1$
spectrum (1) on the whole torus gives
$\Pr(t_*/s_{\min}\ge u)\le12V e^{-cV}u^{-cV}$, integrable
at the required fixed power. Apply the **unweighted column**
Hadamard estimate, now with no singular factors absorbed
in $V_0\overline Q$. Its bound is $(eB^2)^k$ after the sum
over subsets. Thus the second-moment norm after the tag sum
is at most
$$
      C\left(C' R^2 a B^2 V^{q/2}/k^2\right)^k
                                      \le C(C''R^2 a B^2)^k .
$$
Here $k\ge cV/32$. Its entire tail is at most $C e^{-c'V}$
for large $\beta$, also for lists with a required low mark.
The mixed exponential multiplies every bound by at most
$e^{2RB}$ by exterior submultiplicativity. Sum (4) and
the last tail, then remove the cap by monotone convergence.
This proves (1) and the claimed second moments.

Two consequences of this proof will be used below.

* If $B\le C\beta^l$ for any fixed $l\ge0$, the two divided
  norms with the mixed exponential are bounded by
  $C_R e^{2RB} a B^2\beta^q$ and
  $C_R e^{2RB}e^{-c'\beta^2}$ for all sufficiently large
  $\beta$. A large deterministic $B$ may require a separate
  estimate of the event on which it occurs.
* Without the mixed exponential the bound is
  $C_R a B^2\beta^q$ for the whole ordinary surplus even
  at this polynomial $B$. At fixed $B$, both conclusions
  of (1) with all exterior degrees above $n$ have the
  additional factor $2^{-n}$ at the cost of using $2R$
  in the constants. All estimates are uniform in the
  choice of the unbounded outer period.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
