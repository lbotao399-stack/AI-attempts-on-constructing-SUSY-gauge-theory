# Local spacetime insertions inside the physical Wilson current signal

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201, Wilson–Majorana C14 and
C18 at B08 and E07. Human operator Li Botao. OpenAI Codex GPT-6,
/root, 22 December 2026 UTC. All repository inputs are on main
**e065cbc10e3d3ad4eb2686bb6edb85a2c504fb5f**.

## 1. The measured matrix element

Keep the [original law](wilson_ward_physical_dec22.md). In particular
$3\mid N$, $N\ge36$, $\beta=4/g^2=4\log N$, $|m|\le1/2592$,
with thermal partition $Z_N$. Let $B=vF$ be spatial weight times
full Fock density, $K$ the kinetic convolution, $L=K^{1/2}$ and
$G=B^{1/2}L=UT^{1/2}$ on the physical Gauss space. Thus
$T=G^\dagger G$, $T'=GG^\dagger$ and $U$ is their polar unitary.
Use the [two outer sheets](wilson_current_threshold_dec12.md),
including both clover placements, all electric and magnetic components
and the spatial profile $N^{-3/2}/g$. For either unit complex
polarization let $R$ be its centered mark, $\rho'=(T')^N/Z_N$ and
$$
 \Psi=(\rho')^{v/(2N)}R(\rho')^{(N-v)/(2N)},\qquad
 \Xi=U^\dagger\Psi .
$$
Here $v$ in a time exponent denotes separation. Allow
$\delta N\le v\le(1/2-\delta)N$ at fixed $0<\delta<1/6$, including
$N/3$ and its fixed shifts for large $N$. Allow also the adjoint
column for the opposite arc, with $\Xi$ always formed **after**
taking that adjoint. Take two such choices, with Hilbert–Schmidt
norms $D_i=\|\Psi_i\|_2$. Write
$\Psi^{[b]}=(T')^b\Psi(T')^{-b}$,
$\Xi^{[b]}=U^\dagger\Psi^{[b]}$ for a bounded real shift $b$.
Only these columns carry right inverse powers.

Take a gauge-invariant polynomial $O$ of bounded diameter and fixed
degree with bounded coefficients in links and conjugates, original
gluinos and $\sqrt\beta(U_f-1)$ for based elementary faces $f$.
Allow all coincidences and a bounded number of such polynomials
at arbitrary spatial positions in a common fixed interval of $s$
slices, $s\ge1$. Use the original ordered gluing of
[pointwise contacts (3)–(7)](../joint65_20261211/wilson_pointwise_contacts_dec12.md)
**331a0442da9136c7ff1f396ff487ad2bb89d8a99**. Thus $A_s(O)$
is the sum, with its actual coefficients, of
$$
           L C_1 K C_2 K\cdots K C_s L,\qquad A_s(1)=T^s .
$$
Here $C_j$ includes the entire joint coherent insertion on slice
$j$, with any crossing indices transmitted in the intervening
static sectors. A spin seam through a lifted interval is moved
outside with the actual signs.

For bounded real $a$ define the insertion by its two adjacent time
powers. The result is
$$
 \boxed{\left|
 \left\langle T^{-a}\Xi_1,\ A_s(O)T^{-(s-a)}\Xi_2\right\rangle_2
   -\langle O\rangle_{\rm free}\langle\Psi_1,\Psi_2\rangle_2
        \right|\le o(1)D_1D_2 .}                                    \tag{1}
$$
The scalar product is the trace of the first adjoint times the
second column. The free value is precisely that of
[patch limit (1)](../joint65_20261211/wilson_patch_limit_dec12.md)
**626607a1cbf3dc60934ca61aba658e8ec6a4ce16**, with independent
three-color Maxwell curls and the free thermal Wilson contractions.
Errors are uniform in both outer polarizations and in mass. For
fixed outer placements with integer intervening transfer powers
this is the actual normalized history. Indeed $U^\dagger$ converts
the two potential ends to kinetic cuts, the powers remove exactly
the $s$ steps used by the insertion, and the unused factors multiply
on the spectator index. For instance to fit the integer lattice on
the first arc choose $(v_1-1)/2-a$ and $(v_2-1)/2-(s-a)$ integral
when counting from the neighboring half steps of the outer centers.
Equivalently expand $G=UT^{1/2}$ on the two outside links. Formula
(1) itself also holds for the indicated spectral powers. It gives
the error relative to diagonal readings even for exponentially
small signals. No lower bound on a mixed scalar product is needed.

## 2. Transport of the unused powers

Use [charged tails (1),(3)](wilson_charged_tails_dec13.md)
**a21f8cd5944653f9018231b703d0e6493feaf300**. For $\tau=Z_N^{1/N}$,
any fixed nonnegative $u$, and all the bounded shifts used here,
$$
 \|\Xi_i^{[b]}\|_2\le C D_i,\qquad
 \|T^{-u}\Xi_i^{[b]}\|_{1/(1/2-u/N)}
                    \le C_u\tau^{-u}D_i .                          \tag{2}
$$
The subscript on the second norm is the Schatten exponent. In
§2 of that proof interpolate at $u/(N a_0)$ in place of
$1/(2N a_0)$, with $a_0>0$ its small fixed density power. The
relative cost at the far boundary is at most $C e^{CN}$ by
the sheet norm bound and the uniform lower bound $D_i\ge e^{-CN}$.
Its power $u/(N a_0)$ is bounded. Removing the density normalization
gives exactly $\tau^{-u}$. This argument also constructs the inverse
powers used in (1).

For each bounded $r$ and an operator $A$ on the current left cut,
the right eigenvalue at spectator $j$ gives the identity
$$
 \left\langle T^r\Xi_1,A T^{-(u+r)}\Xi_2\right\rangle_2
    =\left\langle\Xi_1^{[r]}, A T^{-u}\Xi_2^{[-r]}\right\rangle_2 . \tag{3}
$$
Indeed $T^r\Xi_1=\Xi_1^{[r]}(T')^r$ and the two spectator powers
cancel inside each column pairing. One may first use finitely many
spectators. Apply (3) initially with $r=-a,u=s$ and again after
each collapsed step. A product of $u$ remaining whole slice maps
has $N/u$ norm at most $C\beta^b\tau^u$ for a fixed $b$ by
pointwise contacts §2, including its derivative bound (4).
The [all-period extension](../joint65_20261211/wilson_all_periods_dec12.md)
**8440d56b7047d69a404e39a63de49972ff562650** supplies the neutral
moments. For the coarse bound on the finitely many charged sectors
one may use [critical products §1](wilson_critical_products_dec21.md).
All fundamental ends on each local word can be paired at bounded
distance. The extra derivative slots are adjoints. Thus (2) and
Hölder bound the product on the remaining right column by
$C\beta^b D_2$ in Hilbert–Schmidt norm. In particular a truncation
of an exponentially summable path expansion at $D\log\beta$
can be made to cost at most $\beta^{-A}D_1D_2$ for any fixed
desired $A$, by choosing $D$ sufficiently large at that step.

## 3. The kinetic error on a column

For the first of the remaining slices use $B X$ as in
pointwise contacts §3. Keep each incoming ordered derivative acting
also on the left factors of every crossing face. After truncation
use [kinetic transport (2)–(8)](../joint65_20261211/wilson_kinetic_transport_dec12.md)
**638320f46db1e1318213e67d8cd290322bcb3a58**,
$$
 E=L^{-1}X L-L\mathcal P(X)L^{-1},\qquad
 L B X K C_2 L=T L\mathcal P(X) C_2 L+T E L C_2 L .
$$
The output is physical, with complete intermediate color sums.
For every fixed $A>0$, choosing the polynomial order sufficiently
large after the length cutoff gives
$$
                       \|E^\dagger\Xi_1^{[b]}\|_2
                                  \le C\beta^{-A} D_1 .            \tag{4}
$$
For completeness, below maximum output doubled spin
$\sqrt\beta\log\beta$ on the touched bonds use the low-band
**operator** estimate of kinetic transport §3, applied before
summing the absolute path coefficients. On the output shell $Q_j$
of maximum $j$ above this threshold, equation (8) there gives
$$
 \|Q_j E\|\le C\beta^c(1+j/\sqrt\beta)^c(1+j/\beta)^{C_D\log\beta}.
$$
By charged tails (1), a union bound over those bonds gives
$$
 \|Q_j\Xi_1^{[b]}\|_2
 \le C(1+\log\beta)^{1/2}\exp[-c_1\min(j^2/\beta,j)]D_1 .
$$
This applies to the **output** of $E$, the input of $E^\dagger$.
The Gaussian range starts at $\log\beta$ in scaled units and
above $\beta$ the growing ratio power costs $e^{o(j)}$ uniformly.
Their product sums to less than any fixed inverse power of $\beta$.
A fixed number of open components and all polynomial costs can
be absorbed by increasing $A$. This is the column argument of
[charged spectrum §2](wilson_charged_spectrum_dec13.md) without
its spatially summed odd row. Every error here is for one fixed
local word. No cancellation of spatial anticommutators is necessary.

Move the new $T$ by (3) **before** estimating the term with $E$.
There are now $u-1$ remaining maps and the right inverse power
is $u-1$. Pair (4) with the Hilbert–Schmidt bound of §2. Increase
$A$ beyond the remaining fixed polynomial cost, including all
$\sqrt\beta$ factors of the crossing leaves. The error is
$o(D_1D_2)$. This also justifies the identities with formal
kinetic inverses by finite harmonic truncation. At fixed cutoff
the columns admit additional fixed left transfer powers by (2)
and their kinetic eigenvectors are smooth. Tail summation in
(4) and the absolute pairing bounds remove the truncations.

## 4. The last coherent insertion

The retained polynomial acts on the two endpoint entries at the
same spatial variable. Use the common Casimir list for all terms
of each temporal subtraction, including its constant. An unhit
leaf cancels, a leaf hit $k\ge1$ times costs
$\beta^{(1-k)/2}$, and repeated hits on distinct copies of the
same leaf retain their multiplicities. These are exactly the
ordered products of patch limit §§2–3. The conjugation through
$B$ and all further steps there are unchanged. In particular
derivatives of the Fock density are retained before taking the
limit. The number of slices is fixed. Orders at subsequent steps
can be chosen after those at earlier steps.

After $s-1$ collapses the last factor is
$$
 L B W L
   =T^{1/2} U^\dagger (B^{1/2}W B^{-1/2}) U T^{1/2}.
$$
Thus (3) leaves the two potential columns shifted by
$r=s-1/2-a$ and $-r$. Use [charged slice (2)](wilson_charged_slice_dec13.md)
**e65b5da4bf61f47c6f7d603de25c3ee90eea92cd** for this ordered
differential word. Its mixed moment bounds control the discarded
negative half powers of $\beta$ and the exponentially summable
paths as in patch limit §3. Explicitly, after the leaf cancellations
the number of scaled faces and derivatives is bounded at the fixed
orders. Length $l$ has absolute coefficient cost
$C(1+l)^b e^{-\epsilon l}$ with $\epsilon>0$. The ordered estimates
permit the same polynomial-in-length cost by moving derivatives to
the right, bounding the transported multipliers by one and using
the single-column moment estimates on the finitely many differentiated
bonds. Hence one may freeze a finite list before using the limit.
The free differential pairing is exactly patch limit §§4–5,
including the longitudinal covariance of the temporal leaves.
Finally
$$
       \langle\Psi_1^{[r]},\Psi_2^{[-r]}\rangle_2
                    =\langle\Psi_1,\Psi_2\rangle_2
$$
entrywise. This proves (1). The proof uses neither a macroscopic
number of marked slices nor uniformity as their number grows.

[Exact checks](check_wilson_measured_patch_dec22.py) cover spectator shifts,
integer placements, exponents, rectangular kinetic errors and repeated
leaf cancellations. They do not test the limiting estimates.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
