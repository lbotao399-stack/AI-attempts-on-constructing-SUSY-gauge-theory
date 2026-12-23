# Spatial averages of powers of the magnetic energy in one Wilson half-step

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270).
Wilson–Majorana C14, C18 and D02. Li Botao, operator.
OpenAI Codex GPT-6 /root, 23 December 2026 UTC.
Use the [physical Wilson cube](wilson_slice_target_dec23.md) through
**8d316180969490009d66e99c4423d7c06686c669**. Here we allow
$\beta/\log N$ in any fixed compact positive interval, on every
sufficiently large $N$. Work in the original spatial centering of
[the local field](wilson_slice_local_dec23.md).

## 1. A small operator after one half-step

Write $G=B^{1/2}K^{1/2}$ on Gauss invariants, so
$GG^\dagger=T'$ and $\|G\|_{2N}=Z_1^{1/(2N)}$, with unnormalized
Schatten norms. In a cube of $M$ consecutive spatial sites per
axis, $8\le M\le N$, let $E_f=1-\operatorname{tr}_{\mathbf2}U_f/2$
be the deficit of an internal elementary spatial face. Count each
face at most once. For fixed integer $k\ge1$ and sufficiently large
fixed $A_k$ let $P$ multiply by the indicator of
$$
          \sum_{f\ {\rm faces}}(\beta E_f)^k\le A_k M^3 .
$$
With $M\ge\beta$ the following bounds hold:
$$
 \boxed{\displaystyle
 \frac{\|(1-P)G\|_{2N}}{\|G\|_{2N}}
 \ \le\
 \begin{cases}
    e^{-c M^3} & k=1,\\
    e^{-c_k M^3/\beta^{k-1}} & k\ge2,\quad
                       M^3\ge C_k N^2\beta^{k-1}.
 \end{cases}}                                                       \tag{1}
$$
Either half can be used by adjunction. For $k=1$ and $M\le N/16$
apply [local pressure (1)](wilson_local_pressure_dec20.md),
blob **649d4ab531e6b71d27bce8c1fa1363beb4fdc1d1**, with no
static pairs, all selected face weights equal to a small constant
and all kinetic weights zero. The logarithmic cost is at most
$C(M^3+\beta M^2)$. On the bad set subtract the weight times
$A_1 M^3$ by multiplying on the left by the inverse exponential.
For $M>N/16$ use [spread pressure (1)](wilson_spread_pressure_dec19.md),
blob **06e9ae5725a4c14ae0eba28c8910e094da255aa0**, at cost
$C(M^3+N^2)$. The second case of (1) requires a different tilt.

## 2. A high moment in the original signed pressure

For $k\ge2$ let $\theta=1/[8(2\beta)^{k-1}]$.
For $0\le z\le2\beta$,
$$
       0\le (e^{2\theta z^k}-1)e^{-z/2}
          \le2\theta z^k e^{-z/4}\le C_k\theta .                    \tag{2}
$$
Fix one orientation and the offset-one origins in the unequal
spatial slabs of [all periods §2](../joint65_20261211/wilson_all_periods_dec12.md),
blob **8440d56b7047d69a404e39a63de49972ff562650**. For any subset
$S$ of these origins in the cube put
$H_S=\theta\sum_{f\in S\ {\rm faces}}(\beta E_f)^k$.
Then
$$
 \log\frac{\|e^{H_S}G\|_{2N}}{\|G\|_{2N}}
                       \le C_k(N^2+\theta |S|).                     \tag{3}
$$
Indeed the power $2N$ of the numerator inserts the same
$e^{2H_S}$ at every one of the $N$ time slices. Expand in
subsets $A$ of these $N|S|$ spacetime faces, using the factor
$e^{2\theta(\beta E_f)^k}-1$ at selected faces. Apply all
periods (4) with its $n=2\lfloor N/8\rfloor$ slabs in each
direction. The marks here are bounded at fixed cutoff, real
and invariant under reversal. They are strictly inside the
three spatial slabs and can occupy every time in a temporal
slab. Thus all the parity, adjoint and period statements of
that proof apply. For a replicated cell $b$ with $k_b\ge1$
selected times and replicated volume $V_b$, the absolute bound
before taking the $1/n^4$ power is
$$
               Z_{4,b}\,e^{C V_b}(C_k\theta)^{k_b n^4}.
$$
In fact each distinct marked face spends half its own gauge
action by (2). The remaining action is at least half the
full Wilson action. Use the same oriented Pfaffian upper
bound, canonical lower bound and pure gauge comparison as
in all periods §2. An empty cell gives $Z_{4,b}$ exactly.
Since $V_b/n^4\le5^4$ and
$\sum_{b\ {\rm cells}}k_b=|A|$, the extra $e^{C V_b}$ factors
cost at most $e^{C'|A|}$ after taking the powers. The base
partitions together cost at most $Z_1 e^{C N^3}$ by the
surface estimate there. Consequently the original trace ratio
is at most $e^{C N^3}(1+C'_k\theta)^{N|S|}$.
Taking the $2N$th root proves (3). The purely positive
comparison was used only for the replicated factors.

In each spatial axis the gaps in that offset list are four
or five. Its translates by $0,\ldots,4$ cover all sites,
including across the seam. Assign every face to just one
of the at most $3\cdot5^3$ orientation and translate lists.
If $1-P$ occurs, one list exceeds $A_k M^3/(3\cdot5^3)$.
Partition the failure event by the first such list. For the indicator $Q_S$ of
each such piece the ideal property gives
$$
 \|Q_S G\|_{2N}
 \le \|Q_S e^{-H_S}\|_{\rm op}\|e^{H_S}G\|_{2N}
 \le e^{-\theta A_k M^3/(3\cdot5^3)}\|e^{H_S}G\|_{2N}.
$$
Use (3) on the remaining norm.
Choose $A_k$ large relative to the constants in (3) and use
the size condition of (1). The finite sum over pieces is
absorbed by decreasing $c_k$. This proves (1).

## 3. Joint coherent insertions

For the [local covectors](wilson_slice_local_dec23.md) with
growth at most degree $k$, the identity
$|x_f|^2=\beta(1-q_{0,f}^2)\le2\beta E_f$ implies
$$
         |h|^2\le C_k\left(1+
                \sum_{f\ {\rm patch}}(\beta E_f)^k\right).
$$
Take spatial weights of modulus at most $a^{3/2}$, with all
patches inside the cube and $aM$ bounded. Each face is used
by a bounded number of translated patches. Thus on $P$ the
full spatial row has bounded counting norm. On $1-P$ it
has norm at most $C_k(1+\beta)^{k/2}$. The corresponding
bounds for a gauge scalar of growth at most degree $2k$,
with weights of modulus at most $a^3$, are $C_k$ and
$C_k(1+\beta)^k$. They hold also for a mixed contact of two
covectors, with the original spin contraction. Constants
allow any fixed finite family of patches and function bounds.

For any given time assignment group all factors on one
slice in the single coherent integral. The norm at fixed
links costs at most a constant per gluino times its spatial
counting norm, and the modulus of each scalar, by [joint
odd blocks (1), (3)–(5)](wilson_joint_odd_blocks_dec14.md).
The trace has one $G$ and one $G^\dagger$ for each time.
On an assignment with $p$ elementary rows and $q$ scalar
factors, replacing every occupied slice by its restriction
to $P$ changes the normalized trace by at most
$$
 (p+q) C^{p+q}(1+\beta)^{k(p/2+q)}
                 \frac{\|(1-P)G\|_{2N}}{\|G\|_{2N}} .               \tag{4}
$$
Telescope over times. In the changed term attach $1-P$
to the adjacent $G$, use (1) on it and Hölder with all
$2N$ halves. In particular (4) never takes a pointwise
absolute value of a four-dimensional Pfaffian. Restricted
readings cost at most $C^{p+q}$. A mixed pair counts as
one scalar for this estimate. Factors $a$ for each
independent time integration are still outside these bounds.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
