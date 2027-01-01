# A depth bound on the error of the reflected current matrices

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. Use the actual massless measure, selected
periods and common increasing history of [Same vacuum](same-vacuum.md).
Here $N$ counts the steps of that history, not the number of sites.
Fix $d$ and finitely many gauge-invariant words $F_i$ of
[Fixed period §1](fixed-period.md) supported strictly in a positive
half of the torus. Take the reflection plane through the midpoint
of a terminal link with the parallel plane half a period away.
A positive distance from both planes is required. Include
current components in both chiralities and arbitrary coincidences
within a word. With the spin lifts and the field-order reflection
of [Plane §§1–2](../overlap_adjoint_20261205/overlap_gram_plane_dec25.md) form
\[
       G_{i l}=\omega_{d,N}((\Theta F_i)F_l).
\]
For every $\alpha<1/80$ with $\alpha>0$ there are positive
semidefinite matrices $B_{d,N}$ on this same list satisfying
\[
      \|G-B_{d,N}\|_{\rm op}\le C_{d,F,\alpha}N^{-\alpha} .           \tag{1}
\]
Here $N$ is sufficiently large after the onset at $d$.
The estimate holds also with the finite translation correction
of Fixed period §3. The rate bounds the distance to a positive
form. It gives no rate of convergence to a selected continuum
matrix. It is useful that we can choose the intermediate
resolution as a function of the cutoff. An arbitrary collection
of fixed-level bounds with unknown growth would not suffice.

## 1. Auxiliary state at the same lattice size

Use the auxiliary integral of Plane (1) with $u=b_N$,
\[
  \widetilde N(F)=\int dU \prod_p W_{\widetilde\beta_{\rm bare}}(U_p)
   \langle\Omega_+,A(F)e^{v_N B/h_N^2}
                   \Gamma(e^{uH(U)})\mathcal P\rangle .              \tag{2}
\]
Here $\mathcal P$ is the onsite pair state, $H$ the Hermitian
Wilson matrix and $B$ the centered mass in that formula.
Order all observable letters to its left. Replacing the
one-particle kernel by an additive mass would in general
change the density, as seen in [the centered conversion §2](../actual_doubled_magnetic_center_chiral_extension_20261231/actual-auxiliary-heat-centered-mass-comparison.md).
Both $v_N$ and the gauge coupling of (2) will be fitted
in this comparison only.

For the full support of the physical plaquette weight, the
positive spectral projection $\Pi$ of $H$ can have variable
rank. On a paired eigenbasis the unfilled plus filled
combination for one eigenvalue $\lambda$ has coefficients
$1,e^{2u\lambda}$. Factoring the larger gives a removal
from the filled pair for $\lambda>0$ and a creation on
the empty pair for $\lambda<0$. The ratio is
$e^{-2u|\lambda|}$ in either case. Thus the scalar removed
is $\exp(u\operatorname{Tr}|H|/2)$ since $\operatorname{Tr}H=0$.
Keep the creation and removal tensors on the actual wedge
as in [Heat §§1–4](../overlap_adjoint_20261205/overlap_gram_heat_dec25.md).

For completeness, let $q=511/512<q_0<q_1<q_2<1$. The
grouping length $m$ of powers of $1-H^2/256$ can be chosen
with $2\sqrt{12}(4m+1)^4q^m<q_0^m$. Extend each such block
radially with the strict margin as in Heat §2. The two
weighted endpoint sums for power $n$ then cost
$C_j(1+n)^{C_j}q_0^n\le C'_j q_1^n$ at the employed orders,
because at most $J_N+3$ blocks are struck. Use Cauchy at
$q_2$ to get exponential decay $e^{-32u\sqrt{1-q_2}}$
for the heat tensors. This absolute extension is used only
to evaluate separated terms of the expansion. At identity
extract each trace constant once. Its short regular difference
costs $C'_j u(1+b_N)^{C'_j}t_N^2$ since every traced linear
term vanishes by color. The longer paths cost
$C'_j u e^{-c'_j b_N}$. At $m'$ failed sites the exponential
cost of the full short traces is at most
$\exp(C'_j u(1+b_N)^4m')$ by assigning every failed trace
once. This uses only a fraction of the gain of
[Bare rows §3](bare-rows.md).

On a hybrid change keep the ordered factor
$e^{-D_{i-1}}e^{D_i}$ of Heat (4), with $D_i$ the quadratic
excitation at the new projection. Differentiating its path
in the common exponential parameter inserts the difference
of the two quadratics conjugated on the left. This has a
read on the changed support. The commutator action on each
letter is bounded by the two endpoint sums above. Hence
all changes at a region $S$ cost at most
$\exp(C'_j|S|e^{-c'_j u})$ in addition to the old change
of reference. On a deleted selection use exactly the full
region and negative reads of
[Deleted tests §§3–6](deleted-tests.md). A term in the
difference still intersects the region, and the coefficient
before the difference uses the bounds on either stored
value. The leftmost excitation uses the initial repaired
projection so that its formal multiplication is exterior.
The separate centered mass stays on the raw list. This
verifies the startup estimates with the extension of
[Physical step](physical-step.md) even at a rank change.

## 2. Transport with the measured constant pair

We specify the uniformity in the step from $s+1$ to $s$.
Use [Step §1](../overlap_adjoint_20261205/overlap_schedule_step_dec26.md) for the scale
data and delays. In particular $M_{i,l}=a_i/a_l$,
$x_s=x+(11/(3\pi^2))\log M_{0,s}$,
$S_s=\exp((\log\log x_s)^2)$, $t_s=S_s/\sqrt{x_s}$,
$w_s=t_s/\sqrt{x_{s+1}}$ and $b_s=\lceil\log^2 x_s\rceil$.
Write $j=J_{s+1}$, $i=J_s\in\{j-1,j\}$ and $L=L_{s+1}=L(j)$.
Use $C_j$ for constants chosen before ratios, $C'_j$ after
ratios but before delay. The estimates of §1 and Bare rows
give startup cost $x_N^{-1} S_N^{K_0(J_N)}$ for the regular
remainder. Take
\[
 W_s=w_s+2^{-(N-s)} x_N^{-1} S_N^{K(J_N)}
\]
with $K$ larger at each index than $K_0$ by enough to pay
twice the polynomial loss of the rough first step times
$L$. This is possible by Step (4) and Physical step §4
before choosing the entrance thresholds. Delay so that
$S_N^{K(J_N)}\le x_N^{1/8}$, $w_s\le x_s^{-7/8}$.
Then $W_s\le 2x_s^{-7/8}$ and $1/2\le W_{s+1}/W_s\le2$.
This uses monotonicity and adjacent comparability of $w_s$
and a single startup exponent for the entire history.

On the trials of Physical step retain the same-type scalar
pair $v_l U_l$ of [Pair §1](../overlap_adjoint_20261205/overlap_gram_pair_dec25.md),
with unit reading in the $h_l^{-2}$ stencil, and use the
raw $B$ at startup. Denote the output reading by $v'_s$.
The two zero-momentum alternating lines in the Weyl spaces
have a common coefficient by reflection and reality,
then by analytic continuation. After removing it on the
identical predicates the projected remainder $A(p)$ has
$A(0)=0$. Differentiating the projection identity on its
two ends puts the derivative in the two zero bands. Full
inversion acts with the same sign at both ends, so the
derivative is odd and vanishes. These zeros use the
actual band at the scale of the input. Use
$\eta=W_s/L+L|v_{s+1}|$. For residual trials of size
$2W_{s+1}$ and $|v_{s+1}|\le2W_{s+1}/L$ we get
\[
\begin{split}
 |v'_s-\lambda_s v_{s+1}|&\le C_j(W_s/L+|v_{s+1}|),
      \qquad \lambda_s=L(h_s/h_{s+1})^2\in[L/4,L],\\
 \|E'_s-v'_s U_s\|+h_{s+1}^2|z_s|+t_s^2|\Delta_s|
        &\le C_j\eta,\qquad
 \|K'_s\|\le C'_j e^{-c'_j S_{s+1}^2}.                            \tag{3}
\end{split}
\]
Here $E',K'$ are the regular and exceptional outputs.
Indeed on the zero remainder at separation $r\le L$ two
end differences against the reverse sum cost
$C_j r^2 L^{-7/2} L^{5/2}$. At $r>L$ the direct bound
plus constant and linear parts costs
$C_j(L(1+r/L)^{J_s-2}+L+r)\le C'_{{\rm pre},j}(1+r)^{J_s-2}/L$
with the last constant depending only on the order.
For the scalar stencil the principal constant is
$L^{-3}$ per child with error $C_j L^{-4}$ by
[Pair §3](../overlap_adjoint_20261205/overlap_gram_pair_dec25.md), including the
first raw step. Summing $L^4$ children and changing units
gives precisely the first line. There is no same-type
internal contraction. The assigned band is taken before
the comparison on the principal set. All changes of
predicate, comparison and repair on the other sets use
the joint marginal and seed sum of Physical step §§2–4,
on the actual common arguments. Mark one inherited occurrence.
Returning it and one other vertex from the small tree balls
to their actual sizes costs at most
$p_s x_{s+1}^{-1/2}(W_{s+1}+|v_{s+1}|)$, with $p_s$ a
Step (4) polynomial. With a forced seed use its spare
exponential instead. Both fit below $W_s/L$. The single
rough residual at startup fits by the choice of $K$.

Apply Physical step §5 with the wave radius there enlarged
to $32C_w C_j\eta/h_{s+1}^2$ or its common upper bound.
The wave stencil and the slope moves are opposite-type.
The fitted wave error with the extra factor $p_s/\sqrt{x_{s+1}}$
fits below $W_s/L$. The sign is still
$\Delta_s=d_{\rm loc}-d_q$. On a failed predicate use the
first power of $t_s$ in the difference of clipped prices
as in [Pair step (4)](../overlap_adjoint_20261205/overlap_gram_step_dec25.md).
The extra hit is bounded by
$5C'_j(1+b_{s+1})^{C'_j} W_s/t_s$ which tends to zero by
$W_s/t_s\le2 x_s^{-3/8}/S_s$. This proves (3) in the
actual prescription. All dependence on trial numbers here
is analytic with the hard tests held.

Fix $v_0=0$ and the physical terminal displacement
$\delta$ of Same vacuum §4. Iterate the two array outputs
of (3), the mass update
$\lambda_s^{-1}(v_s-(v'_s-\lambda_s v_{s+1}))$ at $s+1$
and $c_l+\delta+\sum_{s<l}\Delta_s$ for $\beta_l$.
Normalize the arrays by $W_l$, the mass by
$W_l/(A_{J_l} L_l)$ and the displacement from $c_l$ by
$r_l=x_l/(1+\log x_l)^{30}$. On the ball of radius two
the regular output costs $C_j(1/L+4/A_j)$, the mass costs
\[
       16 A_j/(A_i L_s)+8 C_j(A_j+1)/L
\]
with the first summand absent at $s=0$. First choose $A_j$
so that $4C_j/A_j<1/256$, then choose the ratios for both
neighbors to put every other summand below $1/256$.
The exceptional output is smaller after delay. For the
coupling the sum of bounds on increments is at most
$(r_l-r_0)/256+2^{-(N-l)}x_l^{1/4}\le r_l/64$
by (3), since $C_j/S_s\le(r_{s+1}-r_s)/256$ and
$C_j\le x_s^{1/8}$. Cauchy on unit lines through the
unit ball gives a contraction there, using
$|\delta|<r_0/40$. This is the choice of ratios already
allowed in [the varying reflection fit §§2–3](../overlap_adjoint_20261205/overlap_schedule_reflection_dec26.md).
All choices concern the second prescription and leave the
selected bare action unchanged.

The real fixed points differ only through the startup data
in their defining maps. In the physical one all $v_l=0$
by the charge rule. For their level differences $e_l$ in
the normalized maximum norm take $D=\max_l 2^{N-l}e_l$.
Away from the first two levels at the fine end the local
estimate costs at most $2D/64$ and the cumulative coupling
update at most $D/64$ since $2^{s+1-l}\le1$ for $s<l$.
Thus $D\le\max(4,D/32)$, giving
\[
                       e_l\le4\,2^{-(N-l)} .                        \tag{4}
\]
No conclusion on the relative size of extracted constants
follows from this argument.

## 3. The cost of division as resolution increases

Put $B_t=M_{0,t}$, $V_t=(d/a_0)^4 B_t^4$.
Take $1\le t<N$ and write $f_t=e^{-u_t}\mathcal H_t$
for the probability-reference density before applying the plus
bra, with tildes for (2) and its own removed constant.
Denote the corresponding integrated plus components by $D_t$
and $\widetilde D_t$. For each $\epsilon>0$ we claim
\[
\begin{split}
 D_t^{-1}+\|f_t\|_\infty+\|\widetilde f_t\|_\infty
       &\le e^{C_\epsilon V_t B_t^\epsilon},\\
 \|f_t-\widetilde f_t\|_\infty
       &\le 2^{-(N-t)}e^{C_\epsilon V_t B_t^\epsilon}.              \tag{5}
\end{split}
\]
The first term uses the physical onset at $d$. Indeed
$-\log D_t\le C V_0+\sum_{l<t} C'_{J_{l+1}}
 (1+\log x_{l+1})V_l$ by Same vacuum (6) and
Physical step §5. In this sum $x_l=O(1+\log B_t)$,
$\sum_{l\le t}V_l\le 2V_t$. Every fixed finite power of
the local constants needed per site, including the stationary
rates and their reciprocals, is $O_\epsilon(B_t^\epsilon)$
by the delay of Step (3)–(4). This proves the first estimate
on $D_t$.

For the two kets work over the same Haar and tag probabilities.
The reference wedge has norm one. Projected Clifford letters
are contractions. The exponent of the ordinary graph is
bounded by its absolute root sum and that of the clipped
gauge part by $C'_{J_t}(1+x_t)V_t$, as in
[Small boxes (1)](../overlap_adjoint_20261205/overlap_division_small_dec24.md).
Here the graph and stationary gauge sums use their exponential
kernel bounds with no dependence on the finer fitted couplings.
Drop disjointness after taking moduli on the remaining packing.
This costs at most $\exp(C'_{J_t} V_t)$ by (3), including
the constant pair. The projection changes and gauge transports
are taken on the very same arguments for the two arrays.
For a difference telescope the exponential series or the
packing, distinguishing one array, pair or coupling.
This costs the same exponential times
$C'_{J_t}(1+x_t)V_t e_t$. Enlarging the constants in
the exponential gives (5). This estimates full kets even
where their plus component vanishes.

Whenever $2^{-(N-t)}e^{2C_\epsilon V_t B_t^\epsilon}<1/2$,
the integrated $\widetilde D_t$ is within half of
$D_t>0$, hence positive by reality. Subtract the two
quotients, bounding the difference of the denominators by
the second line of (5). We obtain
\[
 \|f_t/D_t-\widetilde f_t/\widetilde D_t\|_\infty
       \le 2^{-(N-t)}e^{C'_\epsilon V_t B_t^\epsilon}.              \tag{6}
\]
Use the **physical** start at $T=t$ on both sides in
the sense of Fixed period §3. Its operator norm grows
at most polynomially in $B_t$ for a fixed list at fixed
$d$. In fact the single root bound for each subset $I$,
including the stencil on the compact arguments, is
$C_I B_t^{(w_I-4)_++1}$ by Fixed period (2) and the
finite stencil of [Products §4](../overlap_adjoint_20261205/overlap_schedule_products_dec26.md).
One may enlarge the exponent by a fixed amount for
additional physical derivatives. There are $V_t$ sites.
For each pending scalar from level $l<t$ count at most
$C(1+n)^4 V_l$ roots at cover $n$, with the Taylor
polynomial evaluated on bounded lifts, and sum with
the exponential cover weight. The resulting sum over
$l$ is bounded by $C_{I} V_t B_t^{(w_I-4)_++1}$.
The number of blocks of a partition is at most the
fixed number of labels. This proves the assertion and
allows absorbing the operator cost in (6). No finer
start is evaluated in the heat prescription.

The physical replacement of $T=N$ by $T=t$ costs
$C_{d,F} B_{t-1}^{-1/20}$ by Fixed period §3 on the
**combined** list. Thus, provided the retained heat
form is positive, the total error is bounded by
\[
   C_{d,F}B_{t-1}^{-1/20}
    +2^{-(N-t)}\exp(C_{d,F,\epsilon} B_t^{4+\epsilon}).            \tag{7}
\]
Choose $20\alpha<a<1/4$ and $\epsilon>0$ so small that
$a(4+\epsilon)<1$. Use the last $t$ with $B_t\le N^a$.
It tends to infinity and is $O(\log N)$. Since each
of $L_t,L_{t+1}$ is $N^{o(1)}$ by Step (3) at the
coarser end of its step,
$B_{t-1}> N^a/(L_t L_{t+1}) = N^{a-o(1)}$.
This proves the smallness condition for (6) and the
rate in (1) from (7). On any fixed matrix the operator
norm costs at most its size times the largest entry.

## 4. Positivity for the retained comparison

Take $t$ as in §3. The support of the retained stencil
enlarges each profile by at most $C_F b_t a_t$, tending
to zero. Subtractions crossing the two halves vanish by
diagonal locality. Since the initial margin is positive
we may still guard by $8 b_t$ layers at both planes.
At the transfer to $l+1$ the remaining number of layers
is at least $8 L_{l+1} b_l-b_l\ge8b_{l+1}+2$ by delay,
allowing the ranges of the actual draws and both ends
of each bond. Conditional on the next finer links the
two half-words therefore integrate independently as in
[Buffer §2](../overlap_adjoint_20261205/overlap_gram_buffer_dec25.md). This applies
to the *unexpanded* transfer. Shared choices within
a half are integrated only once. The guard does not
truncate the Wilson evolution in (2).

Let $H_I$ denote the source coefficient with external
variables on the left and $b$ the number of odd labels
in $I$. With $\Theta_p$ the multiplicative antilinear
reflection of Plane §2 and $R$ reflecting each label,
\[
 \Theta_p H_I=\mathrm i^b H_{RI},\qquad
 A_I=\mathrm i^{b\bmod2}H_I,\qquad
 A_{\Theta I}=\mathrm i^{b\bmod2}\Theta_p A_I .
\]
On each label use the internal reversal
$(-1)^{k(k-1)/2}=\mathrm i^{k-(k\bmod2)}$ on $k$
spinors. Transport paths, signed coordinate orders
and the radial stencil inverses commute with reflection.
In particular on the law of Deleted tests use the
same signed permutation for the predictor, the
changed endpoint frame and all the stored decisions.
The central site, short criterion and Taylor order are
preserved. Thus the formula on singletons propagates
to the subtraction on each subset by multiplication
and composition. The last identity uses reversal of
the whole list. On disjoint halves the sign
$(-1)^{b_I b_J}$ in $H_{I,J}$ gives $A_{I,J}=A_I A_J$.

At the two negative boundary rows make the Haar changes
setting the crossing links to identity. They preserve
the half-operators by gauge covariance. The temporal
holonomy remains on the other links. Write
$[Y,Z]_q=\mathrm i^q(\Theta_pY)Z$ for equal parity $q$.
In the generator $d\Gamma(H)$ the interior terms are
reflected partners, since the compressed diagonal trace
vanishes. For each boundary channel use
$v=(1\mp\gamma_4)e_\lambda/2$ at entry and exit respectively.
The crossing term is the sum of
$[a(v),a(v)]_1+[a^\dagger(v),a^\dagger(v)]_1$ on these
rows. Indeed these are the two hopping terms of Plane
(4) with the second sign supplied by the antiperiodic
seam. The centered mass and the onsite preparation have
separate even reflected factors, as in Plane §3.

At step size $r=u/m$ take the two interior evolutions
and one factor $1+r C_b$ at each boundary with $C_b$
the indicated channel sum. Products of brackets give
the bracket of the products, since interchanging opposite
halves costs $(-1)^{qq'}$. Each chosen channel has
$\sqrt r$ on each side. The filled plus state factors
and only terms with even final half parity survive,
including odd words with odd total crossing count.
Every cut-face weight is a Gram kernel by
[Gauge weight §2](../overlap_adjoint_20261205/gauge_weight.md), the tensor product
of the collar inner product and the Wilson power series
with nonnegative coefficients. Integrate each half
against its own interior Haar measures. Summing over
the two channel strings gives a positive Gram matrix
at each $m$. The evolution error at fixed lattice and
$u$ is $O(mr^2)$ by telescoping on the compact link
space, so its limit is positive. Proper signed axis
permutations give the other planes with the same four
spin signs. This proves the positivity needed in (7)
after the single positive division of §3.

Finally enlarge the matrix to all subwords. Write
$D=P_N\log Z-\log Z$ as in Fixed period §3. Its
coefficients are bounded uniformly at fixed $d$ on
the compact orbit of the given profiles. Only even
subsets contribute and every mixed coefficient of
$D$ between halves vanishes. Complex conjugation on
reversed subwords follows from the reflection formula
above and the permutation of translation classes.
Consequently multiplication by $e^D$ acts by the
congruence of [Translations (8)–(9)](../overlap_adjoint_20261205/overlap_schedule_translations_dec26.md)
already at the cutoff. Its uniformly bounded matrix
preserves the order of the error in (1). This completes
the proof. The constants in this rate have not been
made uniform in $d$.
