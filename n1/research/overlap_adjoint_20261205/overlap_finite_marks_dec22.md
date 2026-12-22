# Power decay of the complete massless terminal error against a finite number of fine marks

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205. Adjoint overlap C14 and C18 at D01 and D02.
Human operator Li Botao. OpenAI Codex GPT-6 /root, 22 December 2026 UTC.
Input main **7380f4258970fd0b880a156534d7473506b79ac2**.
Output in **n1/research/overlap_adjoint_20261205**.
The first missing estimate addressed here is an integrated decay
bound for the original massless source error without a restriction
on gauge histories. Its comparison integral will still need an
estimate in original vacuum units.

## 1. Unrestricted bound

Keep [the November half overlap](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Lattice/Overlap.lean#L14-L64),
the [thermal adjoint measure](gauge_weight.md) at
**b48862a87ad76d1e70707bb647f582671a73238f**,
the [terminal words](terminal_normalization_equivalence.md) at
**ef6705e3d242dbf45e254e813260a56b1f1575b1** and the
[measured terminal tree](overlap_measured_terminal_dec22.md) at
**fe21123b4ea167a220ef317f23ec72a7a1a2b8ca**.
Use $N=32b$, $b=3^i$ with $i\ge1$, $V=N^4$, $\beta/\log N$
in a compact positive interval, periodic links and spatial spin,
antiperiodic time spin and one full adjoint Majorana. With
$D$ massless, $C$ the charge matrix and $Q=Q_b$ the original
transported coisometry, put
$$
 \begin{gathered}
 r=12\cdot32^4,\qquad c_b=(1-b^{-1})/2,\qquad t=(bc_b)^{-1},\\
 p_0=\operatorname{Pf}(CD),\qquad
 T_b=c_b^{r/2}\operatorname{Pf}(C[D+tQ^T Q]),\\
 d\mu_\beta=w\,dU,\qquad
 Z_0=\int p_0\,d\mu_\beta,\qquad Z_T=\int T_b\,d\mu_\beta .
 \end{gathered}
$$
Here $dU$ is probability Haar and $w$ the whole gauge product.
Use the undivided terminal coefficients $I_J$ including their
blocking noise. The comparison $I_{J,\mathrm{contact}}$ uses
just the covariance $-c_b C^{-1}$ on terminal rows. Take the
supremum over ordered lists $J$ of at most $r$ unit rows, also
allowing a common gauge spectator of modulus at most one.

Use [the mass formula](spectral_mass.md) at
**a810a09999f758d7e4cd4db668409fff03e6bf27** and
[the three-level compensation](compensated_physical_mass.md)
at **c8286a28a32efaaf27dea29e584696cce21b4e19**.
Order the squared fine singular values by quartets
$0\le v_1\le\cdots\le v_{3V}\le1$. Nonreal pairs have even
multiplicity and the kernel dimension is divisible by four on
this untwisted domain. The remaining unit slots also form quartets.
For $0<z\le1/\sqrt3$ set $y=z^2(1-v)$ at one quartet,
$$
 \begin{aligned}
 g_z(v)&=\frac{(v+y)^3(v+3y)}{(v+2y)^3},
 &g_z(v)-v&=\frac{y^3(2v+3y)}{(v+2y)^3},\\
 G_3(z)&=\prod_{\substack{i\\\mathrm{fine\ quartets}}}g_z(v_i)
          =p_z^3p_{\sqrt3z}/p_{\sqrt2z}^3,\qquad
 &p_z&=\operatorname{Pf}(C[z+(1-z)D]).
 \end{aligned}                                                       \tag{1}
$$
For an integer $s\ge0$ keep the terms with at most $s$ marked
quartets in the expansion about $p_0$,
$$
 H_s(z)=\sum_{\substack{A\ \mathrm{sets\ of\ fine\ quartets}\\|A|\le s}}
    \prod_{\substack{i\in A\\\mathrm{marks}}}(g_z(v_i)-v_i)
    \prod_{\substack{i\notin A\\\mathrm{unmarked\ quartets}}}v_i .
                                                                    \tag{2}
$$
In particular $p_0\le H_s(z)\le G_3(z)$ at every field.
The comparison masses enter only in the estimates.

At $m=N^{-1-1/(16r)}$, for all sufficiently large $N$,
$$
 \boxed{\begin{aligned}
 \int\sup_J|I_J-p_0 I_{J,\mathrm{contact}}|\,d\mu_\beta
       &\le C_r N^{-1/60}\int H_{r/2}(m)\,d\mu_\beta ,\\
 \int |T_b-c_b^{r/2}(1+rt/2)p_0|\,d\mu_\beta
       &\le C_r N^{-1/53}\int H_{r/2}(m)\,d\mu_\beta .
 \end{aligned}}                                                     \tag{3}
$$
No spectral event, tree test, topological restriction or
change to the source integral occurs in (3). The right sides
use the same gauge field in every factor of (1)–(2).

## 2. Charge congruence and the loss of fine slots

Write $\mathcal R_z=(D^\dagger D+z^2)^{-1}$ and
$L_z=t\|Q\mathcal R_z^{1/2} Q^T\|$.
By [the sharp scalar bound (2)](compensated_mass_sharp_constants.md)
at **405dc298829f71401c4d0caa827c6a91deb9459b**,
$$
  \max(v,3(v+y)/8)\le g_z(v)\le v+3y/8\le1 .
$$
Take a summand with $2l$ physical mean rows $b^{-1/2}f Q$,
$1\le l\le r/2$, in the expansion after integrating the noise.
Here $f$ is any unit terminal row. Let $W_l$ be the supremum
of the modulus of this fine insertion over these rows, before
multiplication by the noise coefficient, which has modulus
at most one. For $d=\lceil l/2\rceil$,
$$
 \boxed{\displaystyle
 W_l\le C_r L_z^l
      \prod_{\substack{i\le d\\\mathrm{first\ quartets}}}g_z(v_i)
      \prod_{\substack{i>d\\\mathrm{remaining\ quartets}}}v_i
      \le C_r L_z^l G_3(z).}                                        \tag{4}
$$
In fact use the positive change of variables
$S=g_z(D^\dagger D)^{-1/4}$ on the fine Majorana columns.
Since $D^TC=CD$ and $D^\dagger D=(D+D^\dagger)/2$ with
$D^\dagger=\Gamma D\Gamma$ and $\Gamma^T C=C\Gamma$,
one has $S^TC=CS$. The charge form becomes $CD S^2$ with
singular values $\sqrt{v_i/g_z(v_i)}$ four times each.
The Berezin multiplier is $(\det S)^{-1}=G_3(z)$.
Each changed row has squared norm at most $C L_z$ since
$v+y\ge(2/3)(v+z^2)$ and $b^{-1}=c_b t$.

Orthonormalize the changed rows by a unitary column
change, paying at most the product of the row norms by
the Gram inequality. Dependent rows give zero. The
remaining Pfaffian is on $12V-2l$ slots, so its modulus
is at most the square root of the product of that many
largest singular values of $CD S^2$, by compression and
the determinant identity. With $u=y/(v+y)$ one has
$$
 q_z(v)=1-v/g_z(v)=u^3(2+u)/(1+2u).
                                                                    \tag{5}
$$
This increases in $u$ on $[0,1]$, so the smallest singular
values correspond to the smallest $v_i$. Discard at most
$4d$ slots instead of $2l$ using contractivity. This proves
(4), including exact zeros, with no massless inverse.

## 3. Paying for a large trace with a fixed number of marks

Allow fixed exponents $0\le\delta<\rho<1/6$ and any fixed
integer $s>d$. Take $m=N^{-1-\delta}$ and
$\mu=N^{-1-\rho}$. The expected mark count at fixed $U$ is
$$
                 S_\mu=\sum_{\substack{i\\\mathrm{fine\ quartets}}}
                                      q_\mu(v_i).
$$
Indeed (2) divided by $G_3(z)$ is the probability of at most
$s$ successes in independent Bernoulli trials of probabilities
$q_z(v_i)$. This statement also holds at deterministic successes.

On $S_\mu\le s-1/8$, Markov and monotonicity give
$$
                G_3(\mu)\le C_s H_s(\mu)\le C_s H_s(m).             \tag{6}
$$
On $S_\mu\ge s-1/2$ one has instead
$$
       W_l\le C_{r,s} N^{l\delta-2(\rho-\delta)(s-d)}H_s(m).         \tag{7}
$$
To see the gain, $(g_z(v)-v)/z^2$ is nondecreasing in $z$.
After taking out $1-v$, the derivative of
$y^2(2v+3y)/(v+2y)^3$ in $y$ is
$vy(4v+5y)/(v+2y)^4$. Hence on the tail $i>d$ with $v_i>0$,
$$
             (g_m(v_i)-v_i)/v_i\ge(m/\mu)^2 q_\mu(v_i).
$$
A zero in that tail already forces $W_l=0$ by (4).
Otherwise retain in (2) every choice on the first $d$
quartets and exactly $k=s-d$ tail marks. The elementary
symmetric sum of order $k$ of the tail probabilities is
at least
$$
                 \frac1{k!}
                 \prod_{\substack{0\le j<k\\\mathrm{successive\ choices}}}
                                (k-1/2-j)>0 .
$$
In fact the tail sum starts at $k-1/2$ or higher and each
distinct choice removes at most one. Sum over ordered
choices and divide by $k!$. Insert the resulting lower
bound for (2) in (4) at $z=m$ with $L_m\le t/m\le C N^\delta$.
This proves (7). The two regions overlap, leaving room for
smooth cutoffs.

## 4. Angular estimate in the smaller comparison integral

Use the link metric and auxiliary sampling of
[measured metric (1)–(6)](overlap_measured_metric_dec22.md)
at **bcf7b59f8f281691902f2d72a39bce4c278d31b8**.
In particular $B_e$ is the summable exponential multiplier
at the endpoints of edge $e$ and
$s_f=\operatorname{Tr}(U_f)/2-\cos(4\arcsin(1/480))$
is the face margin. At one fixed origin $o$ let
$B_{\mu,o}(R)$ be the maximum number of sites in a
radius $R$ ball over centers in the fine transport trees
for that origin alone. Write $B_\mu=B_{\mu,0}$ for the
actual unshifted terminal grid throughout (8). No maximum
is taken over translated origins. Use link lengths $1/d_e$
in both directions,
$$
 d_e=1+\beta+\operatorname{Tr}(B_e^2\mathcal R_\mu)
        +\sum_{\substack{f\ni e\\\mathrm{incident\ faces}}}s_f^{-3}.
$$
For every $\epsilon,B>0$, on $S_\mu\le s-1/2$ except on
a set of $G_3(\mu)d\mu_\beta$ measure at most
$C_{\epsilon,B,s} N^{-B}\int H_s(m)\,d\mu_\beta$,
$$
 L_\mu^6
 \le t^6\|Q\mathcal R_\mu^{3/2}\|_{\rm HS}^2
 \le C t^6 N^\epsilon b^{-4}B_\mu(N^\epsilon)
                                  \operatorname{Tr}\mathcal R_\mu^3 .
                                                                    \tag{8}
$$
The first inequality is spectral Jensen on a unit vector
$Q^T f^\dagger$ attaining the norm. We give the density
and support argument for the second, since the top law
of measured terminal (2) cannot be substituted here.

### Smooth cutoffs for the actual mark count

Let $K=\Gamma D+\mathrm i\mu$ and
$K_j=\Gamma D+\mathrm i\lambda_j$ where
$\lambda_j=\sqrt{j}\mu/\sqrt{1-j\mu^2}$ for $j=1,2,3$.
The identity
$$
  D_{\sqrt j\mu}^\dagger D_{\sqrt j\mu}
               =(1-j\mu^2)K_j^\dagger K_j
$$
writes $\log G_3(\mu)$ as a constant plus a fixed linear
combination of $\log|\det K_j|$. For all three,
$K_j^{-1}K_j^{-\dagger}\le\mathcal R_\mu$.
Consequently the chain and two-endpoint proof of measured
metric §2 gives at every order $a\ge2$ a bound
$C_a\|z\|_d^a$ for its logarithmic derivatives along raw
link velocities $z$, where $\|z\|_d^2$ is the sum of
$d_e|z_e|^2$ over positive links. Both differentiated
resolvents and determinants use these same endpoint bounds.

Also
$$
 \begin{aligned}
 \mu^6\operatorname{Tr}\mathcal R_\mu^3
       &\le C(S_\mu+V\mu^6),\\
 |\partial_z^a S_\mu|&\le C_a(S_\mu+V\mu^6)\|z\|_d^a\qquad(a\ge1).
 \end{aligned}                                                       \tag{9}
$$
For $v\le1/2$ use $u\ge\mu^2/[2(v+\mu^2)]$ and $q_\mu\ge u^3$
in (5). For $v>1/2$ the trace summand is bounded by $8\mu^6$.
For the derivatives use the positive operator $U_\mu$ with scalar value $u$ in (5),
$$
 U_\mu=\frac{\lambda_1^2 K_1^{-1}K_1^{-\dagger}-\mu^2 1}{1-\mu^2},
 \qquad S_\mu=\tfrac14\operatorname{Tr}
                  [U_\mu^3(2+U_\mu)(1+2U_\mu)^{-1}] .
$$
At unit velocity keep one inverse in each differentiated
$K_1^{-1}$ in Schatten norm of order six. All other factors
are bounded by the chain estimates for
$K_1^{(a)} K_1^{-1}$ and their adjoints. Thus, for $a\ge0$,
$$
 \|\partial_z^a U_\mu\|_3
       \le C_a\big[(\mu^6\operatorname{Tr}\mathcal R_\mu^3)^{1/3}
                                      +\mu^2 V^{1/3}\big].
$$
Here the subscript denotes the Schatten norm. The same
derivatives in operator norm cost $C_a$ by
$\|K_1^{-1}\|\le\mu^{-1}$, and all derivatives of
$(1+2U_\mu)^{-1}$ cost $C_a$ as well. Apply Schatten Hölder
to the first three factors in the trace. This gives (9),
also for commuting mixed motions by polarization. In
particular a displacement of vanishing initial length
from $S_\mu\le s-1/2$ stays below $s-1/4$ by integration
of (9) and metric stability. A smooth cutoff equal to one
through $s-1/2$ and zero from $s-1/4$ onward has the
required bounded derivatives in this metric.

### Integration at fixed samples

Use $H$ for the conditional Gaussian density of measured
metric (2), integrating to one at every field. At fixed
samples the required density is now simply
$$
                            p=w G_3(\mu) H .
$$
Use [measured tree §§2–4](overlap_measured_tree_dec22.md)
at **d633cab6db616c5c2b8ad72a3cd60221a7cbdff7**,
with sampling conditions (4) of measured metric,
the same heavy chains, levels, three residue classes,
triangular Haar motions and slope cutoffs. The change
of density removes the entire spectral window argument
and the factor $F$ in measured tree §3. Here are the
needed replacements in detail.

Reduce $\epsilon$ to at most one and take $R=N^{\epsilon/4}$,
$\Lambda=N^{-\epsilon/32}$ and $0<8u_*<\epsilon/32$.
Every selected angular velocity has norm at most
$C R^{-1/2}$ by measured tree (3), in the true metric
on the sample bounds and fixed relaxations. Along
each commuting motion, all fixed mixed log derivatives
of $p$ of order $a\ge2$ cost $C_a\Lambda^a$ there
using the preceding determinant bound, measured metric
(5), and the same cubic face bounds. The mark and
sample cutoffs have this bound for $a\ge1$ on their
common support. A single displacement of magnitude
$N^{4u_*}$ stays inside a fixed relaxation on starting
from the sample bounds and $S_\mu\le s-1/2$.

If even one angular slope $|\partial_i\log p|$ exceeds
$N^{-3u_*}$ on this starting set, displace that angle
by $N^{4u_*}$ with the favorable sign. The increase
of $\log p$ is at least
$N^{u_*}-C\Lambda^2 N^{8u_*}$. Each signed change
preserves $dU$ at fixed samples. Its image has
$S_\mu\le s-1/4$, so integrating there costs at most
$C_s\int H_s(m)d\mu_\beta$ by (6), after integrating
the samples. Summing the polynomially many choices
of index and sign gives every requested inverse power
in these units. Sample failures on the starting mark
event are equally negligible by their uniform conditional
probability and (6).

Multiply the sample and mark cutoffs by the smooth
maximum cutoff of measured tree (5) for both signs
of $N^{3u_*}\partial_i\log p$ on all the moving indices,
one up to the initial threshold and vanishing before
twice that threshold. Its derivatives cost powers of
$\log N$ times products of $C_jN^{3u_*}\Lambda^{j+1}$
at positive orders $j$. Therefore the combined cutoff
$\chi$ equals one on the retained set and satisfies,
with $\mathcal E$ the relaxed support and each fixed
derivative order $j\ge0$,
$$
 \begin{aligned}
 |\partial_i^j(\chi p)|&\le C_j N^{-ju_*}\mathbf1_{\mathcal E}p,\\
 \int_{\mathcal E} p\,dU\,dg\,du&\le C_s\int H_s(m)\,d\mu_\beta .
 \end{aligned}                                                       \tag{10}
$$
Here $g,u$ denote the column and face samples. The
second inequality uses the retained mark cutoff and
(6). For each fixed sample the face cutoffs keep the
support away from its boundary. Differentiation is
only on the Haar fibers, with the tree partition fixed.

For clarity, use the row of $QK^{-3}$ and the
normalization $\Theta=b^{-4} n\operatorname{Tr}
\mathcal R_\mu^3$ of measured terminal §2. Here $n$
is the maximum size of one of the assigned sets in
the selected group. Each restricted row has norm
at most $b^{-2}\sqrt n\|E_i K^{-3}\|_{\rm HS}$,
where $E_i$ projects on that set. The sum of these
squared costs is at most $\Theta$ by disjointness.
The derivatives of the trace in $\Theta$ are bounded
relatively by $C_j\Lambda^j$ by keeping one inverse
in Schatten norm six in each of the six factors.
An inverse cube costs at most $C_j\mu^{-3}\Lambda^j$
at order $j$. The moment calculation of measured tree
§4 now uses (10) with no discarded pairs. In a fixed
moment an index occurring just once supplies a frequency
of modulus at least one. Integrate by parts in that
angle. Each derivative gains $N^{-u_*}$ against (10)
or the stronger $\Lambda$ on the other factors.
All losses from $\mu^{-1}$, $\Theta^{-1}$, sites
and assignments are fixed powers of $N$ independent
of the number of integrations. Assignments with no
singleton sum to at most a constant times the matching
power of $\Theta$, by the squared costs. The root
group has this bound deterministically. Thus every
fixed moment of the squared row norm divided by
$\Theta$ for a group costs at most a constant times
$\int H_s(m)d\mu_\beta$ against $\chi p$.

Use a sufficiently high moment at threshold
$N^{\epsilon/2}$, then sufficiently many integrations.
On the retained sample set $n\le B_\mu(N^\epsilon)$
by the chain distances. The $C(1+\log N)$ groups,
the fixed rows, and Cauchy–Schwarz cost at most
$C_r(1+\log N)^2$ in the final bound. Absorb this
in the remaining exponent. Marginalizing the samples
and using $\|QK^{-3}\|_{\rm HS}=
\|Q\mathcal R_\mu^{3/2}\|_{\rm HS}$ proves (8).

## 5. Returning to one fixed physical origin

For any $\xi>0$ put
$$
               a=\frac{38+6\rho}{39},\qquad
               4(1-a)=\frac{4-24\rho}{39}.
$$
Then
$$
 \int_{S_\mu\le s-1/2} L_\mu^6 G_3(\mu)\,d\mu_\beta
       \le C_{\xi,r,s} N^{-4(1-a)+6\rho+\xi}
                                      \int H_s(m)\,d\mu_\beta .      \tag{11}
$$
To prove this first omit fields where the sum of $1/s_f$
over all faces exceeds $C_0 V\log N$. The omitted
$G_3(\mu)$ integral costs at most $e^{-V} Z_0$ for
large $C_0$. Indeed divide both integrals by
$e^{6\beta V}$. By [the collar integral (1)](overlap_collar_rotations_dec20.md)
at **ba8a4f4d97f1eb172060d15c3628e468d742a527**
the remaining gauge factors are bounded by $C e^{-c/s_f}$,
since the margin is comparable to the angular deficit
near the boundary. Also $G_3(\mu)\le1$. For the lower
bound on the divided $Z_0$ require all $4V$ links within
$c_0/N$ of identity. Each Haar volume is at least $cN^{-3}$,
the divided face factors are bounded below by a positive
constant, and $\sigma_{\min}(D)\ge1/(2N)$ by the free
thermal gap and the norm perturbation in
[the massless pressure proof](massless_relative_pressure.md)
at **777dfc5251be59316e85106afe00d310b7b64253**
with $c_0$ sufficiently small. This gives the required
lower bound $e^{-C V\log N}$. The omitted fields and
the exceptions of (8) can now use $L_\mu\le C N^\rho$.

On the retained mark event (9) gives
$$
 \operatorname{Tr}\mathcal R_\mu^3\le C_s N^{6+6\rho},
 \qquad
 \operatorname{Tr}\mathcal R_\mu\le(12V)^{2/3}
    (\operatorname{Tr}\mathcal R_\mu^3)^{1/3}
                   \le C_s N^{4+2/3+2\rho}.
$$
As the squared endpoint multipliers sum to a bounded
operator over positive links, concavity and bounded
face incidence give, on the two retained scalar events,
$$
 \sum_{\substack{e\\\mathrm{positive\ links}}} d_e^{1/3}
  \le C\left[V(1+\beta)^{1/3}
       +V^{2/3}(\operatorname{Tr}\mathcal R_\mu)^{1/3}
       +C_0 V\log N\right]
  \le C_s N^{4+2/9+2\rho/3}.
$$
Apply the deterministic count of
[four transverse projections §§2–3](overlap_collective_origins_dec19.md)
at **9a09a80566dd2b43b24b36157c69b23c9223c6ba**.
With $p=1/3$, $\eta=2/9+2\rho/3<p$ and radius
$N^\epsilon$, its equations (4)–(7) bound the mean of
$B_{\mu,o}(N^\epsilon)$ over the $b^4$ translated origins
by $C_s(1+\log N)^{4/3} N^{4a+4\epsilon/13}$,
since $3<p+4$ and $(4+\eta)/(4+p)=a$.

Apply (8) first at the selected origin, then drop the
angular restriction from its nonnegative right side.
The two remaining scalar events, the trace and the
weight $G_3(\mu)d\mu_\beta$ are translation invariant,
with the thermal seam signs acting by conjugation.
The link costs translate with them. Explicitly, for
$d\nu$ the restriction of
$(\operatorname{Tr}\mathcal R_\mu^3)G_3(\mu)d\mu_\beta$
to the two scalar events, the change of variables gives
$$
 \int B_{\mu,0}(N^\epsilon)\,d\nu
 =\int\left[b^{-4}
   \sum_{\substack{o\in\{0,\ldots,b-1\}^4\\\mathrm{translated\ origins}}}
                B_{\mu,o}(N^\epsilon)\right]d\nu .
$$
The maximum over ball centers is inside this average.
Use (6) and
$t^6 b^{-4}\le C N^{-10}$, then take $\epsilon$
sufficiently small relative to $\xi$. This proves
(11) without assuming translation invariance of $T_b$.

## 6. Exponents and the remaining normalization

Combining (4) at $z=\mu$, (6), (7) and (11), for every
$\xi>0$ one obtains
$$
 \begin{aligned}
 \int W_l\,d\mu_\beta
   &\le C_{\xi,r,s} N^{-h_l+\xi}\int H_s(m)\,d\mu_\beta,\\
 h_l&=\min\left\{
       \min(l/6,1)\frac{4-24\rho}{39}-l\rho,\
                    2(\rho-\delta)(s-\lceil l/2\rceil)-l\delta
                                    \right\}.                       \tag{12}
 \end{aligned}
$$
For $l\le6$ use Hölder on (11) and (6). For $l>6$
use $L_\mu^{l-6}\le C_r N^{(l-6)\rho}$. Formula (12)
also applies with $s$ chosen separately for each degree.

For (3) take $\delta=1/(16r)$, $\rho=1/(6r)$,
$s=r/2$. The second entry in (12) is at least
$1/48$ by $l\le r/2$, $\lceil l/2\rceil\le r/4$.
The first entry is linear up to six and decreasing
thereafter. At $l=1,2,r/2$ respectively it equals
$$
  \frac{2}{117}(1-1/r)-\frac1{6r},\qquad
  \frac{4}{117}(1-1/r)-\frac1{3r},\qquad
  \frac1{52}-\frac4{39r}.
$$
At the stated $r$ the first is greater than $1/60$,
the other two greater than $1/53$. Choose $\xi$
smaller than the strict slacks. Summing the finite
noise expansion removes precisely its zero-mean-row
term by contact subtraction. The skew covariance
on any unit rows has Wick coefficients bounded in
modulus by one by exterior compression. Odd terms
vanish by parity. This proves the first line of (3).

For the ordered full top the two-mean-row term is
$c_b^{r/2}(rt/2)p_0$ fieldwise, by the first variation
in terminal words. Its proof uses the exact chiral
pair identity including zero strata. The remaining
terms have $l\ge2$, proving the second line of (3).
In particular if
$$
         \frac{\int H_{r/2}(m)\,d\mu_\beta}{Z_0}
                                    \le C N^{1/53},                 \tag{13}
$$
then $Z_T/Z_0$ stays bounded. The scalar equivalence
in terminal words then bounds every original terminal
reading against unit spectators. A little-oh bound at
that exponent would give $Z_T/Z_0\to 2^{-r/2}$, and
a little-oh bound at exponent $1/60$ in (13) would
give absolute contact convergence for all the words
in (3). The same sufficient conditions with $G_3(m)$
or $G_3(1/N)$ in place of (2) follow by monotonicity.

The original vacuum division in (13) is unresolved.
Power decay in (3) is relative to the displayed positive
integral. There is no proof here of a physical trajectory,
of uniformity through successive resolutions, or of
a continuum hierarchy. No status or grade is changed.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
