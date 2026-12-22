# The entire straight overlap grid in the original four directions

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205. Adjoint overlap C14 and C18 at D01 and D02.
Human operator Li Botao. OpenAI Codex GPT-6 /root, 22 December 2026 UTC.
Input main **bda9045a3bcda21ecc91c5dc8e1a3fd42c1033ec**.

Use [conditional information (1)–(6)](overlap_spatial_information_dec22.md)
at **33e32c6af772244a9cf9898dfa380da3bd2cc4cc**.
Keep the original thermal signs, positive one-Majorana weight,
smooth gauge product and $P$ of (1) there. Thus $N=32\cdot3^i$,
$V=N^4$, $A=N^3$, $\beta/\log N$ stays in a compact positive
interval and $\ell=1+\log\beta$. The grid below concerns straight
gauge products, with no smoothing, spin change or modification
of their normalization.

## 1. Joint total variation

Take $n\ge2$ disjoint consecutive intervals around each of the
four coordinate circles, with their union the full circle and
lengths at least $3L$, $L=\lceil\beta\ell^2\rceil$. They need
not have equal lengths. Use their starting sites as vertices in
each coordinate. Write $U_z$ for the $4n^4$ ordered fundamental
link products on this rectangular grid translated by a common
site $z$ of the fine four-torus. Let $dg$ be probability Haar
on $SU(2)$. A discrete reading $R$ of the whole field has
Shannon entropy $H_P(R)$ in nats. Use the **same** $P,R$ at
every translation. With $h_P$ of conditional information (1),
put
$$
        \Delta_P=\beta^{-1/8}\ell^{40}+(h_P+H_P(R))/A .
$$
Then, for total variation defined by the supremum over events,
$$
 \boxed{\displaystyle
 \frac1V\sum_{z\ {\rm translations}}
  \left\|P(U_z,R)-dg^{\otimes 4n^4}\,P(R)\right\|_{\rm TV}
            \le C n^2\sqrt{\Delta_P}+C n^4/\beta .}                 \tag{1}
$$
At $P=\mathbb P_0$ with no reading, this holds at **every
prescribed translation**, with
$\Delta_P\le C\beta^{-1/8}\ell^{40}$. In particular the entire
grid converges jointly in total variation whenever
$$
                        n^4\beta^{-1/8}\ell^{40}\to0.               \tag{2}
$$
This includes the original $32^4$ terminal sites and all
$4\cdot32^4$ straight products, as well as
$n\le\beta^{1/32-\epsilon}$ at fixed $0<\epsilon<1/32$.
Repeated edges of a word use the **same** grid variable.

## 2. Free arrays and the exterior

For each direction and each of its $n$ intervals choose an
interior window of $L$ consecutive slices at distance at least
$L-1$ from either end, by a deterministic rule transported
with the grid. There are $4n$ groups. In a group take the
axial bonds internal to the window whose transverse coordinate
sum has the parity of their axial layer, using either common
choice of parity offset. Write $B$ for this free array and $E$
for every other link. The three transverse periods are even.
No face contains two free links. Given $E$, the pure conditional
on $B$ is the product of its individual bond conditionals.

For a window starting at $j$, write
$$
 e_j=D_{\rm KL}\big(P(B\mid E,R)\Vert
                             \mathbb P_{\rm g}(B\mid E)\big).
$$
The conditional divergence is averaged under $P$. Since $B$
is included in $X_j$ of conditional information §3, exposing
the other interior links first and then adding $R$ gives
$$
             e_j\le d_P(X_j)+H_P(R).                               \tag{3}
$$
For this paragraph take one interval and fix its axial translate,
including the parity rule for its array. Let $S$ be the set of
the $n^3$ transverse grid positions in this group. At a fixed
pair $(E,R)$, average the divergence of the marginal on free
bonds in $S+x$ to its pure product over all transverse translations
$x$. The result is at most $n^3/A$ times the full divergence.
Indeed order the $A$ line arrays. In the chain rule for a
subset each conditional divergence is at most the corresponding
one given **all** earlier arrays after averaging, by convexity
and the product reference. Each position occurs exactly $n^3$
times. Integrate $(E,R)$ and average the axial translation.
By (3) and conditional information (5), the resulting average
is at most $C n^3\Delta_P$ since $Ls\le C\beta^{-1/8}\ell^{40}$
for $s=\ell^{33}\beta^{-3/2}$. The array parity can be kept fixed
in the unshifted transverse coordinates during this average.

Call a free bond good by the staple-center test of
[straight products §2](overlap_straight_grid_dec22.md)
at **f1d2229aea608c31401b9824261b5773cb3241a9**. It is measurable
given $E$. A bad bond has an incident face of deficit
$1-\mathrm{Tr}(U_f)/2$ at least a fixed positive constant,
since otherwise the actual bond would be a common center.
The expected **total** deficit under $P$ is at most $CV/\beta$
by short interval §2, or by applying (1) of conditional information
to the pure gauge exponential moment at tilt $\beta/4$.
After averaging both translations the expected number of bad
free bonds in the selected lines of a group is at most
$C n^3L/\beta$. Every position has at least $(L-2)/2$ free bonds.
Thus the average probability that any selected line has fewer
than $L/8$ good bonds is at most $C n^3/\beta$. Call this the
bad event of the group. It depends only on the staples of
its selected free bonds.

## 3. Adding entropies of products before taking total variation

In a group, on its bad event only, replace its $n^3$ observed
products by fresh independent Haar products. Use independent
randomness for all groups. At fixed $E,R$ the event has been
decided. Otherwise the pure conditional density on one ordered
product, with all held bonds interspersed, differs from one in
supremum norm by at most
$$
                C\beta^{3/2}\exp[-c(L/8-2)/\beta].                 \tag{4}
$$
Indeed save the first and last good factors. Each has density
of $L^2(dg)$ norm at most $C\beta^{3/4}$ by straight products §2.
On the zero-mean subspace the intervening convolution has
$L^2$ operator norm at most $(1-c/\beta)^{L/8-2}$ by the
irreducible Fourier bound there and Plancherel. Translations
are isometries and every other probability convolution is a
contraction. Cauchy–Schwarz against a translate of the last
density proves (4). This proof uses no spin data on a free bond.
Different selected positions are independent in the pure
conditional. Its product density has log supremum at most
$C n^3\beta^{3/2}e^{-c'L/\beta}$.

Consequently the divergence of the modified group's law from
product Haar, averaged conditionally on $E,R$, is at most the
selected-array divergence in §2 plus that last log bound. On
the bad event the divergence is zero. Elsewhere use data
processing followed by the log density bound.
Every other group's modified observation is measurable in $E$
and independent replacement randomness. For the same direction
its window and products avoid this group's free bonds. For a
different direction its products are on an end slice in the
present coordinate, and its relevant staples reach at most
one layer away. The present window is interior. Only the
**selected** lines enter the bad event. Thus conditioning on $R$
and earlier modified observations can only decrease the averaged
divergence from Haar.

Apply the chain rule to all modified observations and $R$,
with reference product Haar times $P(R)$. Average the resulting
divergence over the $V$ translations. It is at most
$C n^4\Delta_P$, using $L/\beta\ge\ell^2$ and (4).
Pinsker's inequality and Jensen give the first term of (1).
The probability of any modification, averaged over translations,
is at most $C n^4/\beta$ by the union bound. This proves (1).
For the vacuum the entries on the left agree by translation
symmetry when $R$ is absent. Also $p_0\le p_m$ and
$\log(Z_m/Z_0)\le C a$ by [volume sources (1)](overlap_volume_sources_dec22.md),
so $h_{\mathbb P_0}/A\le C\beta^{-1/8}\ell^{40}$.

## 4. The full original terminal polynomial in its top units

Now take $n=32$, $b=N/32$ and $P=\mathbb P_b^{\rm top}$
with its grid fixed at zero as in [winding law (1)](overlap_winding_law_dec22.md).
The $r=12\cdot32^4$ terminal coordinates, transported coisometry
$Q_b$, contacts $c_b=(1-b^{-1})/2$ and gauge weight stay fixed
while the **observed** gauge grid is translated. In particular
$h_P\le C a+C_r(1+N^2)$ by short interval §1 and volume
sources (1), and the first part of conditional information (1)
holds by winding law (3).

Let $I_J$ be the unnormalized terminal coefficient on each
ordered subset $J$, $T_b$ the nonnegative top density, and
$Z_T=\int T_b\,d\mu_\beta$. Use
[the terminal inequality](terminal_normalization_equivalence.md)
on all fields,
$$
        |I_J|\le 2^r3^{r/2}T_b,\qquad
        f_J=I_J/T_b\quad(T_b>0),\qquad f_J=0\quad(T_b=0).
$$
The vanishing on $T_b=0$ is exact. Take as $R$ the mesh
$1/N$ roundings of every real and imaginary part of $f_J$ and
of every entry of the [terminal operator](terminal_spectral_probability.md)
$D_b$, together with the indicator that the least singular value
of $(1+b^{-1})D_b/2$ is below $1/684$. The norm bound
$\|D_b\|\le2$ gives $H_P(R)\le C_r(1+\log N)$, so (1)
tends to zero. In particular
$$
 \boxed{\displaystyle
 \frac1V\sum_{z\ {\rm translations}}
  \max_{J}\ \sup_{\|G\|_\infty\le1}
 \left|\frac{\int G(U_z) I_J\,d\mu_\beta}{Z_T}
      -\left(\int G\,dg^{\otimes4n^4}\right)
                   \frac{\int I_J\,d\mu_\beta}{Z_T}\right|
           \longrightarrow0 .}                                    \tag{5}
$$
Apply (1) to the rounded $f_J$ times $G$. The bound by a fixed
multiple of total variation plus $4/N$ is simultaneous for
every subset and bounded measurable complex $G$. The mesh is
used only in the proof. The jump indicator was kept exactly.
Fields with $p_0=0<T_b$ remain in this assertion. The average
outside the supremum permits a single sequence of deterministic
translations for all these observables. It gives no assertion at
the aligned top grid without another estimate.

## 5. A vacuum consequence and the normalization still needed

For the original vacuum at every prescribed grid in (2), any
closed word of grid edges that uses some geometric edge
exactly once has a limiting Haar product as its holonomy.
Condition on all other edge variables of the limiting product
measure. The remaining translated or inverted Haar variable
has Haar law. For the ordinary fundamental trace this gives
first moment tending to zero and second moment tending to
one, since the tensor square contains one singlet. Two such
words with disjoint edge sets have independent limits even
at a shared vertex. The argument is uniform for bounded tests
of the whole grid and makes no claim for a rescaled curvature
operator inferred from a diverging normalization.

Equation (5) uses $Z_T$ even for the empty word.
Returning all its coefficients to vacuum units costs $Z_T/Z_0$.
The preceding error bounds cannot absorb the known upper bound
$\exp(C_r a)$ on that ratio. The fixed-rank normalization in
C14 and C18 and the renormalized two-point and higher source
limits of D01 and D02 remain open.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
