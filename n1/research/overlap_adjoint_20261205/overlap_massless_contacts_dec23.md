# Joint contact limits of the physical overlap paths on the massless sea

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C14 and C18 at D01, D02, D04, D10 and E10.
Li Botao, operator. OpenAI Codex GPT-6 /root, 23 December 2026 UTC.
Use [boxes (1)](overlap_massless_boxes_dec23.md), [windows (5)–(6)](overlap_massless_windows_dec23.md)
and [the state (1)–(2)](overlap_massless_state_dec23.md)
through **72bbd6127a14dd90b6041fc46f5de34d36ab914a**.
The ambient period has no upper bound. Use one common
compact physical lift with the margins of [rays §§1–2](overlap_radial_target_dec23.md)
for the joint observations. The grid family alone also
allows the fixed physical torus of [frames §1](overlap_thermal_rows_frames_dec23.md),
blob **80bd540f3ca0778c4443105c2982e1c28be27f10**.

## 1. The undivided coefficients

Use the four-run, six-run and descending ternary paths
on the nested physical grids of frames §1. Include at the
same time the straight rays to a finite set of given anchors
of rays §2, with $M=\lceil a^{-1/4}\rceil$ steps and
$\eta=1/M$. Use their respective unit test balls, in the
same fixed compact set. At physical position $X$ corresponding
to the fine site $x$, write $R_{i,x}$ for the adjoint transport
back to the chosen frame with its spin sign, and take
$v_i(x)=a^2R_{i,x}^T f_i(X)$. The fields are
$a^{-1/2}v_i^T D_m\lambda$ and $a^{1/2}v_i^T\lambda$.
Keep both chiralities and the equation subtraction of
[series §1](overlap_thermal_rows_series_dec23.md), blob
**3c1964e0d8b837825adc51bc7390bbe08e24f34f**.
Use odd sources on the left with equation sources $\xi$
first and ordinary sources $\eta$ second. In source
exponentials $M$ is the mixed matrix and $\eta$ is the
ordinary source column. In path counts they have their
geometric meanings above.

At equal numbers of the two kinds, the entire undivided
polynomial restricted to these degrees equals
$$
 \boxed{\displaystyle
       p_m\exp(\xi^T M\eta),\qquad
 M_{ij'}=a^4\sum_{x\ {\rm sites}} f_i(X)^T
             R_{i,x} C^{-1} R_{j',x}^T f_{j'}(X).}                  \tag{1}
$$
Here $M_{ij'}$ denotes the mixed matrix of frames (1).
Indeed for $m>0$ the skew blocks are zero, this mixed
block and $a v_i^T D_m^{-1}C^{-1}v_{j'}$ in the ordinary
positions by the [full contact identity](physical_gluino_equation_contacts.md).
Every equation must consume a distinct ordinary variable.
Thus more equations give zero, and equality uses no
ordinary pair. Send $m$ to zero at fixed links in the
**undivided** Berezin polynomial. In particular these
coefficients vanish at every vacuum zero. No integration
uses a conditional inverse there.

## 2. The surviving connectors

Use the fixed graph of [polygonal observations §1](overlap_radial_limits_dec23.md),
blob **5defbed0c3ae126a9467fe703adf6bcf79ee3d81**.
Include all surviving grid connectors of frames §1.
The polygonal prescription on an axis segment between
fine grid points is its exact straight product by
telescoping the connectors. Subdivide the common graph at
collinear endpoints and retain one oriented representative
per distinct nonempty interval. Write $W$ for their $q$
fundamental products. In the limit use product probability
Haar $dW$, identifying inverses, repeated readings and all
adjoint images. Define the source entries
$$
               M^*_{ij'}(W)=\int f_i(X)^T
                          G_{ij'}(W) C^{-1} f_{j'}(X)\,d^4X
$$
with the original lift signs. Use exactly the table of
frames §1 on two grid paths. Two rays give the identity
for equal anchors and zero otherwise. For **one ray and
one grid path** use zero, also when the grid corner equals
the anchor. Then uniformly in $0\le m\le1$,
$$
 \boxed{\begin{aligned}
 \sup_{|F|\le1}\left|\mathbb E_m F(W)-\int F\,dW\right|
     &\le C q^{3/2}\beta^{-1/16}\ell^{20},\\
 \mathbb E_m|M_{ij'}-M^*_{ij'}(W)|^2
     &\le C\big[aP+P^{-1}+\eta+\beta^{-1/16}\ell^{21}\big],
                       \qquad P=\lceil\beta^{14}\rceil .
 \end{aligned}}                                                       \tag{2}
$$

For the first line the isolated run of each representative
in [geometry §1](../november_majorana_transfer_20261201/wilson_radial_geometry_dec23.md)
has at least $\eta/(2a)$ bonds. Its window reads at most
four axial lines per representative. Apply windows (5)
and telescope as in polygonal observations §1. Every link
used is within the axial range $a^{-2}$ for small $a$.
For fixed torus grid paths apply windows (6) directly.
For two grid paths use frames §§2–3 with windows (5).
The private run has $O(\ell)$ lines in its window by the
descending digits. For two rays use polygonal observations
§2 with the same replacement. Its coordinate strips cost
$C\eta$, the common-line exception costs $C\eta^3$ and
there are at most eight lines in the window. For these
second moments the graph multiplier is absent.

For a ray and a grid path expand the absolute square
with site positions $X,X'$, each carrying volume weight
$a^4$. Discard at both positions the strips of width
$\eta$ about the first coordinate of the ray anchor
and the time coordinate of that anchor. This costs $C\eta$
on the fixed support. Write the anchor as $Y$. Use the
first spatial run on the ray to $X$ at a step $l$ with
$M/3\le l\le2M/3$. There are at least $M/4$ candidates
eventually. Each has at least $\eta^2/a-2>L+2$ bonds.
The time coordinate on its line is the fine rounding of
$$
                      Y_t+\frac{l-1}{M}(X_t-Y_t).
$$
These coordinates are all distinct since successive
unrounded values are spaced by at least $\eta^2$. Thus
no other first-axis run of this ray can use its bonds.
At most $C(1+j)$ candidates meet a line of the grid path
to the **same** site, since here $j$ is the cutoff exponent
in boxes (1) and that path has at most $C(1+j)$ runs.
This bound is smaller than $M/8$ eventually, independently
of the dependence of those lines on $X$.

Hold $X'$ fixed. Its two paths have at most $C(M+1+j)$
first-axis runs. For each candidate and each such run,
agreement of their time coordinates restricts $X_t$
to an interval of length $C a$ since $(l-1)/M\ge1/4$
eventually. In the common lift this costs at most $C a$
in the volume sum on $X$. Discard the union at cost
$C aM(M+1+j)\le C\eta$. A surviving candidate therefore
has a window free of every other use of its bonds in the
four paths, even on reversing a transport. Each ray has
at most two first-axis runs meeting this window in a bond
by monotonicity and the strip exclusion. The two grid paths
add at most $C\ell$ lines there as in frames §2. The selected
adjoint occurrence has zero Haar mean. Apply windows (5)
at these fixed positions and sum the bounded test factors.
This proves the second line including the new cross term.

## 3. All balanced degrees and both orders of limits

For any finite list weight every coefficient by the
product of its nonnegative source radii, summing the variation
masses of the corresponding measures on $W$. If the radii
sum to at most $R$, the difference from $\exp(\xi^T M^*(W)\eta)dW$
in this norm, on the degrees of (1), is at most
$$
 C_R\left[(aP+P^{-1}+\eta+\beta^{-1/16}\ell^{21})^{1/2}
                        +q^{3/2}\beta^{-1/16}\ell^{20}\right].      \tag{3}
$$
Use submultiplicativity, the uniform mixed exponent bound
$CR^2$, the telescoping exponential series, and
Cauchy–Schwarz in the second line of (2). The pair weights
sum to at most $R^2$. Only the comparison polynomial then
uses the first line of (2). No link-dependent choice of
a deterministic test is made inside (2). Deleting unused
tags and exhausting countable lists with summable radii
preserves the estimate. For fixed degree $n$ the joint smooth
tests of series §3 follow by its Fourier estimate at order
$6n+2$. The field-order factor is $(-1)^{n(n-1)/2}$.

One more set of **unmodified** degrees is covered at
$m=0$. For two excess ordinary tags of a single chirality
after every nonzero mixed pairing, the remaining matrix
entry is $a v_i^T C^{-1}v_{j'}$ times the vacuum coefficient.
Indeed on the invertible locus $D^{-1}-1$ reverses
chirality. At a vacuum zero the kernel has dimension
divisible by four by [chiral residue (2)–(3)](surplus_chiral_equation_hierarchy.md)
on this untwisted bundle. Two remaining ordinary tags
cannot saturate it. The paths are spin diagonal and
these are the fine fields, with no independent blocking
noise. Their total norm contribution is at most $C_R a$
by (1) and one additional pair. Odd excess gives zero
by parity. The statement about two excess tags applies
to lists where the chirality condition holds in each
such term, including when all ordinary tags have one
chirality. Four excess tags can already change this conclusion.

The estimates use the original normalized gauge probability
with **no lower mass floor**. In particular take the
massless action at every cutoff. At fixed $a$ and on a
fixed compact support the retained entries are bounded
functions of finitely many links. By state (2) they
converge in variation with any bounded finite-link
spectator along each weakly convergent subsequence as
$N\to\infty$. This holds simultaneously for the series
by its uniform bound and the finite support at that $a$.
Thus (2)–(3) hold also for every resulting unconditioned
sea limit, and the next limit $a\downarrow0$ gives
the same prescription for each such choice. They apply
directly to joint limits with $aN\to\infty$. For the grid
family the fixed-torus results agree where the lifted
supports and paths fit, so the order with the continuum
limit first gives the same compact readings.

These are pair-diagonal contacts and thin gauge paths.
The calculation does not provide a separated interacting
correlation or the two opposite-chirality ordinary rows
at zero mass.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
