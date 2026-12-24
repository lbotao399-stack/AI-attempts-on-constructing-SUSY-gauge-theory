# Local representatives of the tilt and the heat velocities

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. C14.1 at C18. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [the finite expansion (1)–(6)](overlap_folded_depth_dec24.md)
at **b1cfa4f32916622cd846b92ce611b3d7d0aeab85**,
[local bands (1)–(5)](overlap_folded_bands_dec24.md)
and [transport (1)–(4)](overlap_folded_transport_dec24.md).
All auxiliary families below are those of this expansion.
The integration variables are the original links of side
$N=32\cdot3^i$, with $V=N^4$. Use $h_*$ of local bands,
$T$ of depth §1 and the same $\ell=1+\log\beta$.

## 1. The patches and smooth cutoffs

Here take $q_0=\ell^{32}/\sqrt\beta$. For every dyadic
$k\le h_*$ let $D_k$ be the least power of three at least
$k\ell^6$. Partition the original torus into boxes $B$ of
$D_k$ sites per axis and let $M_B,Q_B$ be the concentric boxes
of $3D_k,9D_k$ sites per axis. Use one common origin at
each length. The multiplicities of $M_B,Q_B$ at any one
length are bounded by $3^4,9^4$ respectively. Use one
auxiliary side between $\beta^4$ and $\beta^6$ divisible by
$18D_{h_*}$, which is possible for large $\beta$.
Each $18D_k$ divides both periods. All boxes in this proof
are viewed on lifts, using the corresponding internal links.
In $Q_B$ form the rectangular ratios
$$
 z_I=\frac{|1-U_I|}{q_0\sqrt{L_I}},\qquad
 u_B=\max_{I\ {\rm rectangles}} z_I ,
$$
with the positive sides and long length $L_I$ of local bands.
With $j=\lceil\ell^2\rceil$ let
$$
   \chi_B=\chi\left(\left(\sum_{I\ {\rm rectangles}} z_I^{2j}
                                        \right)^{1/(2j)}\right).
$$
Use a fixed smooth real $\chi$ valued in $[0,1]$, identically
one through $5/4$, zero from $7/4$ on. There are at most
$C(9D_k)^8$ rectangles, so the argument lies between $u_B$
and $(1+o(1))u_B$ uniformly. Thus $\chi_B=1$ on $u_B\le1$
and $\chi_B=0$ on $u_B\ge2$. This is smooth even where some
chords vanish, using the smooth squared chord and constancy
near zero. In the translated product metric
$$
       \sum_{e\ {\rm bonds}}|\partial_e\chi_B|
                    \le C\sqrt{D_k}/q_0 .                         \tag{1}
$$
For one ratio telescope the product through its at most $4L_I$
bonds to get $4\sqrt{L_I}/q_0$ per axis after summation.
The derivative of the $2j$ norm has sum of absolute coefficients
at most the number of rectangles to the power $1/(2j)$ by
Hölder. This proves (1), with derivatives supported on $u_B>1$.

For $0<c\le1$ let $J(c)$ count boxes with $u_B\ge c$ including
all dyadic lengths through $h_*$. The pure probability of
[transport §1](overlap_folded_transport_dec24.md) satisfies
$$
     \log\mathbb E_{\rm g}\exp(c'\ell^{63}J(c))
                         \le C_L V\beta^{-L}                       \tag{2}
$$
for some $c'>0$ and every fixed $L>0$. Indeed the proof
of local bands (5) uses only $81D_k\mid N/2$,
the polynomial number of witnesses per box, and the
[perimeter inequality (1)](overlap_path_perimeter_dec20.md)
for their separated cells. These all hold here. The failure
cost for each separated witness is $\exp(C-c''\ell^{64})$.
Hölder over the bounded number of residue classes and
$O(\ell)$ lengths gives (2).
The largest $9D_k$ is smaller than the coarse length
of transport §1 eventually. Thus on its pure event
$\mathcal G_0$, $J(1/2)=0$. Every map moving each bond by
at most $\beta^{-1}\ell^{-3}$ has $J(1;\Psi U)\le J(1/2;U)$
by the same telescope of the rectangles.

On $\{u_B<2\}$ fold $Q_B$ by the product site map of local
bands §1, now to the common auxiliary period. Denote the
result by $U^B$, retaining the original links on the lifted
copy of $Q_B$. Fermion operators use the auxiliary thermal
seam. There is a frame on this torus in which the length-$k$
domain inequalities at smoothing one hold with parameter
$C q_0$ by [local bands §2](overlap_folded_bands_dec24.md).
Indeed the run argument there needs
$q_0\ell\sqrt{9D_k}=o(1)$ and the same inequality still
holds. In particular the force and heat expressions are
defined on an open set containing the support of the mask.
Use their actual real gauge-covariant readings in the original
axes. The frame used to prove bounds is never differentiated.
A masked expression is extended by zero where it is unused.

For a family $G_x$ at length $k$ write
$$
       [G]_k=\sum_{B\ {\rm boxes\ at}\ k}\chi_B
                       \sum_{x\in B\ {\rm sites}}G_x(U^B).         \tag{3}
$$
The same notation applies at a larger length if the domain
is restricted accordingly. Translations of lifted anchors
on the auxiliary torus leave this rule well defined, by
translation with the spin signs restored. Write $F$ for
the sum of (3) for just the seed families through $T$.
This smooth $F$ replaces the Lipschitz cutoff used in
transport §1.

## 2. Comparison to the original spectral scalar

For $W_s$ of local bands (1), $s=1/h_*$, we have on the
original positive gauge support
$$
 \boxed{\begin{aligned}
      W_s&\le F+C\ell^{24}J(1)
                 +C\ell^C V q_0^2/T^3+C_L V\beta^{-L},\\
 |W_s-F|&\le C\ell^C V q_0^2/T^3+C_L V\beta^{-L}
                                      &&\text{when }J(1)=0 .
 \end{aligned}}                                                     \tag{4}
$$
To check the change of period, for any passing box compare
the original and auxiliary kernels on $B$. Embed the
common interior of $Q_B$ using the indicated lift, with
the two thermal seams removed there by site signs. This
operation is possible since the lift is shorter than either
period and the seam sign is a flat spin transport there.
Let $P$ be the partial isometry from the auxiliary space
to the physical space given by identification on $Q_B$ and
zero elsewhere. For the two Wilson operators $H,H'$ the
operator $HP-PH'$ is uniformly bounded and has both ends
within one step of the box boundary. On the fixed sign
contours use
$$
   (z-H)^{-1}P-P(z-H')^{-1}
                   =(z-H)^{-1}(HP-PH')(z-H')^{-1}.
$$
Both Wilson gaps hold by the fold and the original collar.
For clarity the endpoint seven of the contours in local bands
follows from [the donor stencil, lines 37–48](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Operator/Gap.lean#L37-L48).
The ungraded Wilson matrix is three times identity minus the
sum over the four axes of
$(1-\gamma_\mu)T_\mu/2+(1+\gamma_\mu)T_\mu^*/2$.
Each term is unitary since the two orthogonal spin projections
commute with the signed unitary translation $T_\mu$.
Chirality preserves the resulting norm bound $3+4=7$.
The fixed contour bound in local bands §1 makes the
corresponding $AP-PA'$ exponentially small on the left
within distance $2D_k$ of $B$, where $A=\Gamma D$ and
$A'$ is its auxiliary counterpart. Away from there use the
uniform operator bound. Telescope the resolvents and their
products at heights in $[1/k,2/k]$ through $P$ by the same
identity. Each crossing of the exterior from $B$ gains
$\exp(-cD_k/k)$ by the conjugated inverse estimate there.
At $k=1$ use the fixed analytic outer contour. Thus the
diagonal trace comparison costs $C_L\beta^{-L}$ per site
at every length, also for the free subtraction. This proof
uses operator norms across the boundary without a count of
all sites on the larger torus.

For a missing fraction $1-\chi_B$ of a physical box, the
one-sided bound of local bands (3) on the **original**
trace is $C |B| k^{-4}\le C'\ell^{24}$ by the sign of the
interacting band and the free diagonal bound. At length
one both terms are bounded per site. For $k>T$ insert
the same cutoff temporarily. At $u_B<2$ the seed is bounded
by $C\ell^C q_0^2/k^3$ per site by the unweighted bound
in scales §1 and radial scaling, since its value and first
derivative vanish at flat links. Sum the geometric series
in lengths beyond $T$. This proves (4), with the missing
fraction identically zero in its second line.

## 3. Velocities with a common box cutoff

For every incoming family of generation less than $n$, and
each interval $I$ at length $r$, put $k=\max(d,r)$ as in
depth §1. Take the following contribution to the right-translated
velocity at the physical bond $e$, using the auxiliary partial
derivatives $V_{x,e}$ of scales §2:
$$
 \begin{aligned}
 V^B_e&=\sum_{x\in B\ {\rm sites}} V_{x,e}(U^B),\\
 V_{I,e}(G)&=\sum_{\substack{B\ {\rm boxes\ at}\ k\\
                           {\rm start}(e)\in M_B}}\chi_B V^B_e,\\
 \mathcal V_{p,e}&=\sum_{\substack{G\ {\rm incoming\ families}\\
                                      I\ {\rm intervals}}} V_{I,e}(G).
 \end{aligned}                                                       \tag{5}
$$
For an orientation where a lift is needed take the copy
with start in $M_B$. Its endpoints are internal to $Q_B$.
By scales (4)–(5) we have
$$
 \begin{aligned}
 \max_{e\ {\rm in}\ M_B}|V^B_e|
       &\le C\ell^C A\min\{k^{-1},q_0/\sqrt k\}
                                         &&(u_B<2),\\
           \|\mathcal V_p\|_\infty
       &\le C\ell^C\beta^{9/50000}q_0\le\ell^{-3}.
 \end{aligned}                                                       \tag{6}
$$
Use the bounded number of contributing boxes, depth (2)
and the polynomial in $\ell$ count of histories. All constants
are uniform in $p$. The vector field is smooth at each
cutoff and polynomial in $p$, with all inputs on the
supports of the masks in open real domains. Every face
incident to a moving bond has chord at most $2q_0$ since
it is internal to the same $Q_B$. As $w(1)>0$ for the
[specified collar](gauge_weight.md), this supplies the
stationary boundary neighborhood required by transport §2.

We record three rules used in differentiating (5) and (3).

1. A derivative with respect to $e$ starting in $M_B$
   on a summand in $V^B_e$ is its auxiliary derivative at
   that bond up to $O_L(\beta^{-L})$. Indeed all other
   preimages of this bond under the fold are at least
   $D_k$ from $B$. Each derivative on an inverse bond
   differs by a sign and an adjoint rotation of norm one.
   Apply [locality (2)](overlap_folded_locality_dec24.md)
   to the second derivative and sum the polynomial number
   of copies. The same reasoning applies to the first
   derivative of a masked seed **holding the mask fixed**.
   If a physical bond starts outside $M_B$, all its copies
   are far from the seed anchors, giving a negligible
   contribution there. A bond not internal to $Q_B$
   does not enter that seed at all.
2. The unmasked auxiliary sums in a derivative or in a
   velocity paired with a bounded auxiliary vector may
   be restricted to the starts in $M_B$ at the same error
   per anchor. Use (2) of locality outside $M_B$.
   Every error here is on the polynomial torus before
   multiplying by the number of physical patches.
3. Two active patches at lengths $k\le h$ agree in the
   original axes wherever their interior lifts coincide.
   A length-$k$ expression or its fixed derivative at an
   anchor in the common interior at distance at least
   $D_k/2$ from both boundaries has equal readings up to
   $O_L(\beta^{-L})$, for the derivative on a common bond.
   Indeed both real inputs have the length-$k$ domain
   bounds after framing, with a common cube of radius
   $2k\ell^4$ for the fields. Apply locality §2 and return
   to the original axes. For the derivative comparison
   one can restrict the varied bond to that cube by
   locality (2), enlarging the cube by a fixed factor
   if necessary. The statement also applies to a sum
   of derivatives at one bond of all translated anchors
   lying well inside the common patch, since more distant
   anchors have negligible total derivative.

In particular none of these rules identifies derivatives of
a frame obtained by averaging paths with derivatives of the
original variables. Only real gauge transformations held fixed
at the point of the estimate occur in the bounds.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
