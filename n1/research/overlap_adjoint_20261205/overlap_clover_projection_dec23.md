# Simultaneous clover and ray measurements under the overlap sea

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C14, C18, D01, D02, D04 and D10.
Li Botao, operator. OpenAI Codex GPT-6 /root, 23 December 2026 UTC.
Use [the target action, signs, profiles and paths](overlap_clover_target_dec23.md)
at **44088ff97945e251b61183281580cf511fda0966**.
All estimates are for $0\le m\le1$ with the original sea mass.

## 1. A common event independent of the surrounding volume

Use [boxes (1)–(5)](overlap_massless_boxes_dec23.md),
blob **d59b0d2e1ca7ac0da377eebe1455922f92e6d2cc**.
The physical support, anchors and paths with a fixed margin
lie in one tile of side $n=16\cdot3^{j+c_0}$ for fixed
$c_0$ and $i\ge j+c_0$. Put
$$
 \ell=1+\log\beta,\quad L=\lfloor\beta^{1/12}\rfloor,\quad
 \delta=\beta^{-1/60},\quad t=\beta^{-1/10},\qquad
                 \Pi_t=\mathbf1_{[0,t]}(|D|).
$$
Use $Y$ for the three by six linear clover array and $P$
for its row polar factor. In the **pure open** tile use
[planes (1)–(4)](../november_majorana_transfer_20261201/wilson_clover_planes_dec23.md),
blob **4680a29d74770166edeb177ccaf229aaaa8f5302**,
with the smooth convolution collar. This input uses
the original overlap pure open chart. It has no fermions.
Use the event on all twelve columns, with the means and
quadratic comparisons in the same tree frames. Include
the pure tests of [massless bands (1)–(2)](overlap_massless_bands_dec23.md),
blob **d34c39fc06bb4bc054ff3b1452b2b24b7c8a3a63**,
for all rays of the target.

Denote by $\mathcal B$ the union of the two failures.
We have
$$
 \boxed{\begin{aligned}
 \mathbb P_m(\mathcal B)&\le C a^{1/3}\beta^3,\\
 Z_0^{-1}\int_{\mathcal B}p_{\beta^{-1}}\,d\mu_\beta
   &\le e^{-c n^4\beta^{-1/3}/\lceil\beta\ell^2\rceil}
                         \quad (aN\le\beta^{1/32}) .
 \end{aligned}}                                                     \tag{1}
$$
For the pure local tests the failure probability is at
most $e^{-c n^4\delta^4}$. The proof of [slice projection
(1)–(2)](overlap_slice_projection_dec23.md) applies to this
event: the open log second moment $C n^4\ell^{33}\beta^{-3/2}$
is $o(n^4\delta^4)$, and the entropy transfer costs at most
$C[(1+\log n)n^{-1/3}+n^{-4}]/\delta^4$. For the second
line on this local event the same proof even allows
$aN\le\beta^{1/3}$. Use massless bands (1) and (4) on
the ray event. Adding gives (1). The second estimate
also counts histories of zero vacuum density.

## 2. Projection of the true local tensor

Off $\mathcal B$, uniformly in all the indicated profiles
including complex conjugation and constant unitary spin
maps, the counting norms obey
$$
          \boxed{\|v\|_2\le C,\qquad\|\Pi_t v\|_2\le C\delta.}       \tag{2}
$$
They are at most $C\sqrt\beta$ everywhere. For rays the
stronger projection bound $C\beta^{-3/50}$ follows from
massless bands (1). For $Y,P$ use the actual fields in
the good interiors of planes (2). The energy controls
the norm of the linear columns. Every polar column has
length at most one, also at a rank loss.

For detail take a unit $\psi=\Pi_t\psi$ and use the
cutoff $w$ of slice projection §2 about sites with
$W>t^2$, with width $\lceil1/t\rceil$ and $W$ thirty
times the local maximum adjoint plaquette chord there.
The commutator and kinetic form estimates in that
proof give $\|w\|\le1$ and
$$
          \sum_{\nu\ {\rm axes}}\|(1-T_\nu)w\|_2^2\le C t^2 .
$$
The count of sites removed or attenuated on our fixed
support is at most $C n^4/(\beta t^8)$ by the same energy
bound. On the good interiors first clamp the length of
the full array $Y$ at $C_1\sqrt\ell$ by radial projection
onto that ball. The change in the row norm is at most
$C\delta$ by planes (3). The affected sites then cost
$C\sqrt\ell/(\sqrt\beta\, t^4)\le C'\delta$ by their
count. Bad boxes and omitted sites cost $C\delta$
in the original row norm by planes (2). These are
estimates of errors in the pairing with $\psi$.

In the tree frame replace $w$ in each good box by its
ordinary average over all sites there. The cost from
slice projection (4) is
$C L(t+L^{5/2}/\sqrt\beta)\le C'\delta$ in total counting
norm. The projection of the original row restricted
to good interiors onto these box constants has norm
at most $C(\delta+aL)$ by planes (2), after freezing
its profile. Thus $|\langle\psi,v\rangle|\le C\delta$.
This proves (2) even for zero singular values and uses
no restriction on links outside the tile.

## 3. The actual and limiting mixed matrices

For equation and ordinary tags use
$$
 M_{ij}=v_i^T C^{-1}v_j,\qquad
 M^*_{ij}=G^*_{ij}\int f_i(X)^T C^{-1}f_j(X)\,d^4X .
$$
For local types $Y,P$ use the entries of
$$
 G=\begin{pmatrix}
  3\kappa&\mathbb E_{\rm G}\operatorname{tr}\sqrt{YY^T}/6\\
  \mathbb E_{\rm G}\operatorname{tr}\sqrt{YY^T}/6&1/2
 \end{pmatrix}
$$
times the Euclidean plane metric in $G^*$. Here $\kappa$
is the one-color variance of one clover in planes §1 and
$\mathbb E_{\rm G}$ uses eighteen independent centered
Gaussian entries with this variance. In particular
$\det G>0$. For two rays use the anchor color metric at
the same anchor, zero otherwise. For one local and one
ray column use zero. With a fixed finite set of anchors,
$$
             \boxed{\mathbb E_m|M_{ij}-M^*_{ij}|\le C\delta.}        \tag{3}
$$
Two local columns obey the estimate pointwise off the
failure event. Indeed freeze the product profile in
each good box, paying $CaL$ by the energy bound. Bad
and omitted positions cost $C\delta^2$ including their
constant means. Use the last line of planes (2) and
undo the freezing before quadrature. On $\mathcal B$
the deterministic bound is $C\beta$. For two rays use
[massless contacts (2)](overlap_massless_contacts_dec23.md),
blob **e4ec80a29720579bc15ec8e1d0825f5acca1f28f**.

For one ray and one local row use the clamped linear
column of §2 or the original polar column. Restoring
the original row costs at most $C\delta$ in expectation
by planes (2)–(3), (1) and the uniform ray norm. Expand
the absolute square of the new mixed entry at positions
$X,X'$ with weights $a^8$. Its bounded multiplier costs
$C\ell$. For each fine position outside coordinate
strips of width $\eta=1/\lceil a^{-1/4}\rceil$ about
the anchor $Y_0$, all four coordinates differ from
that anchor by at least $\eta$. Discard these strips
at either position, at volume cost $C\eta$. On each
remaining ray every step has a first-axis run of at
least $\eta^2/a-2$ bonds. In its middle third of steps
the first-axis runs have pairwise distinct transverse
time coordinates, namely fine roundings of
$$
        (Y_0)_t+(l-1)\eta (X_t-(Y_0)_t)
$$
at step $l$. They are also separated from the local
patch at $X$ by more than one lattice unit in time.

Fix $X'$. There are at most $C/\eta$ first-axis runs
of its ray and a bounded number of lines of the patch
there. For each candidate on the first ray and each
of these lines, equality of the time coordinates restricts
$X_t$ to an interval of length at most $Ca$ since
$(l-1)\eta\ge1/4$ eventually. The union costs
$Ca/\eta^2$ in volume. Off the exceptions choose one
such run. A slab of $\lceil\beta\ell^2\rceil$ slices
fits strictly inside it. The designated axial bonds
occur just once. By monotonicity and the minimum run
length each of the two rays uses at most two axial
lines there. The local arrays use a fixed number more.
All arguments fit inside the axial radius $a^{-2}$.
Apply [windows (5)](overlap_massless_windows_dec23.md),
blob **5648fbc23772546d05c3c0a6ba5e5760d8a014c2**.
The single adjoint occurrence has zero Haar mean.
Using the bounded multiplier on the exceptional positions
too, the second moment is at most
$$
       C\ell\left(\eta+a/\eta^2+\beta^{-1/16}\ell^{20}\right).
$$
Its square root is at most $C\delta$ eventually. This
proves (3) without conditioning on the event in (1)
inside the slab replacement. The two local functions
may be merely measurable for that replacement.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
