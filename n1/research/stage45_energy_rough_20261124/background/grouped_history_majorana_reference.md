# A complete Majorana reference on every compact grouped history

24 November 2026, America/Los_Angeles. Human operator: Li Botao. Author: ChatGPT,
GPT-6 Astra Pro, background/locality agent. Task
`stage45-energy-rough-20261124`, [Issue 91](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/91),
under parent Issue 72. Exact input:
`8316bf4e302d1e3c734f433907e174c983628666`.

This is an all-compact reference and complete coefficient theorem. The
opposite quadratic remains in the unnormalized physical density. The
physical grouped precision can be singular; none of its inverses or
Pfaffian ratios is used. The companion mixed-forest theorem specifies the
actual fine interaction and source radii it needs. Neither theorem by
itself proves the generated scalar next-input conditions or C15.

## 1. The actual grouped operator and history

Keep the original gamma and charge matrices, the complete free family
`D_b`, all twenty-four covariant paths and all thermal windings in
[curved_fermion_reference.md](../../stage35_followup_20261124/gauge/curved_fermion_reference.md).
Let `b=3^j` be the starting depth and group `k>=1` original steps, with
`L=3^k`. Write the actual compact history as `U_0,...,U_k`, with the
color frames at consecutive roots identified by the original block.
The complete product, its physical coefficient and its contact are

\[
 Q_{\rm history}=Q_3(U_{k-1})\cdots Q_3(U_0),\qquad
 \kappa_L=\frac2{L-1},\qquad c_L=\frac{1-L^{-1}}2.
 \tag{1}
\]

Each entry of the product has coefficient `L^{-2}` and its whole ordered
history transport. It is a coisometry on the full spinor/color space.
No intermediate gauge field is replaced by its first-level value.
The physical grouped reference precision before the present change is

\[
 \mathcal A=D_b^{\rm cov}(U_0)+m+
             \kappa_LQ_{\rm history}^{\dagger}Q_{\rm history}.
 \tag{2}
\]

On complex links, a reversed transport means the group inverse; the
dagger in (1)--(2) denotes continuation of that real-link formula.
It does not conjugate a formal Taylor variable.

The full free cell inequality in
[grouped_free_mean.md](../../stage45_20261124/grouped_free_mean.md)
gives, also after zero extension from any union of complete `L`-cells,

\[
 \operatorname{Re}[D_b+\kappa_LQ_L^{\dagger}Q_L]
       \ge M_L^{-1},\qquad
 M_L=\frac{27\pi^2L(L-1)}4.
 \tag{3}
\]

This is the Hermitian-part estimate from that proof, not the stronger
singular-value estimate `327L`. Keep its common kernel decay
`sigma=(2^{21} pi^2)^{-1}` and its exact lattice sums `S_0,S_1,S_2`.
All constants below depend on the fixed grouping `L`, but not on `b`,
the finite volume or the chosen compact history.

## 2. An explicit local defect polynomial

A starting plaquette is its complete fundamental word in `U_0`. For an
interlevel edge use the complete closed word

\[
 \begin{split}
 W_{t,y,\mu}={}&U_{t+1}(y,\mu)\\
 &\times[U_t(3y,\mu)U_t(3y+\widehat\mu,\mu)
                  U_t(3y+2\widehat\mu,\mu)]^{-1},
       \qquad 0\le t<k.
 \end{split}
 \tag{4}
\]

Its physical anchor on the starting cover is `3^{t+1}y`. The relative
word is based at one common color root, so its trace is gauge invariant.
For either kind of word use the same invariant polynomial

\[
 3-\operatorname{Tr}_{\mathbf3}\operatorname{Ad}W
       =4-(\operatorname{Tr}_{\mathbf2}W)^2
       =\|I-\operatorname{Ad}W\|_{\rm op}^{2}\in[0,4]
 \tag{5}
\]

on real compact fields. The polynomial, rather than its real norm
expression, specifies the complex continuation.

Choose the following constants before any coupling:

\[
 \begin{split}
 R&=3^{60}L,\\
 K&=RL[24S_1(e^{-\sigma})+156],\\
 P&=(6+4k)[4L(R+1)+1]^4,\\
 w_R&=8LR+10L+8.
 \end{split}
 \tag{6}
\]

For a fine site `x`, sum (5) over every starting plaquette whose anchor
has maximum-coordinate distance at most `2L(R+1)` from `x`, and every
word (4) whose physical anchor has that same property. Define

\[
 V(x;U_0,\ldots,U_k)=M_LK^2
              \sum_{\text{these complete cover occurrences}}
                 [3-\operatorname{Tr}_{\mathbf3}\operatorname{Ad}W].
 \tag{7}
\]

There are at most `P` occurrences. On a small periodic quotient, keep
the multiplicities of the indicated cover occurrences. Thus

\[
                      0\le V(x)\le4M_LK^2P.                 \tag{8}
\]

The polynomial is finite, local, gauge invariant and real nonnegative.
It vanishes on every flat history whose levels match exactly, including
arbitrary compatible holonomies. Starting curvature alone would not
have that control: an exact singular flat but mismatched history is
retained in the companion verification.

Join `x` to each word's physical anchor by its coordinate-order fine
path. Retain that connector and the entire word as its declared support.
A level-`t` edge is represented in this support by its full straight
cover segment of length `3^t`, and also retains its actual level and
link-variable tag. This is a declaration of dependence, not replacement
of a coarse link by a product of fine links. Each support is connected
and has at most `w_R+1` fine footprint sites. Every actual gauge variable
still has its original three coordinates and level label.

The support norm below uses this fine footprint, with all tagged variables
at their embedded fine anchors. There are at most `k+1` history-site
labels at one such anchor. If a norm instead counts every tagged
history site separately, reduce its support exponent by `k+1`; the
present weighted norm then dominates it. This finite comparison and
the coordinate count in (20) are explicit; the old one-layer coordinate
count is not reused.

## 3. All-compact gap, with the actual interlevel error

First work on the infinite periodic cover. A localization box consists
of `2R` complete `L`-cells in each direction, hence has fine side `2RL`.
Let `T` be the sum of (5) over its starting plaquettes and all interlevel
defects needed by its actual history paths. Use the increasing-coordinate
tree gauge for `U_0`, and the induced gauge change at every higher-level
root. Each fine link then differs in adjoint norm from identity by at
most `6RL sqrt(T)`: its based loop needs at most three side lengths of
plaquettes. No smallness of `T` is assumed.

The complete Dirac compression changes by row and column norms at most

\[
                         24RL S_1(e^{-\sigma})\sqrt T.
 \tag{9}
\]

Every coordinate-order path between two endpoints in the convex box
stays in it, so the full nonperiodized free compression is the comparison
operator. All twenty-four paths are included in (9).

For a level-`t` edge, its discrepancy from its fully unfolded starting
path obeys the exact product telescoping bound

\[
 e_0=0,\qquad e_{t+1}\le\sqrt T+3e_t,\qquad
                 e_t\le\frac{3^t-1}{2}\sqrt T.              \tag{10}
\]

An entry of `Q_history` uses at most eight edges at each level. Its
unfolded starting path has length at most `4(L-1)`. Its accumulated
interlevel error is at most
`[2(L-1)-4k] sqrt(T)`, which is nonnegative and at most `2L sqrt(T)`.
Together with the tree-gauge error this gives the conservative bound

\[
 \|\text{history transport}-I\|
        \le[24RL(L-1)+2L]\sqrt T\le26RL^2\sqrt T.
 \tag{11}
\]

The two paths in a complete Gram entry therefore cost at most
`52RL^2 sqrt(T)`. Every row or column contains `L^4` entries of absolute
weight `L^{-4}`. Since `kappa_L L<=3`, the complete local error is at most

\[
 [24RL S_1(e^{-\sigma})+52\kappa_LRL^2]\sqrt T
                       \le K\sqrt T.                       \tag{12}
\]

The choice of `R` in (6) has the required localization margin. Indeed
`pi^2<16`, `1-e^{-sigma}>=sigma/2`, and the displayed exact formula for
`S_2` imply

\[
 S_2(e^{-\sigma})<2^{165},\qquad
 2\pi^2M_L S_2(e^{-\sigma})<2^{177}L^2<R^2.
 \tag{13}
\]

The last inequality follows from `3^{120}>2^{180}`. Tensor sine/cosine
localization weights, constant on complete `L`-cells, have squared
differences at most `pi^2|x-y|_1^2/(4R^2)`. The Gram lift commutes with
those weights. The Dirac localization error is consequently at most
`pi^2 S_2(e^{-sigma})/(2R^2)<=1/(4M_L)`.

Use the exact square inequality

\[
                   K\sqrt T\le\frac1{4M_L}+M_LK^2T.         \tag{14}
\]

The local free gap (3), (12), and (14) leave `3/(4M_L)-M_LK^2T`.
For every site where a localization weight is nonzero, its whole box
and each defect required by (10) are included in (7). Sum the squared
weights, retain the localization error, and add (7). This proves

\[
 \boxed{\quad
 \operatorname{Re}[D_b^{\rm cov}(U_0)+V+
             \kappa_LQ_{\rm history}^{\dagger}Q_{\rm history}]
                     \ge\frac1{2M_L}I .\quad}              \tag{15}
\]

The on-site term has no localization error. The full first kernel moment
is finite, so the original cover-to-quotient argument passes (15) to
every compatible finite torus, with all windings and thermal signs.
No lower bound on its number of terminal cells is used.
Every operator norm and test spinor in this argument uses the complete
twelve-coordinate spinor/color block at each fine site. The local gauge
change acts as the identity on all four spinor coordinates and as the
full adjoint rotation on all three colors. No sector is selected for
the gap estimate.

## 4. Full complex neighborhood and actual word atoms

Perturb every history link by its original Pauli exponential
`U_e(z)=U_e exp[(i/2) sum_a z_e^a sigma_a]`, with each component at
radius `rho`. Keep the complex mass disk `|m|<=1/(8M_L)` and choose

\[
 \rho=\min\left\{\frac\sigma{12},\frac1{96k},
 \frac1{8M_L[12S_1(e^{-\sigma/2})+96\kappa_Lk+72M_LK^2P]}
             \right\}.                                    \tag{16}
\]

The Dirac variation is at most `12 rho S_1(e^{-sigma/2})`. A full
history Gram word has at most `16k` actual links, so its variation is
at most `kappa_L(e^{48k rho}-1)<=96 kappa_L k rho`. Each word in (7)
has four actual links; its polynomial variation is at most `72 rho`.
Explicitly, `12rho<=sigma<1/2`, so its trace variation is at most
`3(e^{12rho}-1)<=36rho e^{12rho}<72rho`. This holds on the full
polydisc in (16), for both plaquette and mixed-level words.
All statements are complete absolute Taylor coefficient bounds. Thus
the full link variation is at most `1/(8M_L)`, and (15) gives

\[
 \boxed{\quad
 \operatorname{Re}\mathcal A^+\ge\frac1{4M_L}I,\qquad
 \|(\mathcal A^+)^{-1}\|\le4M_L,\qquad
 \mathcal A^+=\mathcal A+V.
 \quad}                                                    \tag{17}
\]

For `0<beta<=sigma/4`, the following conservative strong scalar-entry
row and column atom budget is valid:

\[
 H=144\left[
 4S_0(e^{-\sigma/2})+\kappa_L e^{48k\rho+8\beta L}+1
                  +6M_LK^2P e^{12\rho+\beta w_R}\right].    \tag{18}
\]

The terms are the full Dirac paths, actual history Gram paths, signed
mass and reserve, and the finite potential atoms. Their lengths are
respectively the full displacement, at most `8L`, zero, and at most
`w_R`. The factor 144 permits complete matrix-entry norms. Supremum
over each real compact center is taken separately for each coefficient
before the sums. No cancellation of gauge-dependent entries is used
to assert this stronger norm.

## 5. Strong inverse, logarithm and the extra history variables

Apply the exact finite-block construction of
[strong_compact_inverse_envelopes.md](../../stage40_connected_20261124/extraction/strong_compact_inverse_envelopes.md)
with `c=1/(4M_L)` and `H+2` in place of its input `H`. The latter
also covers the entire accretive homotopy
`(1-t)I+t A^+`, for `0<=t<=1`. For completeness its choices are

\[
 \begin{split}
 \lambda&=2(H+2)^2/c,\qquad q=\sqrt{1-c^2/[4(H+2)^2]},\\
 B_\ell^{\rm sup}
   &=\frac{(2\ell+1)^4}{\lambda}
                    \frac{1+11q+11q^2+q^3}{(1-q)^5},\\
 t_\ell&=e(H+2)e^{-\beta\ell/2}.
 \end{split}                                               \tag{19}
\]

Choose a finite integer `ell>=max(w_R,8L,1)` such that
`(H+2)e^{-beta ell}<=c/2` and `t_ell B_ell^sup<=1/32`.
Then choose `N>=1` with `(2N ell+1)^4 q^N<=1/32` and put

\[
 \begin{split}
 V_N&=(4N\ell+3)^4,\qquad D_N=12(k+1)V_N+1,\\
 s&=\frac\rho{4D_N},\qquad s_m=\frac1{32M_LD_N},\\
 0<a_*&\le\min\{1,\beta/4,\log(4/3)/V_N\}.
 \end{split}                                               \tag{20}
\]

These selections exist in the stated order. A finite power block has
at most `12(k+1)V_N` history-link coordinates, plus the mass variable.
The common Cauchy factor is `(1-1/(4D_N))^{-D_N}<2`. This is the
required modification of the one-layer theorem; the history variables
are not silently counted as a single link family. The finite footprint
box and all actual variable tags remain in each atom.

The explicit remaining constants are

\[
 \begin{split}
 T_0&=\frac83 B_\ell^{\rm sup},\\
 J_\ell&=16e(H+2)e^{-\beta\ell/4}
 \frac{1+11e^{-\beta/4}+11e^{-\beta/2}+e^{-3\beta/4}}
                       {(1-e^{-\beta/4})^5},\\
 E_0^{\rm root}&=V_N/12+(J_\ell+t_\ell V_N)T_0,\\
 \Lambda_{\rm row}&=144\frac65T_0,\\
 \Lambda_{\rm root}
   &=144\left[\frac65V_NT_0+
                    \frac{36}{25}T_0E_0^{\rm root}\right].
 \end{split}                                               \tag{21}
\]

The same exact series `A^{-1}=T sum_{n>=0}(-E)^n` proves these
strong bounds, including all zero-degree coefficients. Products join
their complete supports at the actual matrix endpoint. The infinite
power is a chain of fixed boxes and complete long-word atoms; it is
not assigned a growing filled ball. Periodic identifications only
decrease coordinate counts and never remove winding words.

The full scalar Pfaffian has its original orientation and the exact
logarithm

\[
 \log\frac{\operatorname{Pf}(C\mathcal A^+)}{\operatorname{Pf}C}
 =\frac12\int_0^1\operatorname{Tr}
 \left[((1-t)I+t\mathcal A^+)^{-1}(\mathcal A^+-I)\right]dt.
 \tag{22}
\]

No integer branch or scalar constant is removed. Charge symmetry,
Majorana reality and the nonzero accretive homotopy make this ratio
positive on real compact histories at real admitted mass. Its strong
rooted coefficient budget at (20) is at most

\[
 \begin{split}
 J_*&=16e(H+2)
       \frac{1+11e^{-\beta/2}+11e^{-\beta}+e^{-3\beta/2}}
                         {(1-e^{-\beta/2})^5},\\
 B_{\rm Pf}&=\frac12\left[e(H+2)\Lambda_{\rm root}
                                      +J_*\Lambda_{\rm row}\right].
 \end{split}                                               \tag{23}
\]

For the first bound, a length-`w` atom whose support contains a fixed
root has at most `(2w+1)^4` initial positions; sum the fourth-power
geometric series. The trace is a subset of the complete scalar-entry
root sum. Formula (23) therefore includes the entire vacuum coefficient,
not only a background derivative.

## 6. Exact compensation and its two different budgets

For any complete interaction `V_j`, the reference change is exactly

\[
 \begin{split}
 e^{-\lambda^TC(D_b^{\rm cov}+m)\lambda/2+V_j}
 =e^{-\lambda^TC(D_b^{\rm cov}+m+V)\lambda/2}
   e^{V_j+\frac12\sum_xV(x)\lambda(x)^TC\lambda(x)}.
 \end{split}                                               \tag{24}
\]

It changes no field, source, Haar measure or normalization. The added
quadratic in the second exponential is mandatory.

At fine fermion radius `h_fine` its complete strong global rooted
budget, at exponent `a<=a_*`, is bounded by

\[
 B_{\rm comp}=36h_{\rm fine}^2M_LK^2P(w_R+1)
                      e^{12s+a(w_R+1)}.                    \tag{25}
\]

There are six full canonical monomials in `lambda(x)^T C lambda(x)/2`.
For each of the at most `P` translation templates, a fixed root lies
in at most `w_R+1` translated supports. Actual nested-grid restrictions
only reduce this count. The polynomial (5) has coefficient majorant
`6e^{12s}`. These facts prove (25), including intermediate-link roots.

Suppose a real history obeys the intrinsic conditions (3)--(4) of
[curved_grouped_fermion_mean.md](../../stage45_20261124/curved_grouped_fermion_mean.md)
with fundamental threshold `epsilon`. At direct history-link radius
`s`, the complete factorization of (5) gives instead

\[
 B_{\rm comp}^{\rm GOOD}
 \le9h_{\rm fine}^2M_LK^2P(w_R+1)e^{a(w_R+1)}
                         [2\varepsilon+e^{12s}-1]^2.
 \tag{26}
\]

Indeed `3-Tr Ad W=(1/2)Tr[(I-Ad W)(I-(Ad W)^{-1})]`.
Both complete factors have majorant `2epsilon+e^{12s}-1`.
This retains their constant values and all Taylor degrees.
Reducing `epsilon` and the direct link radius gives any prescribed
positive GOOD budget, with the finite global budget (25) unchanged.

The grouped GOOD mean is also retained quantitatively. In the notation
of the cited curved theorem let its actual zero-mass inverse and mean
have row bounds `2R_0` and `1/16`. If the common reduced domain obeys

\[
 e^a|m|_{\rm coefficient}
   +\frac32M_LK^2P e^{a(w_R+1)}
                      [2\varepsilon+e^{12s}-1]^2
                     \le\frac1{4R_0},                     \tag{27}
\]

the exact resolvent series in `m+V` gives a stabilized mean row below
`1/8`. Take the common support exponent and coefficient radii smaller
than both proved domains before applying (27). This is a GOOD-domain
coefficient assertion. The all-compact gap (17) alone does not imply
a globally contractive mean.

## 7. Scope for mixed integration

All matrix/reference hypotheses required for a charged Majorana forest
are now verified on the actual grouped history, with strong individual
coefficient envelopes and true background supports. The full normalized
Gaussian used for calculation is this nonsingular reference, while the
physical unnormalized polynomial is exactly (24), including every
saturation coefficient on singular physical fibers.

The companion proof supplies its complete grouped source identity,
strong fine radius, global scalar/source budget and mixed forest
constants. A stationary substitution of the intermediate gauge fields
still needs its actual full coefficient/support bounds; the direct
history variables in (20), (25), and (26) are not silently identified
with that different norm. The scalar action divided by `g^2`, its
global compensation and the eventual physical terminal normalizer are
not supplied by (15)--(27). No milestone credit is claimed here.
