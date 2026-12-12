# R168: true simultaneous retained submasks selected by held coherence

D06 Issue #300 / PR #303, original Wilson–Majorana, Renko6626,
native ChatGPT GPT-6 Astra root. Exact parent b18b48ca714ddd9d532e386022dbe32c006bfd05,
frozen criterion 496b64b7c802cf87e13431a8b22630ea45a352a2. Use the
genuine retained marginal \(\widehat\mu_*\) of the R163 smooth positive
representative. Inputs: R167 coherent_retained_singleton167.md
d381822f38841d79237cf58e599a194c8a1a8dd0, R165 retained_fermion_hessian165.md
8cee5ac717ed2d3facd0214323414b976f412643, R154 mask_gap154.md
199289fca28db4431575d9f1cfdf02c29449ab5c, R154 sharp coloring reviewed
in mask_gap_review154.md 6f163c716e4761f1edce4de00e525286f8649507.
Same strict inner homogeneous selected mass, even equal all-AP,
\(\beta=4\log N\), \(H=C(1+\log\beta)^2\). No signed conditional.

## 1. Bounded conflict graph and an exact adaptive held field

Integrate one fixed full F4 color, or a predetermined trimmed subset
thereof. Start from a distinct *second* F4 color, possibly trimmed as
well. Put a conflict edge between two second-color links if their
incident faces reach the same first edited star. Each second link
reaches at most six first stars; a first star has at most six second
links, at most one per face. Thus the conflict degree is at most 30.
Choose any deterministic proper coloring with at most 31 groups
by the greedy bounded-degree algorithm. The groups need not have
equal size. Later choosing one uniformly gives every eligible
second link the same \(1/31\) opportunity by padding empty groups.
No two links in a group share a first star or a literal Wilson face.

Fix one such deterministic group \(B\) and call the retained variables
outside it \(Y\). For each \(e\in B\), evaluate only the **local cone**
part of the R167 certificate from its affected first stars and the
held-only faces it meets. This is a function of \(Y\), not any of the
values \(U_B\): each relevant first star reads at most one B link over
all its six faces, and that is exactly the variable removed when
constructing the coefficients \(A_j\); the held-only faces have no
other B link. Let \(G=G(Y)\) be the group members whose local cones
pass. Freeze the other B coordinates and define the held observation
\(\mathcal M=(Y,G(Y),(U_e)_{e\in B\setminus G(Y)})\).
This is a genuine disintegration, not rejection of samples according
to a test of adjustable variables. Conditional on it the set of active
links and all geometric coefficients are fixed. Let \(A(\mathcal M)\)
be the event that every first star touching no good coordinate has
norm at least \(3/8\), computed using the frozen values. This event
is held by construction. On \(A\), for every choice of \(U_G\) the
first staples are strong: those touching a good coordinate have
norm at least 1 by R167, and the remaining ones are fixed.

In this actual certificate fiber, the exactly integrated pure-gauge
retained density is a product over \(G\) of its single-link
R167 weights, up to a held multiplier: every integrated star or
unintegrated face touches at most one such coordinate. The induced
fermion correction \(F_{\rm eff}\) remains the complete interacting
log quotient of R165, not a product. All its actual held-link Hessian
norm bounds apply on the **entire** good product, since the first
strong class there is an open neighborhood of every point.

## 2. A true joint gap in an extensive but separated retained submask

For each \(e\in G\), freeze all other active good links. Its local
cone and unaffected-first strong assumptions are still valid. The
actual scalar diffusion of this conditional has gap ≥\(c\beta\) by
R167. In the full certified product let \(V\) be its negative
log-density, let \(L_e=-\Delta_e+\nabla_e V\cdot\nabla_e\),
and \(L=\sum_{e\in G}L_e\). The independent pure-gauge factors have
zero off-diagonal Hessian. The off-diagonal part of the complete
fermion relative Hessian is bounded in operator norm by \(2H\)
using the full R165 bound and its diagonal compression. Use exact
conditional Bochner as in R154, including the positive mixed
derivative squares and the scalar one-site gap, to get
\[
 \|Lf\|_2^2\ge(c\beta-2H)\sum_{e\in G}\|\nabla_e f\|_2^2.
\]
On the compact connected product this implies gap ≥\(c'\beta\)
for large \(\beta\). This is a **simultaneous** extensive
conditional on selected separated good links, not the full second F4
color (which has shared first stars and a serious gauge Hessian).
No uniform pointwise positive Hessian of an individual retained
potential was used. Empty \(G\) is trivial.

The resulting heat bath \(P_{\mathcal M}\) is conditional expectation
under \(\widehat\mu_*\). If using diffusion to approximate its draw,
use the true diffusion on certified held fibers (preserves their
conditional law) and the exact \(P_{\mathcal M}\) on remaining
fibers. Both choices depend only on \(\mathcal M\), so the glued
kernel is genuine \(\widehat\mu_*\)-stationary and self-adjoint.
This is not a kernel of the original unintegrated \(\mu_*\) until
an explicit compatible first-color lift is supplied.

At homogeneous base mass, R167 gives fixed-link local cone failure
at most \(C N^{-9/16}+\mathrm{sp}\) under the actual retained law.
Do not union over the B links. Instead the expected number of
excluded links is at most \(|B|(C N^{-9/16}+\mathrm{sp})\), and
the expected weighted excluded sum has the same relative factor
for any deterministic nonnegative weights. The event \(A^c\)
is a subset, on a true original sample, of the old R154 first-mask
strong failure: the unaffected stars have exactly their actual
original sample values. This costs \(O(N^{-547/32})+\mathrm{sp}\),
a first-mask bound already proved, **not** a union over new cone
failures. No bound follows for a random slow-mode gradient
concentrating on excluded coordinates.

## 3. Spatial conditional screening on the same selected submask

The selected product also has a quasilocal weighted covariance
bound. Write \(A_{\rm mix}\) for its off-diagonal Hessian. Its global
operator norm is \(\le 2H\). For disjoint sets of held-link
directions at distance \(D>C R\), R165 gives the actual
relative-fermion Hessian mixed block norm
\(\le C\exp[-c(D-C R)/\beta^2]\) with \(R\le C\beta^2\log(2+\beta)\).
The pure part is still exactly separated. This is an operator bound
between arbitrarily supported direction vectors, not an entrywise
summable claim.

For a fixed coordinate support \(S_0\) in the selected fiber, let
\(W_{ee}=\exp[\lambda d(e,S_0)]\), \(\lambda=c_0'/\beta^2\)
with a sufficiently small fixed \(c_0'>0\). Partition the finite
torus into cells of side \(R_c\asymp\beta^2\log(2+\beta)\), large enough
for the near range. On near cell pairs the block norm of
\(W A_{\rm mix}W^{-1}\) is at most \(2H e^{C\lambda R_c}\);
there are only a fixed number of near neighbors. At cell distance
\(k\) beyond an enlarged fixed near radius, their separation is at
least \(c k R_c\) and the R165 exponential beats the weight ratio
by \(e^{-c' k R_c/\beta^2}\). Four-dimensional cell shells count at
most \(C(1+k)^3\), so their tail row and column sums are bounded
uniformly. Choose \(c_0'\) small so \(H e^{C\lambda R_c}=o(\beta)\).
The block row/column Schur estimate thus gives
\(\|W A_{\rm mix}W^{-1}\|=o(\beta)\) on every certified fiber.

For a centered smooth \(g\) with gradient support \(S_0\), solve
\(L u=g\) on that true fiber. The weighted integrated R154 proof
uses only the scalar conditionals' gap and the off-diagonal norm
above, not exact finite range, so
\(\|W\nabla u\|_2\le C\beta^{-1}\|\nabla g\|_2\).
For a smooth \(f\) with separate gradient support, integration by
parts gives an actual conditional covariance bound
\[
 |\operatorname{Cov}(f,g)|
 \le C\beta^{-1}e^{-c' d/\beta^2}\|\nabla f\|_2\|\nabla g\|_2.
\]
All exteriors and the adaptive set are fixed in this calculation.
This does not assert covariance decay of the retained predictions
after averaging their held exteriors, a heat comparison against the
full previous mask, or the unresolved physical angular source.



## 4. The actual first-retained mass gets screened within this second fiber

For the untouched mass profile, set \(m_x=\partial_{v_x}F_{\rm eff}\).
By R165 it is the genuine first conditional mean of the original
smooth mass reader, with the correct positive normalization. Its
supremum is bounded by the original one-site trace-force cap.
On certified fibers the full retained mixed mass/link Hessian gives
\(\|\nabla_G m_x\|\le CH\). For directions supported beyond distance
\(D>CR\) from \(x\), the R165 separated mixed normalizer estimate bounds
that whole gradient component in norm by
\(CH\beta^{-1/2}e^{-c(D-CR)/\beta^2}\).
Taking fixed-width spatial shells of width \(R_c\) and \(\lambda\) as
in Section 3 (decrease its constant if necessary) yields
\[
 \|\exp[\lambda d(e,x)]\,\nabla_G m_x\|_2\le\operatorname{poly}\beta .
\]
The near factor is only \(e^{O(\lambda R_c)}=\operatorname{poly}\beta\);
the norms of whole exterior shells, not a sum over individual
tangents, are used. We may also take this bound in the actual
conditional \(L^2\) since the deterministic estimates are uniform.

The weighted Poisson estimate in Section 3 applies to a quasilocal
reader \(m_z\) by using \(\|W_z\nabla m_z\|_2\) on its right, where
\(W_z=e^{\lambda d(e,z)}\). The geometry
\(d(e,x)+d(e,z)\ge d(x,z)\) bounds
\(\|W_z^{-1}\nabla m_x\|_2\) by
\(e^{-\lambda d(x,z)}\|W_x\nabla m_x\|_2\).
Consequently in the actual certified conditional
\[
 |\operatorname{Cov}_{\widehat\mu_*}(m_x,m_z\mid\mathcal M)|
 \le\operatorname{poly}\beta\, e^{-c' d(x,z)/\beta^2}.
\]
On missing first-strength exteriors the genuine covariance is
bounded by the original uniform source cap; their probability is
\(O(N^{-547/32})+\mathrm{sp}\). Thus the same bound after absolute
exterior averaging has just this old exceptional term. With the enlarged held field \(\mathcal M\prime\) that also reveals all second variables on the weak branch, the weak-branch covariance is identically zero; this is a different conditional kernel. Even when cone badness
selects many fixed links, the theorem is on the exact residual
selected fiber and does not treat the excluded links as resampled.
For lattice distances \(d\ge N^\varepsilon\) the displayed exponential
beats fixed powers of N; a polynomial spatial sum and physical
price must still keep the explicit old rare factor. The total
covariance tower leaves
\(\operatorname{Cov}(\mathbb E[m_x\mid\mathcal M],
                   \mathbb E[m_z\mid\mathcal M])\)
entirely unchanged and uncontrolled. In particular this is not an
estimate of the full held or angular covariance.
