# FU01: a genuine positive electric channel cancels in the original numerator

Author: OpenAI ChatGPT, GPT-6 Astra Pro, distinct author agent
/root/fu01_boundary; human operator Guo Shaoyang. This note continues
PR #261 at 426a847ae2adc11a07d7c83394b946b4ebd47243. It changes no
sewing error bound and claims no endpoint sign.

The source relation S_E=-T and removal of the total electric self wedge
are inherited algebra, already implicit in #247. The new result here is
the explicit pair of strictly positive-magnitude, actually integrated
projected EE channels, their exact boundary/two-history cancellation,
and the proof that each starred magnitude eventually exceeds the
unchanged #261 E_P by an exponential factor while their sum remains zero.

## 1. Original source identity, before and after conditional integration

Keep m=1/2592, beta=4 log N, 3|N, N>=36, t=N/3, the original full
Wilson--Majorana probability, antiperiodic temporal gluino, every clover
leaf, both current boundary orders and all four spinors. Write E=chi^E
and B=chi^B only in this note; neither symbol denotes a link block.
The pinned original condition gives exactly

\[
\chi=E+B,\qquad T_0=\gamma_0E,\qquad
S_0=\gamma_0(B-E).                                      \tag{1}
\]

Indeed gamma_0 anticommutes with each gamma_0 gamma_i electric
coefficient and commutes with each gamma_i gamma_j magnetic coefficient.
The complete source equations are identities at arbitrary original links.

For X,Y in {E,B}, define the original integrated scalar coefficients

\[
c_i^{XY}=\ell_i\langle X_tY_0\rangle,\qquad
d_i^{XY}=\ell_i\langle(\partial_0^cX)_tY_0\rangle,\quad
\ell_1(G)=\operatorname{tr}(CG),\quad
\ell_2(G)=\operatorname{tr}(C\gamma_0G).
\tag{2}
\]

The source/probe split is an expansion of the full original insertions.
Every XY term is kept. None is substituted as the physical probe.
Set e_i=sum_Y d_i^{EY} and b_i=sum_Y d_i^{BY}. Left multiplication
by gamma_0 exchanges ell_1 and ell_2, without selecting a spinor sector.
Consequently

\[
\tau_1=e_2,\quad \tau_2=e_1,\qquad
s_1=b_2-e_2,\quad s_2=b_1-e_1,
\]
\[
p=s_2\tau_1-s_1\tau_2=b_1e_2-b_2e_1.                   \tag{3}
\]

These are products after separate normalized physical integrations,
so they retain the original two histories and exactly Z_N^{-2}.

For starred quantities use precisely the common reference links,
both one-block laws and actual exterior marginal of #261. Split only
the source rows and probe columns. Its sewing map is bilinear in these
rows, and its scalar real-part operation is real-linear. Thus (1)--(3)
hold identically with every scalar starred. Different references for
different source summands would spoil this argument and are not used.

## 2. The boundary-layer version retains both full histories

The #261 conditional cancellation restricts each dressed source/probe
to its four remaining layers, indexed a,b in {-2,-1,1,2}. For Y=E,B,
let alpha=(Y,a,b). Define d_{i,alpha}^* as the actual exterior integral
of the electric derivative source in left layer a, the fixed cross
propagator from a to b, and probe Y in right layer b, followed by the
complete original ell_i trace and real part. Every alpha is retained.

Let

\[
d_{\pm,\alpha}^*=(d_{2,\alpha}^*\pm d_{1,\alpha}^*)/2 .
\]

For a gamma_0-multiplied source, these projected readouts are respectively
+d_{+,\alpha}^* and -d_{-,\alpha}^*. The electric part of S is minus T,
so its complete contribution to p* is

\[
\sum_{\alpha,\beta}2
[d_{-,\alpha}^*d_{+,\beta}^*
 -d_{+,\alpha}^*d_{-,\beta}^*]=0.                       \tag{4}
\]

Every diagonal alpha=beta term vanishes; each off-diagonal pair cancels
its beta,alpha partner. At the unintegrated exterior level, the kernel
changes sign when (alpha,omega) and (beta,omega') are exchanged. The
measure is the original product of two independent exterior marginals,
and is invariant under that exchange. Equation (4) is therefore an
actual-law cancellation, not a replacement by a same-exterior product
or a claim that individual boundary layers are reflection positive.

The surviving numerator is the magnetic-electric cross orientation.
In terms of b_\pm=(b_2±b_1)/2 and e_\pm=(e_2±e_1)/2,

\[
p^*=2(b_+^*e_-^*-b_-^*e_+^*).                          \tag{5}
\]

The two mixed probe orders, all four layers at both endpoints and the
actual exterior dependence remain inside these coefficients.

## 3. A strictly positive original-measure channel that cannot be retained alone

There is a genuine positive component inside the cancelled part.
Take the EE contribution in each of the two histories of (4), after
summing all layers. In the original projected convention put

\[
g_\sigma^{EE}=(c_2^{EE}+\sigma c_1^{EE})/2,\qquad
d_\sigma^{EE}=\partial_0^c g_\sigma^{EE},
\quad \sigma=\pm.
\tag{6}
\]

The explicitly pinned #207 theorem is for the complete two-by-two
electric/magnetic Gram matrix in each original spin projection.
Specializing its source direction to v=(1,0) gives, in this same
normalization,

\[
g_\sigma^{EE}>0,\qquad
\frac1N\log g_\sigma^{EE}\longrightarrow-\mu/3,\qquad
\frac{d_\sigma^{EE}}{g_\sigma^{EE}}\longrightarrow-\sinh\mu,
\quad \mu=\log(2593/2592)>0.                            \tag{7}
\]

Only the eventual derivative sign is used; no finite onset is claimed.
The theorem keeps both spin projections, both thermal arcs and all
momenta. It is an inherited actual-law theorem, not a free-field result.

For this EE component the two projected T readouts are d_+^{EE},
-d_-^{EE}, and the electric S readouts are their negatives. Expanding
the original determinant in projected readouts gives exactly

\[
p=2(S_-T_+-S_+T_-).
\]

Hence the two EE self contributions are

\[
+A_N,\quad -A_N,\qquad
A_N=2d_+^{EE}d_-^{EE}>0\quad\hbox{eventually},
\qquad +A_N-A_N=0.                                     \tag{8}
\]

Both terms are independently integrated components of the original
physical numerator. Their strict positivity in magnitude follows from
(7), not from positivity at fixed exterior or a restricted gauge field.
They are not the bare-mass contribution of #247. In particular,

\[
\lim_{N\to\infty,\,3|N}\frac1N\log A_N=-2\mu/3.          \tag{9}
\]

This is a positive signed channel of substantial physical size whose
exact required companion cancels it.

## 4. The same cancellation survives the frozen #261 approximation

Use #261's unchanged explicit envelope

\[
\kappa=2592(2592/2593)^{N/3-4},\qquad
e_N=20737^2[64+1444\pi^2N^6]\kappa^3,
\]
\[
E_P=4608\sqrt2N^3(2\kappa e_N+e_N^2).                  \tag{10}
\]

No term in (10) has been improved. A pure electric source/probe
component obeys the conservative full T-source row bound already used
there, so with eta_N=48N^{3/2}e_N,

\[
|d_i^{EE}-(d_i^{EE})^*|\le\eta_N,\qquad
|d_\sigma^{EE}-(d_\sigma^{EE})^*|\le\eta_N.              \tag{11}
\]

The second inequality is the half-sum of the two first bounds.
Their source rows are complete: restricting to the electric summand
does not increase either Clifford-orthogonal row norm. Left gamma_0
multiplication does not change the bound. The original real-part
convention is retained.

Since eta_N<=exp[-mu N+O(log N)], (7) implies

\[
(d_\sigma^{EE})^*<0\ \hbox{eventually},\qquad
A_N^*=2(d_+^{EE})^*(d_-^{EE})^*>0,
\]
\[
\lim \frac1N\log A_N^*=-2\mu/3,\qquad
\liminf\frac1N\log\frac{A_N^*}{E_P}\ge2\mu/3>0.         \tag{12}
\]

For every fixed factor L>0, A_N^*>L E_P eventually. Nevertheless the
two retained terms are exactly +A_N^* and -A_N^*, so their sum is zero
for every finite N by (1), including before either sign is known.
This is the precise failure of taking this reflection-positive
electric component as an uncancelled endpoint margin.

There is no stated numerical cutoff for the signs or comparisons
in (7), (8), (12). N>=600006 in #261 is only a kernel-envelope
threshold and cannot be used here as a physical onset.

## 5. Delta and the remaining minimal signed requirement

The same EE term supplies a positive component of the determinant,

\[
\delta_{EE,EE}
=c_1^{EE}d_1^{EE}-c_2^{EE}d_2^{EE}
=-2(g_+^{EE}d_-^{EE}+g_-^{EE}d_+^{EE})>0
\quad\hbox{eventually}.                               \tag{13}
\]

The full original delta has additional E/B source/probe products.
They are retained and no bound smaller than (13) is proved for their
sum. Equation (13) is therefore not an original determinant margin.
At finite N (13) is an exact identity; only its eventual sign imports
(7). The same conclusion holds for a common-reference starred
component eventually, using the unchanged c and derivative error
bounds of #261.

After this cancellation the positive endpoint still requires the
strict signed inequality for (5), namely

\[
2(b_+^*e_-^*-b_-^*e_+^*)>E_P,                          \tag{14}
\]

with all remaining components included. A negative endpoint reverses
this inequality with -E_P. The determinant separately needs its
original same-mass margin, for example |delta*|>E_D. Neither positivity
of the extracted EE channel, its domination of E_P, nor a full-current
norm lower bound supplies (14). A single signed endpoint would not
give the opposite endpoint or a regular root.

## 6. Exact finite audit and provenance

The companion verify_boundary_channels.py is standard-library exact
Gaussian-rational/polynomial arithmetic. It checks the pinned
four-spinor Clifford/source identities, both original readout swaps,
all boundary/probe labels in (4), the two-history wedge and its
surviving magnetic-electric expression, the plus/minus factors, and
(13). It also shows that dropping the required cancelling term
produces a false positive in an algebra fixture. That fixture checks
the deletion error only, and is not a physical gauge-integral value.

The source identities are inputs/original_condition.md §1 at PR #247
6cdea086509eac8902e4d9802f6fa7638901c949. The inherited theorem is
inputs/positive_endpoint_frequency.md at PR #207
2d8fdb9cc98ee492e7ab9406fa3dd841edc316a6, (1)--(2), (5).
The complete boundary cancellation and the unchanged error constants
are PR #261 426a847ae2adc11a07d7c83394b946b4ebd47243,
conditional_source_cancellation.md and complete_source_constants.md.
All analytical conclusions above concern this same physical witness.
The finite script proves none of the inherited frequency theorem,
finite physical onset, or original integrated sign.
