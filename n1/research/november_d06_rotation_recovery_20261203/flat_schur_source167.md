# R167: the flat conditional Schur source has a fast spectral profile

D06 Issue #300 / PR #303, Renko6626, original Wilson–Majorana.
Native ChatGPT GPT-6 Astra root. Parent 757581676bcc9c82f6413dee0b21aa0df3a0dc09,
frozen 496b64b7c802cf87e13431a8b22630ea45a352a2. Inputs:
R166 two_color_diffusive_schur166.md 634574931091bedfa8a055d588a8c6ff6da01010,
R162 shared_tree_masks162.md f94a4b86077f7fdfcfa5b3c94702811c4bdc9fa0,
R160 literal_flat_maxwell160.md 0826684d33eeaa6944e099370c4fe84be869b6dc,
and R165 endpoint_martingale165.md 17ba9d37096d4a12c0a79b7782643dd72b734596.
This is an auxiliary **flat Gaussian conditional innovation** result.
The actual retained measure and its mass-source overlap are not assumed.

## 1. Exact conditional split, including the linear term

Use the exact-curl Maxwell Gaussian, with the R160/R162 whitening
(put the physical \(4/\beta\) factor in the source tensor). For two
selected distinct F4 colors, write \(d_i\) for curl of primitive links
supported on their editable masks, possibly trimmed. The remaining
linear exterior is fixed with four period slots wholly held. Its
innovation curl subspace is \(E_{12}=\mathrm{im}(d_1,d_2)\): given
two primitive representations with the same exterior class, subtract
an additive gradient agreeing with their difference on the held
coordinates, thereby putting the difference in the union of the two
masks (and retaining the matched periods). In a shared tree chart this
is also the direct zero-on-exterior representation; unprotected
geometry can equivalently be read in the additive quotient. All affine
fiber statements below refer to the induced exterior observations;
unconditional bounds integrate them under the Maxwell marginal.

Let \(R_1\) be the orthogonal projector onto \(\mathrm{im}\,d_1\), and
\(J=(I-R_1)d_2\). Then \(Q=J^*J\) is the Schur form of the actual flat
curl shape from R166. On \(\ker(Q)^\perp\) set \(C=J(Q|_{\ker^\perp})^{-1/2}\).
It is an isometry into curl space and orthogonal to \(\mathrm{im}\,d_1\).
The original standard Gaussian curl decomposes orthogonally as
\[
 F=F_H+Z_1+CW ,
 \quad F_H=\Pi_{E_{12}^\perp}F,\quad Z_1=R_1F ,
 \quad W=C^*F .
\]
Here \(E_{12}^\perp\) is taken inside the exact curl space. The three
terms have independent standard Gaussian laws on their subspaces,
and \(F_H\) is the exterior representative. Null primitive coordinates
do not enter the curl or the source. The held labels are fixed or
independently attached as in R162; we do not integrate the periods as
additional active variables.

The literal R160 centered flat source mode has complex symmetric Wick
tensor \(K_p\) with \(\|K_p\|_{\rm op}\le L/\sqrt V\),
\(L\) a fixed polynomial in \(1+\beta\), uniformly in its momentum.
After integrating the first block, then subtracting the mean at the
given two-color exterior, its second-color innovation is exactly
\[
 q^\circ_H(W)=
  :W^T(C^*K_p C)W:
    +2 W^T C^*K_p F_H .
 \tag{1}
\]
All bases can be taken real before complexifying the Fourier source;
the Wick notation means subtract the conditional standard Gaussian
trace. In particular one cannot silently drop the linear component
at a nonzero retained exterior, and the *held-only* constant that was
subtracted is not controlled here.

## 2. Source spectral measure of the normalized Schur OU

In the second primitive coordinate quotient the normalized flat
positive generator is the Ornstein–Uhlenbeck loss with quadratic
potential \(a^T Q a/2\). In the standard Gaussian \(W\)-coordinate its
drift is \(Q\) and diffusion covariance \(2Q\); the first-chaos loss
is \(Q\), and its second-chaos loss is \(Q\otimes I+I\otimes Q\).
This specifies a comparator, not the original Maxwell mask update,
and the exterior is frozen under it. The overall Wilson \(\beta\)
factor is not left in the OU time: use normalized \(Q\) as in R166.
The direct-integral operator \(B\) acts with those conditional
generators while \(F_H\) is held, and the source (1) is conditional
mean zero.

For the quadratic chaos, the spectral projection at \([0,\eta]\)
can have its first slot only in \(1_{[0,\eta]}(Q)\), because the two
positive tensor slots commute. The Wick Hilbert–Schmidt convention
contributes a fixed factor 2. The one-slot tensor norm is no more than
\(L/\sqrt V\), since \(C\) is isometric. Thus the mass of this
projection is at most \(C L^2 V^{-1}\mathrm{rank}\,1_{[0,\eta]}(Q)\).
For the linear chaos let \(P=1_{[0,\eta]}(Q)\).
The expectation over the actual **Gaussian** held marginal is
\[
 \mathbb E_H\|P C^*K_p F_H\|^2
 =\| P C^* K_p \Pi_{E_{12}^\perp}\|_{\rm HS}^2
 \le L^2 V^{-1}\mathrm{rank}\,P .
\]
For an arbitrary deterministic held exterior this linear estimate is
not justified. Combining the orthogonal parts of (1) with the sharp
R166 count gives
\[
 \nu_{q^\circ,B}([0,\eta])
 \le C L^2(\eta^2+V^{-1}),\qquad 0<\eta\le1 .
 \tag{2}
\]
The total mass is \(O(L^2)\); the \(Q\) operator norm is uniformly
bounded by the finite-incidence curl norm. This holds also with R166
trimming by its min–max bound, which does not furnish a trimmed minimum
positive eigenvalue.

The identity \((x+\tau)^{-k}=\int_x^\infty k(\eta+\tau)^{-k-1}\,d\eta\)
and Tonelli give, for \(0<\tau\le1\),
\[
 \begin{split}
 \langle q^\circ,(B+\tau)^{-1}q^\circ\rangle
   &\le C L^2(1+V^{-1}/\tau),\\
 \langle q^\circ,(B+\tau)^{-2}q^\circ\rangle
   &\le C L^2(\log(2/\tau)+V^{-1}/\tau^2).
 \end{split}
\]
Without trimming, nonzero \(Q\) eigenvalues are ≥cN^-2 by R166 on
the discrete Bloch grid and after omitting the k=0 null branch.
Then the unregularized bounds are \(CL^2\) and \(CL^2\log(2+N)\)
respectively by choosing \(\tau=N^{-2}\) and comparability of
\(\lambda+\tau\) with \(\lambda\). No such use of a smallest
positive eigenvalue after arbitrary trimming. At the R157 scale
\(\delta=a^{4/3}\), the isolated ideal innovation's squared slow
contribution after physical price \(a^{-2}K^8\) is
\(O(\operatorname{poly}\beta(a^{34/15}+a^{38/5}))\).

## 3. A conditional one-terminal budget with these exact OU transitions

Suppose a co-adapted paired process has one exact unit-time step of
this frozen-exterior OU comparator, stationary Gaussian marginal
initially, and true chosen actual heat-bath macro steps with stationary
actual marginal. It must have these conditional marginals given the
full joint past. This is a separate prospective comparison protocol
from R164's Maxwell heat-bath comparator. Let \(P_G=e^{-B}\) and \(P_W\)
be its paired actual marginal. If a chart is randomized, make the
argument in each fixed chart, then average as in R165.

The direct-integral spectral CDF (2) implies
\[
 \|P_G^M q^\circ\|\le CL(M^{-1}+V^{-1/2}),\qquad
 \|P_G^j q^\circ\|^2-\|P_G^{j+1}q^\circ\|^2
 \le CL^2[(j+1)^{-3}+V^{-1}(j+1)^{-1}].
\]
For the second estimate \( (1-e^{-2x}) e^{-2jx}\le
C(j+1)^{-1}e^{-jx}\) for \(j\ge1\), with \(j=0\) from the norm;
integrate (2). Now pair backward martingales under the joint past
just as in R165. Every actual increment squared is ≤\(2E_W(u)\)
if \(P_W\) is a positive reversible contraction, as for the original
and R166 replacements. The square roots of the comparator increments
sum to at most \(CL(1+V^{-1/2}\sqrt M)\).
The terminal overlap, after averaging the comparator held labels in
the stated stationary Gaussian law, is therefore bounded by
\[
 CL\big[(M^{-1}+V^{-1/2})\|u\|
       +(1+V^{-1/2}\sqrt M)\sqrt{E_W(u)}\big].
\]
Take \(M=\lceil\delta^{-1/2}\rceil\asymp a^{-2/3}\)
to give amplitude \(O(\operatorname{poly}\beta\,a^{2/3})\) on the
actual \(\delta\)-slow sector, squared at price \(a^{14/15}\).
A strict power \(M\gg a^{-1/5}\) already suffices for the comparator
error by restricting to the last
\(\min(M,\lceil\delta^{-1/2}\rceil)\) steps. This does **not** establish
the required actual \(o(a^{1/5})\) mass-source overlap against (1);
in particular freezing the Gaussian exterior and omitting its constant
held prediction are real modeling restrictions. No equality with the
old heat, no proof at a nonflat physical Wilson exterior, and no D06
closure follows.

