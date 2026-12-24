# All 68 matching tests on both actual densities

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C15. Li Botao, operator. OpenAI Codex GPT-6 /root,
24 December 2026 UTC. Use [jets (1)–(4)](overlap_full_activities_jets_dec24.md)
at **aac2d942b3b95e484ee57579fe3cbd6cad1a0b58**.
Here $b=3,9$ and $n=N/b$.

## 1. Actual matching prescription

Apply [the real extraction §§3–5](continuation40/uv/full_real_output_extraction.md),
blob **bc72f6c2bee444a82cdc8f815768874120553b2f**,
to the logarithm on the identity patch of [scales §3](overlap_full_activities_scales_dec24.md).
Take the positive exponent throughout. Denote any of
the following linear readings by $\mathcal T$.

* Use the untagged scalar at zero fields and identity links
  divided by $V_b=n^4$ for the vacuum.
* For the quadratic $\chi_b^T C'M\chi_b/2$ at identity
  take the shortest displacement Fourier interpolant $M(p)$.
  Use each shortest lift with equal weight at ties, including
  the sign of each temporal winding. The row can be based
  at the origin, or averaged over the translated rows with
  the cut translated. For a Clifford word $B$ of length
  $0,3,4$ take $\operatorname{Tr}_{s,c}(B^\dagger M(0))/12$.
  For a word of length $1,2$ take
  $\operatorname{Tr}_{s,c}(B^\dagger\partial_{p_\mu}M(0))/(12\mathrm i)$
  for each direction $\mu$. Use distinct increasing indices in
  each word. The trace includes spin and adjoint color.
* For the 21 clover pairs use the twenty quadratic and one
  fourth-order scalar probes and the inverse of
  [the exact certificate](../stage40_connected_20261124/extraction/finite_cutoff_gauge_probes_certificate.json),
  blob **4d7d4cac645fbbbff8a41714a8ae44df8e96c615**.
  Keep its link arguments $t k_e(-\mathrm i\sigma_3/2)$
  with $t$ the probe variable. In the sphere chart the
  norm per unit $k_e$ is $1/2$. Here $\sigma_3$ is the
  third Pauli matrix.

There are $1+6+40+21=68$ readings. The first two groups
use the constant and central difference symbols $1$ and
$\mathrm i\sin p_\mu$, with trace orthogonality.
The last inverse has total absolute column sums less than
$462$ on the second-order group and $30$ on the last column
by (11) of real extraction. All its real link probes are
supported on at most 81 base sites. Thus each is continuous
in jets (3). For the first momentum derivative this uses
$\sup_{d\ge0} d e^{-s d}\le1/(es)$ on the separation $d$
of two slots, with $s$ the positive support exponent.
Consequently
$$
 \left|\mathcal T(\log\rho_b)
   -\mathcal T(B_b-\beta S_*+ F_0+\beta^{-1}F_2)\right|
                                          \le C\beta^{-2}.           \tag{1}
$$
The scalar readings grow at most linearly in $\beta$
and the fermion ones are bounded. Formula (1) specifies
all coefficients by hard Hessian inverses and fixed-order
derivatives on the actual torus, with no fit of unknown
coefficients. In particular subtracting only the classical
gauge response would leave the entire order-one gauge tensor.

Subtract the 68 lattice representatives with these **exact**
readings of $\log\rho_b$ on the left of (1). The remainder
has all 68 tests zero by the left inverse, with the whole
source family and every higher degree unchanged. All finite-volume
dependence stays in the readings and the remainder together. The local jet bound on the subtraction is
at most $C(1+\beta)$ including the vacuum per site, since
each representative has fixed finite support per site.
For the input of the next integration use the exact
recombination in [domain (2)](overlap_full_activities_domain_dec24.md)
with [scales (1)–(6)](overlap_full_activities_scales_dec24.md).
In particular no smallness is assumed of the difference
between the full classical kernel and a clover fit on the
whole momentum cube. The positive forms keep that kernel.
Away from the patch use the same density with its omissions.
There is no division by the scalar body on an empty fiber.

## 2. Free symbols and the leading fermion terms

Use $\gamma_\mu$ for the original Euclidean spin matrices
and $\Gamma$ for chirality. Let $k=(p+2\pi l)/b$ run over
the $b^4$ distinct fine aliases, one in each class modulo
$2\pi$. With $w(k)=-1+\sum_{\mu\ \mathrm{axes}}(1-\cos k_\mu)$
and $s_\mu(k)=\sin k_\mu$ the fine free symbol is
$$
 D_m(k)=m+\frac{1-m}{2}\left(1+
 \frac{w(k)+\mathrm i\gamma^\mu s_\mu(k)}
               {\sqrt{w(k)^2+|s(k)|^2}}\right)
$$
by [the thermal symbol §5](measure_and_chiral.md), using the
Euclidean spin contraction. At the untagged saddle the effective
quadratic matrix in $F_0$ is $A_b$ of jets §3.
At $m>0$ elimination gives
$$
 \begin{aligned}
 A_b(p)^{-1}
   &=c_b1+\frac1b
      \sum_{\substack{l\\\mathrm{fine\ aliases}}}
              |\omega_l(p)|^2 D_m(k)^{-1},\\
 \omega_l(p)&=b^{-4}\prod_{\mu\ \mathrm{axes}}
      \sum_{\substack{0\le r<b\\\mathrm{cell\ steps}}}
                           e^{\mathrm i r k_\mu}.
 \end{aligned}                                                       \tag{2}
$$
Indeed $Q_b$ on normalized plane waves contributes the cell
coefficient $b^{-2}$ and the ratio of square roots of volumes
$b^{-2}$. At zero only $l=0$ survives and all first derivatives
of the squared moduli vanish. Since the fine first derivative
there is $(1-m)\mathrm i\gamma_\mu/2$, (2) yields
$$
       A_b(0)=\frac{bm}{1+bc_bm}1,\qquad
       \partial_{p_\mu} A_b(0)
          =\frac{(1-m)\mathrm i\gamma_\mu}{2(1+bc_b m)^2}.           \tag{3}
$$

Here (3) is on the continuous symbol. Its extension to $m=0$
and the required thermal interpolation error follow directly
from the **lifted** formula of jets. On the free cell matrix
of Bloch momentum $p$, the cell Poincaré inequality gives
$$
  \operatorname{Re}L_b\ge
   \min\!\left\{t_b,\frac{4\sin^2(\pi/(2b))}{28}\right\}1 ,
  \qquad t_b=(bc_b)^{-1}.
$$
In fact retain only internal edges in the free forward
difference estimate of [lift (4)](overlap_full_activities_lift_dec24.md).
The path Laplacian has first nonconstant eigenvalue
$4\sin^2(\pi/(2b))$ and the constant projection is $Q_b^TQ_b$.
This argument also works for periodic spinors on the finite
torus. The squared free Wilson symbol is at least one on the
real cube. Thus the matrices for the half overlap and $L_b^{-1}$
are analytic and bounded on a common complex strip by continuity
and compactness, uniformly in $m$. For the half overlap one
can use the power series for the gapped inverse square root
before diagonalizing into aliases. This avoids choices at the
alias cut. Fourier coefficients in coarse cells therefore
obey $C e^{-c|x|_1}$ by moving the four integration contours.
On the thermal torus the kernel is the image sum with sign
$(-1)^{j_4}$ on the translate by $nj$, by Fourier inversion.
The prescribed interpolant differs from (3) by at most
$C e^{-c' n}$, including the moment of order one. Only
displacements of length at least $n/2$ can give an error.

Combining (1)–(3), the scalar mass and the four matching
single-gamma slopes differ respectively from
$$
             \frac{bm}{1+bc_bm},\qquad
             \frac{1-m}{2(1+bc_bm)^2}
$$
by at most $C(\beta^{-1}+e^{-c'n})$.
All other fermion readings have this latter bound in absolute
value. At $m\le1/2$ the four leading slopes are at least
$1/36$ for the indicated widths. Thus for sufficiently large
$\beta,n$ each actual slope has real part at least $1/72$.
The coefficients in (1) are in lattice units at spacing $ab$.
Identifying a renormalized mass or an infrared excitation
would require a further argument.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
