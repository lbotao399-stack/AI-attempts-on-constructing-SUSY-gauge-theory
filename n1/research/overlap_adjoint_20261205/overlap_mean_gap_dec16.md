# A direct mean-gap gate for unrestricted terminal normalization

[Issue #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
adjoint overlap, C14 and C18 at B08.5.  Li Botao, human operator.
OpenAI Codex, 16 December 2026.  Input main
`77969b81545b4ff540cbfa00f7d9c79bac8bc4c4`.

This note keeps the complete physical gauge law and the original terminal
source.  It gives a direct sufficient condition for the strict spectral
margin left open by [the normalization reduction](overlap_normalization_dec16.md)
and [the one-power variance estimate](overlap_variance_layers_dec16.md).
No soft probe, restricted holonomy law, finite-volume substitute or
pointwise gap is introduced.

## 1. The actual top-law mean and its whole variance

Take the terminal width `b=N/32`, `N=32*3^i`, and the unrestricted
probability with density `p_b/Z_b` from
[terminal prediction](overlap_terminal_prediction_dec16.md).  Let `A` be
its actual terminal quadratic, including all physical transports and
contacts, and put

$$
 M=E_b A,\qquad
 v=E_b\|A-M\|_{\rm HS}^2
   =\operatorname{Tr}(\operatorname{Re}M-M^*M),\qquad
 m=\sigma_{\min}(M).
$$

The equality for `v` uses the exact circle identity
`Re A=A^*A`.  In particular `v` is the full variance after all
conditioning is discarded.  By the chiral quartic sum rule it includes
both the connected four-gluino contraction and the index covariance;
using only the conditional variances is insufficient.

If `0<=v<m^2`, set `r=(v/m^2)^{1/3}`.  Then

$$
 \boxed{\displaystyle
 \Pr_b\{\sigma_{\min}(A)\ge m(1-r)\}\ge1-r,\qquad
 E_b\sigma_{\min}(A)^2\ge m^2(1-r)^3.}                 \tag{1}
$$

When `v=0`, `A=M` almost surely and the assertions are immediate.
For `v>0`, Weyl's inequality gives
`sigma_min(A)>=m-||A-M||_op`.  For any `0<t<m`, Markov's inequality
therefore gives

$$
 \Pr_b\{\sigma_{\min}(A)\ge m-t\}
 \ge1-v/t^2.
$$

Multiplying by `(m-t)^2` and taking `t=mr` proves (1).  This choice is
optimal for this second-moment argument because

$$
 \max_{\sqrt v<t<m}(m-t)^2(1-v/t^2)
 =m^2\left(1-(v/m^2)^{1/3}\right)^3.                 \tag{2}
$$

Writing `l=3*32^4`, formula (5) of the one-power variance note now gives
the unconditional conclusion

$$
 \boxed{\displaystyle
 {Z_b\over Z_0}\le
 \left[m^2\left(1-(v/m^2)^{1/3}\right)^3\right]^{-l}.} \tag{3}
$$

Thus a mean gap and a strictly smaller full variance close the terminal
normalization in the original massless vacuum units.  Exact topological
kernels and accidental kernels are allowed: their top-law weight is
automatically charged to `v` in (1).

## 2. A uniform free terminal gap

Let `A_free` be the same terminal quadratic at identity links.  The free
overlap symbol uses

$$
 w(p)=\sum_{\mu=0}^3(1-\cos p_\mu)-1,\qquad
 R(p)^2=w(p)^2+\sum_{\mu=0}^3\sin^2p_\mu,
$$

and its squared singular value is

$$
 d(p)^2={1+w(p)/R(p)\over2}.
$$

Time is antiperiodic, so `p_0=(2k+1)pi/N`, whereas the spatial momenta
are periodic.  Put `q=1-cos p_0`.  If `q>=1`, then `w>=0` and
`d(p)^2>=1/2`.  If `q<=1` and `w>=0`, the same conclusion applies.
If `q<=1` and `w<0`, put `u=-w`.  Then `0<u<=1-q`, while

$$
 \sum_\mu\sin^2p_\mu\ge q(2-q)=1-(1-q)^2.
$$

Consequently

$$
 {u\over\sqrt{u^2+\sum_\mu\sin^2p_\mu}}\le1-q,
 \qquad d(p)^2\ge q/2.
$$

The least possible `q` is `1-cos(pi/N)`.  Hence

$$
 \sigma_{\min}(D_{\rm free})
 =\sin {\pi\over2N}\ge {1\over N}.                    \tag{4}
$$

For `alpha=2/(b-1)` the exact Schur identity is

$$
 A_{\rm free}=(1+\alpha)
 \left(1+\alpha QD_{\rm free}^{-1}Q^*\right)^{-1}.
$$

Since `N=32b`, `b>=3`, (4) yields

$$
 \boxed{\displaystyle
 \sigma_{\min}(A_{\rm free})
 \ge {1+\alpha\over1+\alpha N}
 ={1+2/(b-1)\over1+64b/(b-1)}
 \ge {1\over97}.}                                      \tag{5}
$$

This estimate tests the thermal resonance directly.  It does not use a
classical scaling dimension.

Combining (1) and (5) gives a particularly simple sufficient gate:

$$
 \boxed{\displaystyle
 \|M-A_{\rm free}\|_{\rm op}\le {1\over194},\qquad
 v\le {1\over301088}
 \Longrightarrow
 \Pr_b\{\sigma_{\min}(A)\ge1/388\}\ge1/2.}             \tag{6}
$$

Indeed `m>=1/194`, and the variance bound in (6) is
`(1/194)^2/8`.  Equation (3) then gives the explicit, cutoff-independent
bound

$$
 {Z_b\over Z_0}\le301088^{\,3\cdot32^4}.                \tag{7}
$$

The constant is deliberately crude; only cutoff independence matters.

## 3. Where one- and two-loop running can enter

The gate (6) identifies two quantities for a perturbative proof with a
bounded nonperturbative remainder.  In the convention `beta=4/g_0^2`,
the universal one-loop running of pure `N=1`, `SU(2)` super Yang--Mills
to scale `b` is

$$
 {1\over g_b^2}={\beta\over4}-{3\over4\pi^2}\log b+R_b. \tag{8}
$$

Here `R_b` must be bounded in the actual terminal top law; a formal loop
coefficient alone does not supply (6).  The universal two-loop
coefficient, equivalently the expansion of the NSVZ expression in a
canonical scheme, gives

$$
 {d\over d\log\mu}{1\over g^2}
 ={3\over4\pi^2}+{3\over16\pi^4}g^2+O(g^4).              \tag{9}
$$

Therefore a trajectory with fixed terminal inverse coupling has the
asymptotic matching

$$
 \boxed{\displaystyle
 \beta={3\over\pi^2}\log b+{1\over\pi^2}\log\log b+O(1).} \tag{10}
$$

For the present high-temperature trajectory `beta=4 log N`, (8) tends
to positive infinity even after the universal two-loop logarithm.
Thus (6) would follow from bounds of the form

$$
 \|M-A_{\rm free}\|_{\rm op}\le C_1g_b^2,
 \qquad v\le C_2g_b^2,                                  \tag{11}
$$

with cutoff-independent `C_1,C_2` and a remainder uniform under the
complete top-law density.  Chiral symmetry is used before blocking:
it supplies `Re A=A^*A`, identifies `v` with the contracted connected
quartic plus index covariance, and forbids replacing the physical source
by a separately normalized soft probe.

Equations (8)--(11) also show the exact limitation of this route.
An extensive clipped-pressure estimate does not imply either estimate
in (11) for one terminal quartet.  A proof must control the mean and the
discarded-mean variance in the unrestricted top law.  Moreover a window
with arbitrary positive `beta/log N` crosses the one-loop threshold
`3/pi^2`; perturbation theory cannot give a uniform weak terminal
coupling below that threshold.  This is a trajectory obstruction, not a
failure of the algebraic gate.

The accompanying check enumerates the free thermal spectrum on small
lattices, checks the exact constants, optimizes (2), samples circle
quadratics with kernels allowed, and verifies the one- and two-loop
coefficients.  It does not integrate the physical gauge law.  Hence the
remaining research obligation is precisely (11), or any direct proof of
the event in (1); C14--C18 and the canonical score are unchanged.

