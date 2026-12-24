# The coarse source measure and the retained logarithm

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C14.2, C15, C17, C18. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [the reference estimate (1)](overlap_growing_pins_reference_dec24.md)
through **10879bc1ec04aac747b09e2fe734e5cebaaa8d12**.
All constants in this note are uniform for $0\le m\le1$
in [the stated width range](overlap_growing_pins_lift_dec24.md).

## 1. The fine tags after the coarse gauge map

For the skew matrix $K_{\rm ref}$ one has
$$
          |\operatorname{Pf}(K_{\rm ref})_J|
                          \le C^n e^{-cD(J)/b}                       \tag{1}
$$
on every coarse array. To see this, use the block factorization
of [distance (2)](overlap_growing_pins_distance_dec24.md) at
identity, now with side $b$ and
[scale (5)](overlap_growing_pins_scale_dec24.md).
At identity $\widehat B$ is empty. Every row volume factor
is bounded uniformly. The flat factors are tensor products
with color identity, so inserting the prescribed rotation
in the **middle** block from $Y$ to $X$ leaves the block norm
unchanged and gives precisely the prescribed color transport.
The diagonal contact is unchanged. The weighted Schur bound
and minimum polynomial degree proof give (1). Rotating the
external rows back to the fine frames preserves the individual
row bounds and the cell assignments.

Write $\pi_b$ for the exact straight coarse gauge map and
$\pi_{b*}$ for its pushforward. In descending frames put
$$
 d\mathcal M=Z^{-1}\pi_{b*}(\mathcal P_\varnothing\,d\mu_\beta),
 \qquad d\mathbb P_b=Z^{-1}\pi_{b*}(p\,d\mu_\beta),\qquad
 q_{\rm ref}=\theta^T K_{\rm ref}\theta/2 .
$$
These are the joint coefficient measures and the probability
marginal in the same body units. In the numerator and denominator
the exact kernel factor $c_b^{6V_b}$ cancels. For each even
list of $n>0$ slots the total variations obey
$$
 \begin{aligned}
 \|[\theta_J](e^{-q_{\rm ref}}d\mathcal M-d\mathbb P_b)\|_{\rm TV}
      &\le (C\varepsilon)^n e^{-cD(J)/b},\\
 \|[\theta_J](d\mathcal M-e^{q_{\rm ref}}d\mathbb P_b)\|_{\rm TV}
      &\le C^n\varepsilon^2 e^{-cD(J)/b}.                            \tag{2}
 \end{aligned}
$$
The scalar differences vanish. In this frame $q_{\rm ref}$
is measurable in $\pi_b$. Apply reference (1), then expand
the inverse multiplication over subsets, using (1) here.
Every nonempty even subset has at least two slots, and
two perfect pairings on disjoint subsets give a pairing
of the full list. This proves (2). The second comparison
also holds with the absolute value taken in the fine
integral before projection, using the corresponding
fine-frame reference for each history. Thus a bounded
fine spectator of modulus at most one can multiply both
fine integrands of the comparison.

For untransported fixed fine coordinates at the output,
average the second comparison over independent Haar rotations
of all nonroot fine tags, **on the whole polynomial**.
Indeed transformations at the nonroots preserve the original
link law including the Pfaffian and fix every straight coarse
product. The transports from nonroots to their respective
roots are right translated independently. Descending-frame
data are invariant under those transformations. Averaging
in the integral therefore gives exactly that independent
rotation average, with each occurrence at the same site
using the same rotation. Equivalently apply the fine-frame
comparison before projection. The reference in the original
coordinates after this integration is the Haar average of
$e^{q_{\rm ref}}$, so the higher contacts of the rotation
integrals remain. For a noninvariant fine spectator rotate
it jointly. There is no factorization of the average over
occurrences at one site.

For nonnegative radii $r_u$ on all slots, let
$R_0=\sum_{u\ \mathrm{slots}}r_u$. Summing the two variations
of (2) with weights $\prod_{u\in J\ \mathrm{slots}}r_u$
over increasing lists costs at most
$C\varepsilon^2 R_0^2 e^{C\varepsilon R_0}$ and
$C\varepsilon^2 R_0^2 e^{C R_0}$ respectively, since the
elementary symmetric sum is bounded by $R_0^n/n!$.
These bounds hold for every fixed total radius.

## 2. Logarithm with all retained fermion degrees

Now set just the independent fine tags to zero.
By [the common-kernel formula §1](overlap_quartic_chiral_flow_dec16.md),
blob **24fef9ec8209735db10dbd906036687f6563d36f**,
and [joint body §1](overlap_joint_body_dec24.md), the retained
polynomial vanishes at $p=0$. On $p>0$ it is
$p\exp(\chi_b^T C'A_b\chi_b/(2s_b))$, where
$$
       s_b=(1+b^{-1})/2,\qquad
       A_b=(1+t_b)(1-t_b Q_b L_b^{-1}Q_b^T).
$$
For a direct uniform bound, if $v=L_b^{-1}Q_b^T w$ then
$t_b\|Q_b v\|^2\le\operatorname{Re}\langle Q_bv,w\rangle$,
so $\|t_b Q_b L_b^{-1}Q_b^T\|\le1$. This suffices at all
masses. On a singular field the common kernel is killed
by $Q_b$, and the uniform bound on the retained coefficients
at positive mass gives the same vanishing by continuity.
Fine insertions need not vanish there.

Write $E_c$ for conditional expectation at the coarse links
under $p\,d\mu_\beta/Z$. Define the scalar-one polynomial
$$
      Y=e^{-q_{\rm ref}}E_c
                \exp(\chi_b^T C'A_b\chi_b/(2s_b))
$$
with just the retained restriction of $q_{\rm ref}$.
For nonempty lists $J$ of retained slots one has
$$
  \|[\chi_{b,J}](Y-1)\|_\infty\le C^n,\qquad
  \|[\chi_{b,J}](Y-1)\|_1\le(C\varepsilon)^n e^{-cD(J)/b}
                                                                    \tag{3}
$$
under $\mathbb P_b$. Use the determinant bound, (1) and (2).
For $1\le p_*<\infty$, the conditional logarithm satisfies
$$
 \boxed{\displaystyle
 \left\|[\chi_{b,J}]
   \left(\log E_c e^{\chi_b^T C'A_b\chi_b/(2s_b)}
                                  -q_{\rm ref}\right)\right\|_{p_*}
   \le C^n n!\,\varepsilon^{2/p_*}
                    e^{-2cD(J)/(b n p_*)}.}                         \tag{4}
$$
Indeed the even polynomials commute and the difference is
$\log Y$. Expand in $(Y-1)^k$ with $1\le k\le n/2$.
For an ordered partition into $k$ nonempty even blocks
use Hölder with exponent $kp_*$ on each factor and
interpolate (3). Their total cost is at most
$$
 C^n\varepsilon^{n/(kp_*)} e^{-c D(J)/(b k p_*)}.
$$
There are at most $n!\,2^{n-1}$ ordered partitions over all
$k$, by permuting and cutting the list. The log multipliers
have modulus at most one. This proves (4) and keeps every
higher interaction. For $C R_0<1$, absolute weighted summation
of (4) in this norm costs at most
$\varepsilon^{2/p_*}(C R_0)^2/(1-C R_0)$.
All the small errors in (2) and (4) sum to zero in the limit
over the covered widths at fixed respective radii and $p_*$,
since there are at most $C(1+\log\beta)$ widths.

The estimates do not give decay between two separated
neutral pairs in the logarithm, or an extensive local
interaction norm obtained by summing free centers of
those pairs. In (2) the total variation accommodates fine
saturations singular relative to the body. The division
used in (3)–(4) is restricted to the retained polynomial.
The remaining physical widths, endpoint vacuum and
fixed physical source profiles with diverging $R_0$
need separate estimates.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
