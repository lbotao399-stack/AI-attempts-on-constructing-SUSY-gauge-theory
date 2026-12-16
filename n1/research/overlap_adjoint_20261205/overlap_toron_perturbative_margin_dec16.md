# Fixed interacting margin versus rate-matched cyclic growth

> **Superseded comparator.**  The finite-winding and rate-threshold algebra
> below remains valid, but condition (5)'s temporal-only Hilbert--Schmidt
> target fails on safe flat spatial torons.  The corrected four-holonomy
> comparator and primary operator-event target are in
> [`overlap_normalization_comparator_repair_dec16.md`](overlap_normalization_comparator_repair_dec16.md).

[Issue #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
adjoint overlap, C14 and C18 at B08.5.  Li Botao, human operator.
OpenAI Codex, 16 December 2026.  Input main
`fde4ec2e5b33a5b237f713e0f84d99638f541980`.

The [Lipschitz toron test](overlap_toron_smooth_test_dec16.md) writes
the holonomy error in adjoint Polyakov moments.  Its
`beta^(3/50)` winding range is required only when one demands the
same vanishing rate as the translated-row estimate.  For the actual
uniform normalization gate, a fixed positive interacting margin needs
only finitely many winding moments.  This distinction is essential on a
matched trajectory with nonzero terminal coupling.

## 1. Inputs from the physical top law

Fix `0<h<H<pi` and use the physical base-point Polyakov loop, the
flat comparator, the Lipschitz cutoff `f=f_{h,H}`, and

$$
 g_h={h\over h+96\pi}.
$$

Let `nu` be the complete flat-holonomy reference law and suppose

$$
 p:=\inf_N E_\nu f>0.                                             \tag{1}
$$

Write

$$
 \Delta_n=
 \left|E_\mu\operatorname{Tr}_{\rm adj}P^n-
       E_\nu\operatorname{Tr}_{\rm adj}P^n\right|,
 \qquad
 \delta_f=E_\mu f\|A-A_{\rm flat}\|_{\rm HS}^2.
$$

The exact event estimate is

$$
 \Pr_\mu\{\sigma_{\min}(A)\ge g_h/2\}
 \ge p-\eta_f-{4\delta_f\over g_h^2},                           \tag{2}
$$

where for every integer `K>=1`,

$$
 \eta_f\le {1\over2}\sum_{n=1}^K|a_n|\Delta_n+
 {8\over\pi(H-h)K},\qquad
 |a_n|\le {4\over\pi(H-h)n^2}.                                  \tag{3}
$$

The weighted error `delta_f` contains the full chiral variance and
the variance of every discarded conditional mean.

## 2. A fixed interacting margin uses finitely many windings

Choose once and for all

$$
 \boxed{\displaystyle
 K_0\ge {64\over\pi(H-h)p}.}                                    \tag{4}
$$

If

$$
 \boxed{\displaystyle
 {1\over2}\sum_{n=1}^{K_0}|a_n|\Delta_n\le {p\over8},
 \qquad
 \delta_f\le {p g_h^2\over16},}                                 \tag{5}
$$

then the tail in (3) is at most `p/8`, hence
`eta_f<=p/4`; equation (2) gives

$$
 \boxed{\displaystyle
 \Pr_\mu\{\sigma_{\min}(A)\ge g_h/2\}\ge {p\over2},
 \qquad
 {Z_b\over Z_0}\le
 \left({8\over p g_h^2}\right)^{3\cdot32^4}.}                  \tag{6}
$$

Every constant is independent of the cutoff.  In particular neither
`K_0` nor either error in (5) has to tend to zero.  A matched
trajectory may therefore retain a fixed small renormalized coupling:
one- and two-loop calculations with bounded remainders only need to
place the finite quantities in (5) below a strict margin.

This does not assert that pure `N=1` super Yang--Mills has an
interacting fixed point.  The universal running determines a matched
trajectory; the chiral identities remove the independent mass
direction and identify the complete quadratic variance, but they do not
prove the bounds (5).

## 3. Rate matching and allowable winding growth

For a stronger rate statement, suppose for `1<=n<=K_beta`

$$
 \Delta_n\le C\beta^{-r}n^q,\qquad
 K_\beta=\left\lceil c\beta^{3/50}\right\rceil.               \tag{7}
$$

The moment part of (3) is bounded by a constant times

$$
 \beta^{-r}\sum_{n=1}^{K_\beta}n^{q-2}.
$$

Consequently it is `O(beta^(-3/50))` in the following exact ranges:

$$
 \boxed{\begin{array}{c|c}
 q<1&r\ge3/50\\
 q=1&r>3/50\\
 q>1&q\le 1+{50r-3\over3}={50r\over3}.
 \end{array}}                                                     \tag{8}
$$

At the endpoint in the last line there is no logarithmic loss.  For a
standard remainder of order `beta^(-1)`, polynomial growth through

$$
 \boxed{q\le50/3}                                                 \tag{9}
$$

is compatible with the translated rate.  Thus perimeter-type growth
`n`, area-type growth `n^2`, and considerably larger fixed powers
are not excluded by the cyclic window itself.  What is missing is a
uniform background-field remainder for the **actual top-law moments**,
not favorable power counting.

Along `beta=4 log N`, the universal one-/two-loop running gives
`g_b^2=O(beta^{-1})`; a proved moment remainder with (9), together
with `delta_f=O(beta^{-3/50})`, would close (6) with a vanishing
error.  On the matched interacting trajectory one instead uses the
fixed-`K_0` criterion (5).

No estimate in (5) or (7) is proved here.  The extensive clipped
pressure error does not imply one physical Polyakov moment or the
weighted terminal quadratic bound.  Hence C14--C18 and the canonical
score remain unchanged.  The accompanying checks verify the fixed
margin, all exponent thresholds and the endpoint `q=50/3`.

