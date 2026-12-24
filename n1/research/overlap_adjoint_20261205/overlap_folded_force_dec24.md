# The density derivative at every shorter length

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. C14.1 and C18. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [heat (1)–(7)](overlap_folded_heat_dec24.md)
and [the Haar contraction (1)–(12)](overlap_folded_trace_dec24.md)
at **4f75f38459594ba9c1081103a9c642b4947cb5fc**.
The following calculation includes the derivative of the determinant
density, which is a separate term from the Haar derivative in
[transport (3)](overlap_folded_transport_dec24.md).

## 1. Analytic action on the auxiliary torus

Take the polynomial period of heat §1. Keep the periodic links
and the antiperiodic time spin. For each dyadic $h\le R$ use
the **unmasked** trace of [bands (1)](overlap_folded_bands_dec24.md)
on this torus and write
$$
       W_h^{\rm band}=\operatorname{Tr}(L_h-L_{h,\mathrm f}),
       \qquad B_h=\nabla W_h^{\rm band}.
$$
The letter $B_h$ here denotes a link gradient, distinct from the
operator $B_y$ under the spectral integral. Gradients are in the
original right-translated axes, with bilinear continuation. For
a central smooth collar $w$ as in [the gauge weight](gauge_weight.md)
let $B_{\rm c}$ be the gradient of the sum over faces of the
Taylor polynomial of $\log w$ at identity through degree twelve
in the face logarithm. This real polynomial is invariant under
conjugation and inversion since the function is, and is analytic
in the fixed link chart. At real links with all face chords
at most $Cq$ the true and approximate gradients differ by
$C' q^{12}$ at each link by bounded incidence and Taylor's
theorem. With $0\le p\le1$ use
$$
 B=B_{\rm c}+p\sum_{\substack{1\le h\le R\\{\rm dyadic\ lengths}}}B_h.
                                                                    \tag{1}
$$
Any subset of the indicated lengths or omission of the collar
is also allowed. The $B$ in the linear curl of heat §2 is not
used here.

On the domain (1) of heat, possibly shrinking its constant,
$$
 \|B_h\|_\infty\le C\ell^C h^{-3},\qquad
 \|D B_h\|_{\infty\to\infty}+\|D B_h\|_{1\to1}
                           \le C\ell^C h^{-2}.                       \tag{2}
$$
These estimates hold already on the domain of length $h$ and
initial smoothing one. Here $D$ acts on link logarithms. For
the first estimate apply the cyclic single-link calculation
of [band (5)](overlap_thermal_flow_bands_dec24.md) to the full
trace, or use the fixed contours at $h=1$. The free count in its
proof only needs the nonempty smooth balls of radius at least
$1/h$, which contain at most $C(\mathrm{period}/h)^4$ momenta
at the last scale. The thermal seam is implemented by the
same signed periodization. The complex ball of additional
logarithms of supremum norm $c/(h\ell^2)$ fits the analytic
domain with a fixed enlargement. The sum of such an increment
on a segment of $j\le h$ bonds is bounded by
$c\sqrt j/(\sqrt h\,\ell^2)$. Cauchy's formula proves the
first derivative row bound. The logarithmic gradient of the
scalar is obtained from $B_h$ by multiplication at each link
by the transposed exponential chart differential in the
translated frame. This matrix, its inverse and their derivatives
are uniformly bounded on the chart. The Hessian in logarithms
is symmetric, so its column sums have the same bound. This gives
the other estimate. All assertions for $B_{\rm c}$ follow
with length one from the fixed analytic chart and finite supports.

Write $B=L X+B^{\rm rem}$ using the linearization at zero
links. The constant term vanishes by simultaneous color
rotation. On the initial smoothing domain of length $a$,
$$
 \boxed{\begin{aligned}
  \|B^{\rm rem}\|_\infty&\le C\ell^C q^2/a,\\
 \|D B^{\rm rem}\|_{1\to1}&\le C\ell^C q/\sqrt a,\\
 \|\partial^j e^{-t\Delta}L X\|_\infty
       &\le C\ell^C q\, r^{-j} b_t^{-5/2},\\
 \|\partial^j e^{-t\Delta} L\|_{1\to1}
       &\le C\ell^C r^{-j-2},\qquad j=0,1,2 .
 \end{aligned}}                                                     \tag{3}
$$
As in the contracted estimate $r=\sqrt{1+t}$, $b_t=\max(a,r)$.
In the first two lines use the ratio $C\ell^2 q h/\sqrt a$
on $h\le a$, and $C\ell^2 q\sqrt h$ on $h>a$, on the radial
line in initial logarithms. The nonlinear remainder costs
its square times the first estimate in (2), and the variation
after subtraction of the linear term costs the ratio times
the second estimate there. This gives the first two inequalities
by summing. The collar has the same bound.

For clarity, the linearization of each term is a convolution
in link positions. Signed translations restore the thermal
seam and leave the scalar trace invariant. Under reversal
of all axes the spinor change by chirality reverses all
four Clifford generators, preserving the Wilson scalar and
conjugating the half overlap. The seam is restored by site signs.
Thus the kernel is even in midpoint displacements. The linear
operator kills gradients by gauge covariance and vanishing
at identity. Its absolute row and column sums weighted with
the squared distance plus one are bounded by $C\ell^C$.
Indeed inside distance $h\ell^4$ use (2). Outside, differentiating
the contour and band formula twice gives block bounds
$$
 C(h\ell)^C\exp[-c\,\operatorname{dist}(e,e')/(h\ell)]
$$
on mixed derivatives at bonds $e,e'$. Each differentiated
Wilson hop on either orientation has fixed support. Two
derivatives on one hop require coincident bonds. In every
other trace term there is a chain of inverses connecting the
two supports, evaluated between fixed-dimensional spaces.
Conjugate along that chain as in local bands §2, and bound
the remaining factors in operator norm, with the trace taken
on the first support. This also proves the bound at $h=1$.
The tail sums with the indicated weight are negligible.
The constant-input cutoff and the midpoint first moments of
[the contracted estimate §2](overlap_folded_trace_dec24.md)
therefore apply, with exponentially small period errors.
For the last two lines of (3) apply the second-difference
bound of that argument to the heat-evolved input or to the heat
kernel in counting one-norm, respectively. For the first
use (1) of heat when $a\ge r$ and the straight-segment
heat estimate otherwise. This proves (3).

## 2. Propagation of the force

In the Haar calculation replace $M_t$ by
$$
          \widehat M_t=M_t+K_t B .
$$
In particular, with $D_{\rm H}$ the operator
$\Delta_{\rm Haar}+B\cdot\nabla$,
$$
 D_{\rm H}(G\circ\Phi_t)(U)
    =\mathbb E_Z G''(\bar U(t))[K_t Z,K_t Z]
                              +G'(\bar U(t))[\widehat M_t].         \tag{4}
$$
This follows since the relative evolution gives the directional
derivative in the initial field, including on the actual
right-translated link directions of (1). For $B$ in (1),
with the same notation for the linear term,
$$
 \boxed{\begin{aligned}
 \|\partial^j\widehat M_t^{(1)}\|_\infty
        &\le C\ell^C q r^{-j} b_t^{-5/2},\\
 \|\partial^j(\widehat M_t-\widehat M_t^{(1)})\|_\infty
        &\le C\ell^C q^2 r^{-j}/a,\qquad 0\le j\le2,\\
 \|\delta\widehat M_t\|_1&\le
 C\ell^C(r^{-2}+q/\sqrt a+r q^2/a)\|\delta X\|_1,\\
 \|\widehat M_t-K_{t,v}(\widehat M_v-\widehat M_v^{(1)})\|_\infty
        &\le C\ell^C(q r^{-5/2}+q^2/b^2),
                               \qquad b=\sqrt{1+v},\quad 0\le v\le t.
 \end{aligned}}                                                       \tag{5}
$$
Indeed $\widehat M_t$ is exactly (1) of the contracted estimate
with initial value $B$. Its linear term acquires
$e^{-t\Delta}L X$. In (8) of that estimate use the new linear
term and add $K_t B^{\rm rem}$. Equation (3) supplies the same
linear estimates. The initial remainder and its derivative
have the two bounds needed at time zero by (3).
The value propagation costs $C_j r^{-j}$ by heat (6).
The sources for a varied input are unchanged except for
the new linear term and the propagated total $\widehat M$ in
the variation of $\mathcal A$. The extra initial variation
costs $C\ell^C q/\sqrt a$ in one-norm. This gives the third
line with all three terms of contracted (12). In the last
line the propagated initial remainder cancels identically by
composition. Thus the same integral starting at $v$ proves
the assertion, independent of the number of shorter lengths.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
