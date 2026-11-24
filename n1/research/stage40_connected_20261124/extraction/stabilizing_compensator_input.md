# Complete guarded bounds for the exact stabilizing quadratic interaction

**24 November 2026. Human operator: Li Botao. Author: GPT-6 Astra Pro,
extraction agent. Task: Issue 27.**

This verifies a concrete nonzero member of the uniform mixed-input
class. The extra positive quadratic in the interaction is exactly the
opposite of the positive potential added to the Majorana reference.
Its sign, all twelve on-site Majorana coordinates, and the original
sources are retained. This calculation is before the Majorana completion;
no external shift is applied to the input polynomial here.

## 1. The direct local polynomial and its global envelope

Use exactly the constants `M_f,K,P,w_R,rho` and the potential of
[global_stabilized_majorana_reference.md](global_stabilized_majorana_reference.md).
The compensating interaction is

\[
 \frac12\sum_x V(x;U)\lambda(x)^TC\lambda(x),\qquad
 V(x;U)=M_fK^2\sum_{\substack{|y-x|_\infty\le6R+1\\\mu<\nu}}
       [3-\operatorname{Tr}_{\mathbf3}\operatorname{Ad}W_{y,\mu\nu}].
 \tag{1}
\]

Let `h_fine` be the full fine fermion radius already fixed by the guarded
inverse and completion shift. Let `a_Maj` be the original support
parameter of that inverse construction. In this paragraph use the raw
support weight `4a_Maj`, before any guard or stationary composition.

The on-site polynomial in (1) has six complete canonical monomials,
each with weight `h_fine^2`. A connected plaquette atom and its actual
connector have at most `w_R+1` sites. At a specified root there are
at most `P(w_R+1)` translated such atoms. On the joint complex
neighborhood of any real compact configuration, the complete individual
coefficient envelope satisfies

\[
 \bigl\|3-\operatorname{Tr}_{\mathbf3}\operatorname{Ad}W\bigr\|
 \le3+3e^{12\rho}\le6e^{12\rho}.
 \tag{2}
\]

All coefficient absolute values and real compact suprema are taken
before their sum. Thus the raw global rooted budget is

\[
 36h_{\rm fine}^2M_fK^2P(w_R+1)
                e^{4a_{\rm Maj}(w_R+1)+12\rho}.
 \tag{3}
\]

On a local chart whose real center has adjoint plaquette chord at most
`delta_adj`, the exact factorization

\[
 3-\operatorname{Tr}_{\mathbf3}\operatorname{Ad}W
 =\frac12\operatorname{Tr}_{\mathbf3}
   [(I-\operatorname{Ad}W)(I-(\operatorname{Ad}W)^{-1})]
 \tag{4}
\]

gives the complete bound `3[delta_adj+exp(12s)-1]^2/2`, if `s` is
the sum of the independent local component radii along each link.
The factors may be noncommuting; the exponential coefficient
majorant bounds their ordered products. Consequently the raw GOOD
rooted bound is

\[
 9h_{\rm fine}^2M_fK^2P(w_R+1)e^{4a_{\rm Maj}(w_R+1)}
                          [\delta_{\rm adj}+e^{12s}-1]^2.
 \tag{5}
\]

## 2. Full absolute mean and finite guards

Use the actual guarded map and the complete absolute stationary
displacement, including its nonzero constant, from
[all_depth_guarded_majorana_sources.md](all_depth_guarded_majorana_sources.md).
Choose its support parameter `b` so that

\[
 64b\le\min\{a_{\rm Maj}/607500,a_{\rm mean}\},\qquad b\le1/64,
 \quad
 C_{\rm guard}=607500e^{64b}
       \left[33^4+12\left(\frac{1+e^{-4b}}{1-e^{-4b}}\right)^4\right].
 \tag{6}
\]

The input mean has its anchored reserve at exponent `8b`; spending
`4b` for its distance from the attachment yields the complete root
factor `12S_(4b)`. The fixed guard enlargement retains every original
link, local staircase link, and forest path. The original norm in
(3)--(5) is at `4a_Maj`, so the established `64b` margin applies
directly. A norm only at `a_Maj` would not be the previously proved
composition input without a further support estimate.

Every substituted mean or local coarse slot is taken inside one
sixteenth of its independent analytic slot radius. This controls the
root in an attached coefficient by the exact inequality
`n(1/16)^(n-1)<=1`. It bounds the sum of separate coefficient
suprema, not the supremum of a coefficient sum. Since the guard is
a fixed real multiplier between zero and one, this argument also
holds on the full compact cycle. In GOOD its entire attached guard
equals one, and the fine fluctuation has its ordinary analytic
parameter radius.

Define the fixed finite coefficient budget

\[
 C_{\rm curv}=9C_{\rm guard}h_{\rm fine}^2M_fK^2P(w_R+1)
                                     e^{4a_{\rm Maj}(w_R+1)}.
 \tag{7}
\]

The complete post-composition bounds, at support exponent `4b`, are

\[
 \boxed{\begin{aligned}
 \|\text{compensating interaction}\|_{\rm GOOD}
       &\le C_{\rm curv}[\delta_{\rm adj}+e^{12s}-1]^2,\\
 \|\text{compensating interaction}\|_{\rm global}
       &\le4C_{\rm curv}e^{12\rho}.
 \end{aligned}}
 \tag{8}
\]

The second bound is independent of the GOOD radius and curvature.
If the complete component theorem chooses `1024a<=4b`, the same
bounds apply at its actual input support weight `1024a`.

## 3. An explicit nonempty small-GOOD, finite-global class

First fix the cap

\[
                  B_V=1+4C_{\rm curv}e^{12\rho}.
 \tag{9}
\]

All its constants precede the later smallness target, angle, coupling,
volume, and depth. For any subsequent target `epsilon_V>0`, put

\[
 x_{\rm curv}=\min\{1,\sqrt{\epsilon_V/(2C_{\rm curv})}\},\qquad
 s_{\rm curv}=\min\{s_{\rm aux}/16,
                              \log(1+x_{\rm curv}/2)/12\}.
 \tag{10}
\]

Require `delta_adj<=x_curv/2` and fine fluctuation radius
`r<=s_curv/2`. Give the absolute-mean slot and local coarse-increment
slot independent radii `s_curv/4` each, and require their full actual
coefficient norms to be at most `s_curv/64`. Their substitution
ratios are therefore at most `1/16`, while the total raw local
component radius in (5) is at most `s_curv`. Equation (10) gives

\[
 C_{\rm curv}[\delta_{\rm adj}+e^{12s_{\rm curv}}-1]^2
             \le C_{\rm curv}x_{\rm curv}^2\le\epsilon_V/2.
 \tag{11}
\]

For the physical parameters of
[uniform_interacting_compact_component.md](../compact/uniform_interacting_compact_component.md),
the actual anchored displacement and three-coordinate coarse slot
are both bounded by `theta*r_sub`, and
`delta_adj<=2 theta delta_pre`. It is therefore sufficient to add

\[
 r\le s_{\rm curv}/2,\qquad
 \theta\le\min\{x_{\rm curv}/(4\delta_{\rm pre}),
                              s_{\rm curv}/(64r_{\rm sub})\}
 \tag{12}
\]

to the previously required positive bounds. All such restrictions
are positive and fixed before the coupling. The curvature correction,
together with any remaining full interaction of GOOD norm at most
`epsilon_V/2` and global norm at most one, belongs to the declared
class. Both signs and all source polynomials remain as in the exact
reference identity. This proves a concrete nonempty class at every
depth; it does not assert that an earlier physical output belongs to
that next-input class.
