# A coupling-dependent GOOD radius: valid component bounds and the remaining matching

**24 November 2026, Pacific date. Human operator: Li Botao.
AI author: GPT-6 Astra Pro, compact agent.
Parent: [Issue 72](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/72).**

The proposed radius \(g^{3/4}\) is not excluded by the physical
problem or by the milestone criteria. The complete fixed-step
compact proof can be reparameterized with that fine cutoff and
still has a nonempty coupling interval. Shrinking only the
external coarse radius is a different operation and does not
control the unchanged fine-gauge Taylor norm.

This note verifies the reparameterization directly in the full
inequalities of
[uniform_interacting_compact_component.md](../../stage40_connected_20261124/compact/uniform_interacting_compact_component.md).
Its conclusion remains conditional on the actual complete input
interaction having the stated GOOD and global bounds. It does not
assert that the physical scalar output has those bounds.

## 1. The two gauge slots cannot be identified

The accepted input norm contains both the coarse background/Taylor
radius and the fine-gauge component radius \(r\) in
\[
                   U_e=U_{*,j,e}(z)e^{iv_e\cdot\sigma/2}.
 \tag{1}
\]
It sums every fine Taylor degree and majorizes the actual integration
balls \(|v_e|\le r\). The global compact complement contains every
field outside those balls.

Reducing only the radius of \(z\) leaves the radius \(r\) in (1)
unchanged. In particular a classical function of \(v\) with a
nonzero cubic coefficient still has a nonzero fixed-radius norm,
and dividing it by \(g^2\) does not make that norm small.

For a complete cubic bound, the fine radius must also shrink, or
the larger fine domain must receive a separately proved
coefficient-energy treatment. Neither option discards the
complementary compact fields.

## 2. Exact reparameterization of the component

Fix all reference, source, covariance-core, support and forest
constants of the accepted theorem. Fix a positive number \(r_c\)
satisfying all its upper restrictions on the GOOD angle, including
the stabilizing-compensator reduction. Now set
\[
                          r(g)=r_c g^{3/4}.
 \tag{2}
\]
If desired, simultaneously replace its coarse shrink factor
\(\theta_c\) by \(\theta_c g^{3/4}\). All reference and guard
constants can still be evaluated at the original larger domain.

Every small-parameter inequality in its sections 1--5 remains
valid: the GOOD nonlinear, Haar and Majorana budgets are
respectively linear, quadratic and linear in \(r\); the weak
coarse-composition budget decreases with \(\theta\).
The finite Gaussian core and the positive strong-cut gap were
chosen before \(r\) and are unchanged. The exact original
GOOD/bad identity now uses the smaller balls (2), so the whole
compact integral remains.

Keep the actual length cutoff \(L(g)\), collar counts and finite
global interaction cap \(B_V\) of that theorem. The fixed
positive number
\[
                         c_R=\frac{h r_c^2}{2\pi^2}
 \tag{3}
\]
then gives the complete compact charge
\[
 q_R(g)=
 \exp\left[C_0+C_{\rm col}v_{\rm col}(g)
                                      -\frac{c_R}{\sqrt g}\right].
 \tag{4}
\]
This is its exact Haar-to-dummy-Gaussian ratio with (2) inserted.
Every source coefficient and physical normalization factor is
unchanged. The auxiliary hard test becomes
\[
 T_{\rm hard}(g)=3e^{20736a}2^{366/p}
            \exp\left[-\frac{\delta_0r_c^2}{16p\sqrt g}\right].
 \tag{5}
\]

The printed sufficient threshold \(g_R\) in the fixed-angle theorem
must not simply be reused: it used an exponential estimate that is
too loose after (2). The original inequality preceding that
threshold is the correct starting point.

## 3. A complete positive coupling interval

Use the fixed constant \(C_R\) from equation (39) of the accepted
component, evaluated at the fixed global cap. For
\(t=\log(1/g)\ge1\), its collar estimates give
\[
 \log\left[\Delta(g)^2q_R(g)
                       \frac{18S_{256a}}{\epsilon_{\rm P}}\right]
        \le C_R(1+t)^4-c_R e^{t/2}.
 \tag{6}
\]
The fourth term of the positive exponential series proves
\[
                 (1+t)^4\le16t^4\le98304\,e^{t/4}.
 \tag{7}
\]
Consequently the following explicit restriction is sufficient:
\[
 g\le
 g_R^{\rm moving}:=
 \min\left\{e^{-1},
       \left[\min\left\{1,\frac{c_R}{196608C_R}\right\}\right]^4
     \right\}.
 \tag{8}
\]
It implies
\[
 \Delta(g)^2q_R(g)\frac{18S_{256a}}{\epsilon_{\rm P}}
       \le e^{-c_R/(2\sqrt g)},\qquad
 R_{\rm bad}(g)
       \le\frac{\epsilon_{\rm P}}9e^{-c_R/(2\sqrt g)}.
 \tag{9}
\]
The full collar, determinant, animal and support counts are the
ones in the accepted component. They have not been replaced by
unconditional probability estimates.

The complete sufficient interval is
\[
\begin{split}
0<g\le\min\bigg\{&
 \frac14,\quad g_R^{\rm moving},\quad
                    (\epsilon_{\rm P}/27)^{1/6},\\
 &\left[
 \frac{\delta_0r_c^2}
 {16p\log(27e^{20736a}2^{366/p}/\epsilon_{\rm P})}
                   \right]^2\bigg\}.
\end{split}
 \tag{10}
\]
Its last restriction makes (5) at most \(\epsilon_{\rm P}/9\).
All other primitive inequalities hold by monotonicity.
The exact same two overlap groupings, full Majorana forest and
Gaussian connected logarithm therefore prove
\[
 \boxed{\quad
 \|W_{\rm full}-W_{\rm GOOD}\|_{\sigma/2}
 \le\frac{4\sigma}{9}
        \exp\left[-\frac{h r_c^2}{4\pi^2\sqrt g}\right].
 \quad}
 \tag{11}
\]
The norm contains every coarse Taylor, retained Majorana and
original-source coefficient at its chosen positive radii.
All compact configurations, including those newly classified as
bad by (2), remain in the exact identity.

Thus a moving fine radius does admit a rigorous complete component
on the same actual reference family and fixed-global-cap input class.
The only proof change is the explicit charge arithmetic (6)--(10).

## 4. What a genuinely complete cubic input estimate would give

Suppose an actual classical remainder has a proved complete
coefficient envelope with at least three small marked factors,
including its constant-background composition. If all those
factors have norm at most \(c_*g^{3/4}\), and their complete
unmarked coefficient budget is \(B_*\), then exactly
\[
                  \|R/g^2\|_{\rm GOOD}
                      \le B_*c_*^3g^{1/4}.
 \tag{12}
\]
No higher term is deleted in this estimate. It gives the desired
input bound for
\[
                  g\le
           \left[\frac{\epsilon_V}{B_*c_*^3}\right]^4
 \tag{13}
\]
when \(B_*c_*^3>0\).

The hypotheses of (12) cannot be replaced by a selected flat
Taylor coefficient or a merely summed zero Hessian. Our complete
word identity currently gives two remainder families: cubic
curvature and curvature times a covariant curvature difference.
The latter has two field factors in an unsmoothed input norm.
It needs its actual derivative/mean estimate or an additional
exact cancellation before (12) applies to the whole remainder.
All twenty-one local curvature terms and winding contributions
also remain.

The next analytic domains need a genuine inclusion. The next
fine radius, composed through its actual mean and local charts,
must fit inside the preceding output's coarse coefficient radius.
A fixed bound on the ratio of successive couplings can make
power-law radii compatible after choosing their prefactors.
That ratio and the full composition constants still have to be
verified for the actual step; they are not implied by (2).

## 5. Finite derivative losses do not destroy the rare charge

If a coarse coefficient radius is
\(\rho(g)=\rho_c g^{3/4}\), an ordinary Cauchy estimate for
degree \(n\) costs \(\rho_c^{-n}g^{-3n/4}\).
For each fixed \(n\), this does not by itself defeat (11).
For example, with any \(c>0\), let \(m=\lceil3n/2\rceil\).
For \(0<g\le1\), the exponential series gives the explicit bound
\[
 g^{-3n/4}e^{-c/(2\sqrt g)}
 \le m!\left(\frac4c\right)^m
                         e^{-c/(4\sqrt g)}.
 \tag{14}
\]
Indeed \(g^{-1/2}\ge1\), and its \(m\)-th power is bounded by
the \(m\)-th exponential-series term with argument
\(c/(4\sqrt g)\). The complete analytic norm already retains all
degrees at its positive radius; (14) addresses a specified finite
derivative, not an unproved upgrade to a larger radius.

Quantitative relevant-coupling and source admission still require
their actual differentiated bounds. The statement here is that
a fixed finite Cauchy loss is not a no-go for the rare component.

## 6. The separate global classical cost

The companion coupling-scaled global theorem assigns an actual
global \(B_2/g^2\) contribution meeting a bad set the factor
\(\exp[81B_2|D|/g^2]\). With (2), its positive rare exponent
condition would be
\[
                        81B_2<c_R g^{3/2}.
 \tag{15}
\]
No fixed \(B_2>0\) satisfies (15) for every sufficiently small
\(g\). In particular, a globally bounded but nonzero classical
remainder is not admitted by the new charge merely because
its GOOD restriction obeys (12).

This is a limit of that particular absolute global majorant,
not a nonexistence theorem for the physical integral. A global
interaction growing only as \(B_{1/2}/\sqrt g\) is compatible
with the same arithmetic when \(81B_{1/2}<c_R\); its fixed part
and logarithmic collar costs are treated exactly as in (6)--(10).

A possible two-threshold argument keeps (2) for the analytic
small region, treats intermediate fields up to a fixed angle
by a complete coefficient-energy bound, and uses a separate
positive classical comparison on truly rough regions. Such a
proof must retain the scalar value and linear terms at the
actual mean, the exact physical normalization, and the connected
rough supports. It is not forbidden, but the needed complete
intermediate and global estimates have not been proved for the
actual generated scalar output.

## 7. Decision

Shrinking only the background radius does not repair the fixed
fine-slot estimate. Shrinking the actual fine GOOD radius as
well does give the proved component (11), on its specified
complete input class. It may be part of a valid C15 proof and
does not alter the field space or the acceptance criteria.

The unresolved physical matching is the full cubic/derivative
input estimate, the next-radius inclusion, and the globally
normalized classical remainder or replacement reference.
Those gaps cannot be replaced by (12) alone. The viable
coefficient-energy and two-threshold alternatives remain open;
this note makes no general no-go claim for them.
