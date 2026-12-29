# The original two-distance Ward residual after kinetic refitting

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint overlap D01.2 and C16.
Li Botao, operator. OpenAI Codex GPT-6 /root, author, 29 December 2026 UTC.
[Input 7a86c1a741db3f520b0188c5baca552b234e377e](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/7a86c1a741db3f520b0188c5baca552b234e377e).

Use [Fit](fit.md) and the fixed smooth weight $\varphi$ and
rational $\rho_0$ selected in [Ward §§4–6](../../mass_gap_d01_vanishing_sea_mass_20261229/ward.md).
Keep the same lifts, both $f=\varphi$ and $f(y)=\varphi(y/d)$,
the two sink traces and all four central differences in
[the AP identity (1)–(4)](../overlap_antiperiodic_ward_dec25.md).
The probe is at the origin. Write $R(m,\lambda)$ for any
of the six normalized readings of Ward (1) in physical units,
$$
   \bar c_i=a^{-7}c_i,\qquad
   \bar s_i=a^{-8}s_i,\qquad
   \bar\tau_i=a^{-8}\tau_i,\qquad i=1,2 .
$$
Here $\lambda$ specifies the **bare gauge coefficient** of
Fit (2) at that displacement. All auxiliary draws integrate
out of these microscopic readings. Write $E_N$ as in Ward §1
for a cost bounded for every $\epsilon>0$ by
$C_{\epsilon,d}\exp(C_{\epsilon,d}N^\epsilon)$ on the fixed
plateau. Constants in this class can change under fixed sums
and products.

## 1. Sensitivity at zero mass

On a sufficiently small fixed real interval in $\lambda$
at each retained $d$, for all sufficiently late candidates,
$$
 \begin{split}
 |R(0,\lambda)|+|\partial_\lambda R(0,\lambda)|&\le E_N,\\
 |R(m,\lambda)-R(0,\lambda)|&\le E_N\,m/a,
                      \qquad 0\le m\le a\rho .                    \tag{1}
 \end{split}
$$
The estimate for the derivative needs care. A product of $n$
uniformly bounded matrices can have a derivative far larger
than the allowed cost. We give the argument without
differentiating that product in absolute values.

First take the original massless prescription of
[Division §2](division.md). The current conversion matrix
$B_n=a^{-7/2}(C^1)^{-1}$ of [Transport (1)](../../mass_gap_d01_vanishing_sea_mass_20261229/transport.md)
is holomorphic on the displacement disk. Indeed
[Matching (1)](../overlap_current_comparison_matching_dec26.md)
expresses this inverse using the **forward** singleton
matrices of [Inverse (1)–(2)](../overlap_division_inverse_dec24.md)
with the fixed units. The continued bounds of
[Continuation §1](../overlap_division_continuation_dec25.md)
apply and give $\|B_n\|\le\exp(C(1+n))$ there by multiplying
the crude one-step bounds and the scale powers.
The use of bare slots before this conversion would leave
inverse powers of $a$ in a separated test.

On a fixed smaller **real** interval we may use
$\|B_n\|\le E_N$. To check uniformity in the target, the
stationary columns of Transport §§2–3 are fixed, and the
estimates of §4 use the real trial bands, the small regular
and assigned arrays and the fitted wave bounds. The
geometric summation of its (5) uses the same $C_A/l<1/2$
and $x_j$ throughout. At a fixed level the comparison (6)
there uses agreement of both placements **at that target**,
with the same mesh, strip, supported curvature direction
and exponentially small long part. Its inverse factor is
bounded by two by making the same initial choices. Thus the
final product price is bounded by a constant times a
polynomial in $1+n$ times
$$
     \exp\left(C_\eta
        \sum_{\substack{0\le j<n\\\mathrm{original\ levels}}}
                  (x^1_{j+1})^{-1+\eta}\right),
              \qquad 0<\eta<1 .
$$
The sum is at most $C_\eta(1+n)^\eta$ by integration of a
decreasing function of the level. The argument uses neither
a Ward lower bound nor a further choice of target.

Use the translation average and summation by parts of
[Ward (2)](../../mass_gap_d01_vanishing_sea_mass_20261229/ward.md) before testing the profiles.
They are exact for each bare gauge coefficient. They
can first be used for real displacements and continued
by the identity theorem. The translated supports stay
separated in every fixed period. Their smooth tensor
expansions cost a fixed sum of products of profile norms
by that argument, including the difference quotients.

At zero mass the two converted current insertions in
reference coordinates have a bounded analytic evaluation
on a smaller displacement disk by Continuation §1 and
Division (2). A single odd current has no scalar, and the
jets supported on the diagonal of both currents vanish by
separation. Consequently the crude complex bound for $R$
is $\exp(C_d(1+n))$ and its real bound is $E_N$, using
the two bounds on $B_n$. Apply [Response (1)](response.md)
with $p$ linear in $1+n$. The additional polynomial is
absorbed into $E_N$. This proves the first line of (1).

For the second line fix a real displacement and apply
[Ball (1)–(4)](../overlap_charged_ball_dec25.md) to
$U=m/b_n(\lambda)$. The radius for the local arrays is
uniform on the target interval by [Refit §1](../overlap_charged_refit_dec25.md).
The normalized radius in $U$ can be taken independent of
that real displacement at each fixed $d$ by Ball (4)
and Division (2), reducing the latter interval once.
Explicitly, if the compensated upper bound is $e^{M'V_0}$
on $|U|\le r/2$ and the lower bound at zero is
$e^{-C V_0}/2$, the disk $|U|\le r e^{-(M'+C)V_0}/16$
retains half the lower bound. The pure mass scalar cancels,
and the jets on both currents still vanish. Restore the
external factor $1-m$ as in Ward §2. The charged eigenline
estimate [Log (1)](../overlap_window_log_dec25.md) is uniform
on the real trial interval. Indeed its telescoping sum
uses the same stationary numbers, comparable $\beta_j$,
and the interval remainder of Trajectory (9). Alternatively,
for the only displacements used below it suffices to take
[Fit (4)](fit.md) on $|\lambda|\le C(1+n)^2\rho^2$.
Hence $a/b_n(\lambda)\le C(1+n)$, and Cauchy in $U$
with the real-in-$\lambda$ bound on $B_n$ proves (1).

## 2. Division using the original determinant

Let $\bar\delta=\bar c_1\bar\tau_2-\bar c_2\bar\tau_1$
and $\bar P=\bar s_2\bar\tau_1-\bar s_1\bar\tau_2$.
Along the branch of Fit (5) each reading changes from its
value at $(0,0)$ by at most
$$
     E_N\big(m/a+C(1+n)^2(m/a)^2\big)\le E_N\,m/a .
$$
For two readings $R,S$, expand the change of $RS$ as the
change of $R$ times the final $S$ plus the initial $R$
times the change of $S$. Thus both determinant polynomials
change by at most $E_N m/a$. The reference has $\bar P=0$
by the AP identity, including on the noninvertible strata,
and $|\bar\delta(0,0)|^{-1}\le E_N$ by Ward §6 at the two
specified distances. Since $\epsilon<\theta/2$ is available
for every fixed plateau, enlarge the onset until the change
of $\bar\delta$ is at most half its initial modulus. Then
$$
       |\bar\delta(m,\lambda)|^{-1}\le E_N,\qquad
       \left|\frac{\mathfrak m}{a}\right|
       =\left|\frac{\bar P(m,\lambda)}{\bar\delta(m,\lambda)}\right|
                           \le E_N m/a .                            \tag{2}
$$
This keeps the full defect of the AP identity (3) including
the cubic term. No defect has been deleted by setting the
two scalar coefficients equal. At $m=a\rho$ both (2)
and the signed local mass in Fit (1) tend to zero with
the chosen onsets. The exact massless solution is still
the origin of the comparison. Neither an additional
positive-mass root nor a determinant bound uniform on
an unrestricted sequence of growing volumes follows.
