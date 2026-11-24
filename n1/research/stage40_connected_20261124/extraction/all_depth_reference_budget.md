# Complete reference budgets for the uniform admitted-input family

**24 November 2026. Author: GPT-6 Astra Pro, extraction agent.
Human operator: Li Botao. Task: Issue 27.**

This supplies the complete reference part of a running-coefficient
bound at every depth of the newly specified reference family. It does
not reuse the first-step Wilson constants as if they described a later
reference. The scalar and matrix inputs here are the actual all-depth
positive gauge reference, its complete stationary map, and the globally
stabilized Majorana reference. The complete compact interacting output
norm remains the output of its own admitted-input integration theorem.

## 1. Exact reference and common positive domains

Use the actual scalar action and full normalized averaged kernel of
[all_depth_stationary_mean.md](../compact/all_depth_stationary_mean.md).
Its explicit fine-rooted action budget is `M_S` in (4), at independent
fine/coarse radius `2s_0`; its full connected stationary map is (23).
Every constant coefficient and every coarse argument is included.

For the frozen real Gaussian reference use the actual centered positive
action chosen in the compact assembly. Its Hessian can be the full
action or its declared physical length cutoff. Use `h_0,M_H,b_H,rho_H`
from
[all_depth_finite_covariance_core.md](../quartic/all_depth_finite_covariance_core.md).
In particular `M_H` includes the positive-subfamily budget. The smaller
unsplit bound `H_0` alone is not substituted for it, since a positive
subfamily can remove cancellations of the unsplit word list.

For the fine fermions use exactly `L_j^+=D_j^++m+Q^dagger Q` from
[global_stabilized_majorana_reference.md](global_stabilized_majorana_reference.md),
with its displayed signed mass interval and complete opposite curvature
interaction. The original physical step remains unchanged by that
reference identity. The positive global reference is not itself an
assertion that a later physical output belongs to its input class.

Every constant below is fixed before the coupling and volume. Reduce the
common coefficient radius and support exponent to the intersection of
the actual positive domains. The complete absolute stationary map must
meet every auxiliary mean target used below, including its constant
coefficients; the stationary theorem permits this by simultaneously
reducing the fixed curvature and coarse radius.

## 2. Entire stationary scalar value

The stationary theorem gives the full rooted mean norm at most
`r_*/2<=s_0/4` after its stated selections. Inserting this field in the
action series at fine radius `2s_0` has ratio at most one eighth.
The original-root contribution is bounded by `M_S`. For a root in a
mean factor, mark one of the fine slots. The other slots give
`n(1/8)^(n-1)<=1`, and the full rooted mean costs at most `s_0/4`.
All supports meet at the contracted fine coordinate. At a common
smaller support exponent this proves the sufficient bound

\[
 \boxed{\|
  S_j^+(U_{*,j})+\sum_a V_{g_j,a}(\bar U,U_{*,j})
           \|_{\rm fine\ root}\le2\mathcal M_S.}             \tag{1}
\]

This is the complete absolute value, including its scalar constant;
it is not merely a variation about a flat mean. The normalized kernel
potential uses exactly the same baseline constant as the compact
assembly. That baseline occurs separately in (11) below.

## 3. Complete Gaussian determinant for the actual frozen Hessian

The actual Hessian obeys `H_E(0)>=h_0 I`, with full scalar coefficient
row, column and rooted budget at most `M_H`. On its common complex
base polydisc its Hermitian part is at least `3h_0/4`.
For `0<=t<=1`, set

\[
 A_H(t)=(1-t)I+tH_E,
 \quad c_H=\min\{1,h_0/2\},\quad H_H=M_H+1,
 \quad\beta_H=b_H/2.                                        \tag{2}
\]

Assign each nonconstant Hessian atom length `2|Y|`, with all its
actual support, as in the mean theorem. Its length norm at `beta_H`
is paid by its input weight at `b_H`. The identity atom has length
zero. Thus (2), with the actual radius `rho_H`, supplies the inputs
of
[strong_compact_inverse_envelopes.md](strong_compact_inverse_envelopes.md).
Choose its explicit least finite cutoffs and radii using (1)--(10)
there, uniformly in `t`, and denote the resulting full scalar-entry
constants by `Lambda_H,row` and `Lambda_H,root`.

For clarity, these are explicit constants rather than unknown inverse
norms: use `lambda=2H_H^2/c_H`,
`q=sqrt(1-c_H^2/(4H_H^2))`, the displayed fourth-power `B_ell^sup`,
the finite length and power choices (3)--(4), and its exact `1/6`
Neumann remainder. The physical length cutoff of the scalar action
does not enter these uniform choices.

Let `a_H` be the resulting support exponent. At that exponent the
derivative `H_E-I` has row bound `M_H+exp(a_H)` and rooted bound
`M_H+12exp(a_H)`. Its exact logarithm is

\[
 \operatorname{Tr}\log H_E
       =\int_0^1\operatorname{Tr}
                [A_H(t)^{-1}(H_E-I)]\,dt.
                                                                  \tag{3}
\]

All scalar constants are included because the reference endpoint of
this homotopy is the identity. The complete connected trace budget is

\[
 \boxed{L_{H,\rm all}=
  \Lambda_{H,\rm root}(M_H+e^{a_H})
   +\Lambda_{H,\rm row}(M_H+12e^{a_H}).}                       \tag{4}
\]

The fine Gaussian reference contributes one half of (4). Its original
real covariance is frozen at the real coarse base in the contour
identity. The stronger analytic Hessian family above bounds all its
actual base dependence and scalar constant; it is not silently
substituted for a different covariance in the integral.

## 4. Absolute fine Pfaffian, with all long reference words

Use the stabilized reference's original `c_f,rho_f,H_f,beta_f`, where
`c_f=1/(4M_f)` is its common complex gap and `H_f` is its explicit
complete word budget. For the homotopy

\[
 A_f(t)=(1-t)I+tL_j^+,
 \quad c_f^{\rm hom}=\min\{1,c_f\},\qquad
                         H_f^{\rm hom}=H_f+1,               \tag{5}
\]

apply the same strong inverse construction with the actual
`beta_f,rho_f`. Denote its explicit constants by
`Lambda_f,row^hom,Lambda_f,root^hom`. They have the same formula
and finite cutoff selection as in Section 3, with (5) as input.
Every long covariant path and every stabilizing curvature atom remains
in the exact remainder of that construction.

At its support exponent `a_f<=min(1,beta_f/4)`, a sufficient strong
row and rooted bound for `L_j^+-I` is

\[
 \begin{split}
 D_{f,\rm row}&=144e(H_f+1),\\
 D_{f,\rm root}&=2304e(H_f+1)
    \frac{1+11e^{-\beta_f/2}+11e^{-\beta_f}+e^{-3\beta_f/2}}
         {(1-e^{-\beta_f/2})^5}.
 \end{split}                                                    \tag{6}
\]

Indeed a root in a length-`w` atom permits at most `(2w+1)^4`
initial endpoints. Use `(2w+1)^4<=16(w+1)^4`, the fourth-power
geometric sum and the complete scalar-entry factor 144. This bounds
the separate coefficientwise compact suprema before the endpoint sum.

The original full Majorana orientation and positive accretive branch
give the exact homotopy logarithm

\[
 \log\frac{\operatorname{Pf}(CL_j^+)}{\operatorname{Pf}C}
       =\frac12\int_0^1\operatorname{Tr}
                     [A_f(t)^{-1}(L_j^+-I)]\,dt.
                                                                  \tag{7}
\]

Its complete fine-rooted constant before stationary composition is

\[
 L_{\rm Pf,all}=\frac12\left[
  \Lambda_{f,\rm root}^{\rm hom}D_{f,\rm row}
       +\Lambda_{f,\rm row}^{\rm hom}D_{f,\rm root}\right].   \tag{8}
\]

This includes the absolute Pfaffian constant, not only its variation
relative to a staircase. Choose the auxiliary radius also below
`rho_f/(432V_f^hom)` for this homotopy, where `V_f^hom` is its
explicit fixed polynomial box. Reduce the full absolute mean to
at most one sixteenth of this target, as well as the covariance target.
Choose `b>0` with `64b` below `a_f`, the covariance atom exponent,
and the mean exponent. The same full-constant support substitution
has factor

\[
 C_{\rm mean}=e^{64b}
       \left[33^4+12\left(\frac{1+e^{-4b}}{1-e^{-4b}}\right)^4\right].
                                                                  \tag{9}
\]

It gives the actual stationary Pfaffian bound
`C_mean L_Pf,all`. Its root in a distant constant mean atom is paid
by the reserved support exponent. No compact kernel denominator is
being continued by this fermionic substitution.

## 5. Complete retained quadratic and universal scalar factor

Use the actual guarded covariance budget
`Lambda_guard=C_guard*(Lambda_row+Lambda_root)` in (9) of
[all_depth_guarded_majorana_sources.md](all_depth_guarded_majorana_sources.md)
at the common smaller exponent. Its mean endpoint is a special case
of the same complete inverse bound. At retained radius two the full
reference quadratic has the sufficient fine-rooted bound

\[
 C_{\chi,\rm all}=72e^{4b}+18\cdot216^2\Lambda_{\rm guard}.
                                                                  \tag{10}
\]

The first term is the entire diagonal `3I` quadratic. In the second,
`(3/2)*2^2=6` pays the retained radius, and the three root placements
in `QG_*Q^dagger` give the additional factor three. The complete central
original-source mixed and contact terms stay inside the interacting
compact integral. They are not added to (10) a second time.

At coupling `g_j` the universal measure and normalized-kernel baseline
is still the exact per-cell number

\[
 k(g_j)=732\log g_j-610\log2-122\log\pi-6\log3
        +16/g_j^2-4\log Z(4/g_j^2),\qquad
 Z(t)=\sum_{n\ge0}\frac{(t^2/4)^n}{n!(n+1)!}.             \tag{11}
\]

There are exactly 244 nonforest links, 732 real gauge coordinates,
and twelve retained Majorana coordinates per cell at each step.
The factor `3^(-6)` and the original compact/dummy Gaussian
normalizations therefore have the same exact counts. Changing a
reference is compensated inside the complete interaction; it does
not change this measure factor. All reference actions here use the
same explicitly separated kernel baseline as (11).

## 6. Actual scope of the running coefficient bound

Let `epsilon_int,j` be the complete joint fine-rooted output norm
proved by the actual admitted-input compact theorem at step `j`,
including every non-Gaussian interaction, original source, Haar
density, guarded Jacobian, scalar perturbation and retained higher
degree. This quantity is not inferred from a preceding physical output
merely because it has a small chart norm.

Choose `a_ext` and the final positive coarse radius below all actual
reference and interaction domains, including `4a_ext<=min(4b,a_H)`.
The complete coarse-rooted running input to the extraction is then

\[
 \boxed{\begin{split}
 \epsilon_{\rm full,j}={}&e^{4a_{\rm ext}}|k(g_j)|\\
 &+81\left[
    \epsilon_{\rm int,j}+\frac{2\mathcal M_S}{g_j^2}
      +\frac12 L_{H,\rm all}+C_{\rm mean}L_{\rm Pf,all}
      +C_{\chi,\rm all}\right].
 \end{split}}                                                   \tag{12}
\]

Every reference constant in (12) has been determined from the actual
uniform reference inputs above; neither a later inverse nor a physical
partition ratio is left as an unstated bound. The explicit first-step
constant remains the different `epsilon_full,E(g)` in the first-step
reference note. It is not reused for (12).

Apply the full-output extraction on the actual volume. On the independent
volume family it gives

\[
 |m_{j,\Gamma}|\le\epsilon_{\rm full,j}/2,\quad
 |z_{j,\Gamma,\mu}|\le\epsilon_{\rm full,j}/(2a_{\rm ext}),\quad
 \sum_{p\le q}|c_{j,pq}|
    \le81\epsilon_{\rm full,j}(462\rho^{-2}+30\rho^{-4}).   \tag{13}
\]

Its exact remainder and its dependent-small-torus prescription use the
same full constant (12). All retained degrees at least three and all
original-source coefficients are still controlled directly by the
complete interaction output; the reference terms are scalar or quadratic.

Equations (12)--(13) describe running coefficients for every admitted
step with its own actual compact output bound. They do not assert that
an earlier generated output satisfies the next global interaction
envelope, the required fine fermion radius, or a tuned mass/coupling
trajectory. Those implications require their separate physical
membership and scale estimates.
