# The actual connected stationary mean for the positive gauge reference at every depth

**24 November 2026. Human operator: Li Botao. AI author: GPT-6 Astra Pro,
compact-complement agent. Parent: [Issue 27](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/27).**

This constructs the stationary mean of the actual positive reference
\(S_j^+\) plus the full normalized averaged gauge kernel. It does not
import the stationary mean of the different covariant reference used in
earlier work. All its constant and nonconstant coarse coefficients have
complete connected supports. The constants are uniform in depth, volume,
and allowed coarse holonomies.

The scalar positive and word inputs are
[positive_reference_localization.md](positive_reference_localization.md)
and [all_depth_relative_centering.md](all_depth_relative_centering.md).
The complete matrix inverse is the exact connected inverse theorem in
[finite_support_inverse_logarithm.md](../../stage35_followup_20261124/sources/finite_support_inverse_logarithm.md).

## 1. Uniform action and force budgets in actual local coordinates

Keep the constants \(c,A,M,N,\sigma_+\) and \(C_{\rm fin}\) of the
two scalar input notes. Set
\[
\begin{split}
 h_0&=c/13632,\qquad
 \delta_{\rm pos}=\frac{c}{6816\pi^2 C_{\rm fin}},\\
 s_0&=\min\{1/15360,\sigma_+/96\},\\
 b_0&=\min\{\sigma_+/1296,\log2/6561\},\qquad
 a_0=81b_0,\qquad m_0=\sigma_+-2a_0-12s_0>0,\qquad q_0=e^{-m_0}.
\end{split}
 \tag{1}
\]
The symbols \(a_0,q_0\) in this note are local scalar constants and
are unrelated to source-atom exponents or the compact rough-cell weight.

Fix a real coarse center with plaquette chord at most
\(\delta\le\delta_{\rm pos}\). Its local staircase is \(E\).
For the nearby complete coarse field \(\bar U(z)\), use its actual
local staircase \(E(z)\) and full fine variables
\[
                 U_e=E_e(z)e^{iu_e\cdot\sigma/2}.
 \tag{2}
\]
Every coarse coordinate and all 244 nonforest links per cell remain.
The scalar action under consideration is exactly
\[
 \mathcal S_j(z,u)=S_j^+(E(z)e^{iu\cdot\sigma/2})
       +\sum_a V_{g,a}(\bar U(z),E(z)e^{iu\cdot\sigma/2}),
                         \qquad 0<g\le1/4.
 \tag{3}
\]
Its normalized-kernel constants are the original constants.

Each fine word is first assigned its actual visited coarse cells, then
those cells are filled by all their fine sites. Its full support, including
every local staircase coarse argument, is contained in this filled set.
Its cardinality is at most 81 times the original word support. A fixed
root in a filled cell has at most 81 possible original fine root positions.
The staircase value of a boundary link is the single coarse link between
the two cells already visited by that fine link; internal staircase links
are identity. Thus this support conversion includes the actual coarse
arguments, not only the differentiated endpoints.

At independent fine and coarse component radii \(2s_0\), a physical
fine word has the majorant of relative-link radius \(4s_0\). Using the
full square-reference word bound gives the following complete fine-rooted
action coefficient budget at support exponent \(b_0\):
\[
\begin{split}
 T_1(q)&=\frac{32q(1+q)^7}{(1-q)^9}
                      +8\left(\frac{1+q}{1-q}\right)^8,\\
 \mathcal M_S&=
 81e^{8a_0+48s_0}
          [12A^2T_1(q_0)+48c+192]+324e^{6561b_0}.
\end{split}
 \tag{4}
\]
The last term is the entire four-kernel contribution: each complete
potential has coefficient norm below one at the larger normalization
radius \(1/480\), and \(4s_0\le1/3840\). Its original support lies
in one cell neighborhood. The factor \(324=81\cdot4\) counts all
possible coarse anchors at a fixed fine root. The actual denominator,
its square root, and its zero-free logarithm are included.

Write \(F_j(z)\) for the full fine derivative of (3) at \(u=0\), and
\(H_E(z)\) for its full second derivative there. These are derivatives
of the complete action, not separately chosen forces or quadratic forms.
The normalized kernel has exactly zero fine derivative at the staircase,
also for complex coarse arguments: every averaged path there equals its
coarse link, its determinant is one, and every first fine variation has
zero trace in that relative frame. Thus only the gauge reference contributes
to \(F_j\).

For its force, telescope each physical-relative word as in the curved
comparison. There are at most two inserted \(E_p^{\pm1}-1\) factors.
At coarse coefficient radius \(\rho\le s_0\), their complete norms
are bounded by
\[
                  \delta+e^{6\rho}-1\le\delta+12\rho.
 \tag{5}
\]
Sum every first fine derivative, including the three generator coordinates
of every occurrence. The derivative cost is at most three times the word
length. The resulting full rooted force bound is
\[
 \boxed{\|F_j\|_{\rm root}\le\mathcal M_F(\delta+12\rho),}
 \tag{6}
\]
where the following explicit constant has additional slack:
\[
\begin{split}
 T_2(q)={}&
 \frac{64q(1+q)^6(1+16q+q^2)}{(1-q)^{10}}
 +\frac{512q(1+q)^7}{(1-q)^9}
       +64\left(\frac{1+q}{1-q}\right)^8,\\
 \mathcal M_F={}&81e^{8a_0+48s_0}
          [48A^2T_2(q_0)+1536c+3072].
\end{split}
 \tag{7}
\]
The exact sum \(T_2\) is the second length moment, obtained by applying
\((2q\,d/dq+8)^2\) to the eight geometric sums. For the mixed square
words, six orientations, total coefficient \(2|a_ya_z|\), the three
coordinate derivative factor, and the root translation count require at
most \(36A^2T_2\); the displayed 48 is larger. The two local word
families require at most \(1152c+2304\); their displayed constants
are likewise larger. Remaining complex staircase factors are bounded
by the same \(e^{6s_0\ell}\) majorant as in (4). This proves (6)
for the complete coefficient sum, not just its real value.

## 2. Actual Hessian gap and its connected inverse

The centered comparison theorem gives at every real coarse center in
this domain
\[
                               H_E(0)\ge h_0 I.
 \tag{8}
\]
For the full action this also follows by increasing the positive pair
length cutoff: its action and Hessian converge absolutely by the complete
word moments, while the lower bound is independent of that cutoff.

Extract the entire fine quadratic degree in (4). A sufficient complete
matrix row, column, and rooted coefficient bound at coarse radius \(s_0\)
and support exponent \(b_0\) is
\[
                            H_0=\max\{1,2\mathcal M_S/s_0^2\}.
 \tag{9}
\]
The scalar-entry bound dominates the full internal-block operator norm.
Both endpoints and every coarse background argument remain in the atom
support. Each quadratic coefficient is differentiated at most twice;
the factor in (9) is larger than that direct coefficient extraction.

Every term of \(H_E(z)-H_E(0)\) has positive coarse degree. Choose
\[
                 \rho_H=s_0\min\{1/2,h_0/(4H_0)\}.
 \tag{10}
\]
Then the whole complex polydisc obeys
\(\|H_E(z)-H_E(0)\|\le h_0/4\), so
\(\operatorname{Re}H_E(z)\ge3h_0I/4\).

To specify the complete inverse without an unknown constant, apply the
connected inverse theorem with
\[
              c_H=h_0/2,\qquad H=H_0,\qquad
              \beta_H=b_0/2,\qquad\rho=\rho_H.
 \tag{11}
\]
Assign length \(2|Y|\) to each connected Hessian atom. A spanning tree
traversed twice verifies the support and endpoint bounds, and the weighted
input in (9) then verifies the theorem's length norm exactly.

Explicitly set
\[
\begin{split}
 \lambda_H&=2H_0^2/c_H,
       &q_H&=\sqrt{1-c_H^2/(4H_0^2)},\\
 B_\ell&=\frac{\sqrt{12}(2\ell+1)^2}{\lambda_H}
                        \frac{1+q_H}{(1-q_H)^3},
       &t_\ell&=eH_0e^{-\beta_H\ell/2}.
\end{split}
 \tag{12}
\]
Choose the least integer \(\ell\ge16\) such that
\(H_0e^{-\beta_H\ell}\le c_H/2\) and
\(t_\ell B_\ell\le1/32\). Choose the least integer \(N_H\ge1\)
such that \(\sqrt{12}(2N_H\ell+1)^2q_H^{N_H}\le1/32\). Put
\[
 V_H=(4N_H\ell+3)^4,\quad
 \rho_I=\rho_H/(48V_H),\quad
 a_I=\min\{1,\beta_H/4,\log(4/3)/V_H\},
 \tag{13}
\]
and
\[
 J_\ell=16eH_0e^{-\beta_H\ell/4}
  \frac{1+11e^{-\beta_H/4}+11e^{-\beta_H/2}
                                  +e^{-3\beta_H/4}}
       {(1-e^{-\beta_H/4})^5}.
 \tag{14}
\]
These finite choices depend only on the uniform reference constants.
The actual inverse \(C_E=H_E^{-1}\), including its full constant
and every long word, has the complete scalar-entry bounds
\[
\begin{split}
 R_C&=144\,\frac65\frac83 B_\ell,\\
 R_C^{\rm root}&=144\left\{
 \frac65V_H\frac83B_\ell
 +\frac{36}{25}\frac83B_\ell
     \left[\frac{V_H}{12}
              +(J_\ell+t_\ell V_H)\frac83B_\ell\right]\right\}.
\end{split}
 \tag{15}
\]
The factor 144 is the conservative complete internal-block to scalar-entry
conversion. The inverse theorem supplies the actual connected support
representation, rather than only numerical endpoint decay.

## 3. The rooted analytic contraction

Use field-valued coefficient series whose output fine coordinate belongs
to every declared connected support. Their norm is the full rooted
coarse coefficient sum at exponent \(a_I\) and radius at most \(\rho_I\),
summing every output scalar coordinate and every coefficient. Its anchored
norm is no larger. Multiplication by the inverse has operator bound
\[
                           B_C=R_C+R_C^{\rm root}.
 \tag{16}
\]
This follows by placing a root either in the inverse atom or in the field
atom; their supports meet at the contracted complete fine endpoint.

Let \(\mathcal N_j(z,u)\) be the exact force after its fine degrees zero
and one are removed:
\[
        \nabla_u\mathcal S_j(z,u)
                      =F_j(z)+H_E(z)u+\mathcal N_j(z,u).
 \tag{17}
\]
No action or field sector has been removed: (17) is its full Taylor identity.
For complete field series with rooted norm at most \(r\le s_0/2\),
the absolute action budget (4) gives
\[
\begin{split}
 \|\mathcal N_j(z,u)\|_{\rm root}
                         &\le9\mathcal M_S r^2/s_0^3,\\
 \|\mathcal N_j(z,u)-\mathcal N_j(z,v)\|_{\rm root}
                         &\le32\mathcal M_S r\|u-v\|_{\rm root}/s_0^3.
\end{split}
 \tag{18}
\]
Here is an explicit coefficient count. For fine action degree \(n\ge3\),
one derivative contributes \(n\), two marked legs contribute
\(n(n-1)\), and three marked legs contribute \(n(n-1)(n-2)\).
At the unused radius ratio at most one half,
\[
 n2^{-(n-3)}\le3,\quad
 n(n-1)2^{-(n-3)}\le6,\quad
 n(n-1)(n-2)2^{-(n-3)}\le16.
 \tag{19}
\]
The first norm in (18) counts roots in the original action support and
roots in a substituted field factor, giving \(3+6=9\). For the
difference, root in the original support, in the difference factor,
or in a different substituted factor gives \(6+6+16=28<32\).
The original supports and every substituted support meet at their fine
coordinate slots. Thus these are complete connected coefficient estimates,
including arbitrarily remote background roots.

Choose
\[
 r_* =\min\left\{\frac{s_0}{2},
       \frac{s_0^3}{128B_C\mathcal M_S},
       \frac{h_0s_0^3}{128\mathcal M_S}\right\}.
 \tag{20}
\]
Select the actual positive coarse domain by
\[
\begin{split}
 0<\delta_*&\le\min\left\{\frac{\delta_{\rm pos}}2,
                           \frac{r_*}{8B_C\mathcal M_F}\right\},\\
 0<\rho_*&\le\min\left\{\frac{\rho_I}2,
                           \frac{r_*}{96B_C\mathcal M_F}\right\}.
\end{split}
 \tag{21}
\]
For a real center of curvature at most \(\delta_*\), define the exact
iteration on the closed rooted ball of radius \(r_*\) by
\[
 u^{(0)}=0,\qquad
 u^{(n+1)}=-C_E\left[F_j+\mathcal N_j(z,u^{(n)})\right].
 \tag{22}
\]
Equations (6), (16), and (21) give \(\|C_EF_j\|\le r_*/4\).
Equations (18) and (20) make the nonlinear Lipschitz constant at most
one quarter, and its value bound at radius \(r_*\) at most
\(9r_*/128\). Thus (22) maps the ball into itself and is a strict
contraction in the complete rooted coefficient norm.

It has a unique limit on this ball, with
\[
 \boxed{\displaystyle
 \nabla_u\mathcal S_j(z,u_{*,j}(z))=0,\qquad
 \|u_{*,j}\|_{\rm root}
        \le2B_C\mathcal M_F(\delta_*+12\rho_*).}
 \tag{23}
\]
The anchored bound follows from the same norm. Every iterate has actual
connected supports and full coarse Taylor coefficients; absolute convergence
therefore preserves these properties. The series is holomorphic in all
original coarse variables on its stated positive radius. At a flat
coarse field its constant mean is zero, while arbitrary allowed flat
holonomies have remained throughout.

The third restriction in (20) additionally controls the change of the
additive-coordinate Hessian on this ball. Its real part remains bounded
below by a fixed positive fraction of \(h_0\). The exponential coordinate
map has invertible differential on this smaller ball. Hence (23) is the
actual stationary equation under all multiplicative physical variations,
not a coordinate restriction.

## 4. Absolute guarded displacement and exact scope

The physical mean is
\(U_{*,j}(z)=E(z)e^{iu_{*,j}(z)\cdot\sigma/2}\). Its absolute
displacement relative to the original real local integration staircase is
\[
                  A_{*,j}(z)=\log[U_{*,j}(z)E(0)^{-1}].
 \tag{24}
\]
Use the complete exponential and logarithmic majorant series to form (24).
Their arguments have strict positive margins by (20)–(23). Each local
staircase factor and every full mean atom is retained in its support.
The absolute-map composition proof applies with (23) in place of the
older mean constants. In particular, simultaneously shrinking
\(\delta_*\) and \(\rho_*\) makes all anchored and rooted coefficients
of (24), including its constant atoms, smaller than any prescribed
positive guard or fine-gap target. Shrinking only the positive Taylor
degrees would not do this.

This theorem is uniform in \(j\), \(g\le1/4\), compatible volume,
and allowed coarse holonomy. It constructs the actual stationary map
of the new reference itself. The complete global Majorana reference and
the finite-collar Gaussian comparison remain separate components of
the compact theorem. No stationary equation for a later interacting
output, no critical trajectory, and no output-to-next-input inclusion
is asserted by (23).
