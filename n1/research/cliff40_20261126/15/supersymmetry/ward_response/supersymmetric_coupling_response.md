# The full supersymmetry and Berezin-Euler coupling response

25 November 2026, America/Los_Angeles. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, physical_mass agent.
Issue 149 / Cliff40-15, Wilson–Majorana, frozen gate C15.
Input main: aac65b7e7e20d09d761487254c62fb962c06301c.
Output scope: 15/supersymmetry/ward_response/.

**Proved here:** an exact original-model identity centers the gauge
vacuum response at \(9V/2\), replaces its independent fermion response
by the full source degree and supersymmetry contacts, and leaves
explicit Wilson, clover, mass, and thermal defects. It holds for every
original ordered source polynomial. A full-spin quadratic calculation
also gives an explicit physical-scale bound for its kinetic mismatch.
Uniform interacting defect estimates and C15 remain open.

## 1. Exact inputs and the complete variation

The action, all source signs, and the odd variation are those of
[current_and_ward.md, (1)–(22)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/aac65b7e7e20d09d761487254c62fb962c06301c/n1/research/stage30_20261124/wilson/ward/current_and_ward.md),
blob 05529a8a27a14f7d99d927dc5f1daac5a51e85f5.
The positive Wilson-minus-clover identity is **inherited**, not new:
[positive_clover_completion.md, (5)–(8)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/aac65b7e7e20d09d761487254c62fb962c06301c/n1/research/stage45_interface_20261124/background/positive_clover_completion.md),
blob c89661cbb70eda6a002a46799058e9fbecacef1b.

Retain the full periodic compact gauge torus, one adjoint Majorana
field with antiperiodic temporal spin structure, and the original
real oriented measure \(d_C\lambda\). Write \(V=N^4\); the physical
mass condition uses \(3\mid N,\ N\ge6,\ |m|\le1/2592\). The local
algebra below itself holds at any finite periods for which the
displayed fields and tests are defined. Use
\[
S_{\rm total}=\frac{S_W}{g^2}
             +\frac12\lambda^TCD_W(m)\lambda,\qquad
\beta=\frac4{g^2},\qquad
\Sigma=\frac12\lambda^TC\lambda,\qquad
\chi_x=\sum_a\gamma(F_x^a)\lambda_x^a.
\tag{1}
\]
Here \(Z_N=\int[dU]d_C\lambda\,e^{-S_{\rm total}}\) denotes
the canonical \(\lambda\)-variable integral. Normalized statements
use its established strictly positive thermal integral on the
original mass interval; no pointwise Pfaffian positivity is
assumed. The original hopping normalization is retained as
specified in [exact_blocking.md, section 1](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/aac65b7e7e20d09d761487254c62fb962c06301c/n1/research/stage30_20261124/wilson/exact_blocking.md),
blob e002bf79664cbee709479407f7ae9a9728935fc1:
\[
Z_{\rm hopping}=(2\kappa)^{6V}Z_N,\qquad
\kappa=\frac1{2(m+4)},\qquad
\partial_m\log Z_{\rm hopping}
 =-\frac{6V}{m+4}-\langle\Sigma\rangle .
\tag{1a}
\]
The prefactor is independent of \(\beta\), so it changes neither
the coupling response nor its mixed \(\beta,m\) derivative.
Every original hopping-source row carries \((2\kappa)^{-1/2}\).
Its mass derivative is the same row divided by \(2(m+4)\);
an ordered product of \(r\) such rows contributes
\(rO/[2(m+4)]\), in addition to any other explicit mass dependence.
Thus a mass response retains the complete
\(\partial_m\langle O\rangle=\langle\partial_mO\rangle-
\langle\Sigma O\rangle+\langle\Sigma\rangle\langle O\rangle\);
these row derivatives are not
absorbed into a vacuum normalization.
All four spin positions remain. The color generators are
\(T_a=-i\sigma_a/2\). The clover is the original sum of four based
oriented leaves, and \(\gamma(F^a)=\sum_{\rho<\sigma}
\gamma_\rho\gamma_\sigma F_{\rho\sigma}^a\).

The source's \(Q_\xi\) is an **odd** derivation with a commuting
four-spinor parameter \(\xi(x)\); its single odd infinitesimal is
placed on the left. Choose any nowhere-zero scalar test \(f\),
periodic in space and antiperiodic in time, and put
\(\xi(x)=f(x)\xi\), where the last \(\xi\) is a full constant
commuting four-spinor. Thus
\[
\begin{aligned}
Q_{f\xi}U_{y\nu}&=v_{y\nu}U_{y\nu},\\
v_{y\nu}^b&=\frac g2\left[
 f_y\lambda_y^{bT}C\gamma_\nu
 +f_{y+\nu}(\operatorname{Ad}U_{y\nu})^{bc}
                       \lambda_{y+\nu}^{cT}C\gamma_\nu\right]\xi,\\
Q_{f\xi}\lambda_x^a&=-g^{-1}f_x\gamma(F_x^a)\xi .
\end{aligned}
\tag{2}
\]
Both endpoint factors in the transported term carry their original
antiperiodic continuation. Their product is periodic. A seam sign
in only one of these two factors would change (2).

The ordinary derivative with respect to the entire commuting
spinor \(\xi\) is a \(4\)-by-\(4\) Jacobian for a four-spinor output.
The spin trace used below sums all four output/input positions.
Before that contraction the following complete matrix-valued
identity holds:
\[
Q_{f\xi}\chi_x
 =\sum_{e,b,a}v_e^b\,\gamma(X_{e,b}F_x^a)\lambda_x^a
  -g^{-1}f_x\sum_a\gamma(F_x^a)\gamma(F_x^a)\xi .
\tag{3}
\]
The odd factor \(v_e^b\) stands to the left of the gluino.
The derivative \(X_{e,b}\) varies every occurrence of its link
in all four clover leaves: \(U_e\) is replaced by \(T_bU_e\),
and \(U_e^{-1}\) by \(-U_e^{-1}T_b\).
No background inverse occurs. The other required variation is
\[
Q_{f\xi}\Sigma
 =\sum_x(Q_{f\xi}\lambda_x)^TC\lambda_x
 =g^{-1}\sum_x f_x\xi^TC\chi_x .
\tag{4}
\]
Its sign uses \(\gamma(F)^TC=-C\gamma(F)\), with the source's
graded product rule. \(Q_\xi\) is independent of \(m\), but
depends on \(g\).

## 2. The actual curvature–kinetic combination

Clifford algebra and the original color trace give
\[
\operatorname{tr}_{\rm spin}\gamma(F^a)^2
 =-4\sum_{\rho<\sigma}(F_{\rho\sigma}^a)^2,\qquad
\operatorname{tr}_{\mathbf2}F_{\rho\sigma}^2
 =-\frac12\sum_a(F_{\rho\sigma}^a)^2 .
\tag{5}
\]
Equation (3) retains the entire spin matrix, including its
orientation-odd Clifford contribution. Its complete invariant
trace is the scalar identity
\[
\begin{aligned}
&\frac1{8g}\operatorname{tr}_{\rm spin}
  \frac{\partial}{\partial\xi}
       \sum_x f_x^{-1}Q_{f\xi}\chi_x\\
={}&-\frac1{g^2}\sum_{x,\rho<\sigma}
                  \operatorname{tr}_{\mathbf2}F_{\rho\sigma}(x)^2\\
&+\frac1{16}\sum_{\substack{x,e=(y,\nu)\\a,b}}
 f_x^{-1}\left[
 f_y\lambda_y^{bT}C\gamma_\nu+
 f_{y+\nu}(\operatorname{Ad}U_{y\nu})^{bc}
                     \lambda_{y+\nu}^{cT}C\gamma_\nu\right]
                 \gamma(X_{e,b}F_x^a)\lambda_x^a .
\end{aligned}
\tag{6}
\]
Every original spectator remains available. For the fermionic
term, the trace of the Jacobian of
\((r\xi)\gamma(XF)\lambda\), with odd row \(r\), is exactly
\(r\gamma(XF)\lambda\). Interchanging its odd factors would
reverse this sign. The coefficient is \((g/2)/(8g)=1/16\).

The exact action mismatch is therefore
\[
\begin{aligned}
&\frac{S_W}{g^2}+\frac38\lambda^TCD_W(m)\lambda
 -\frac1{8g}\operatorname{tr}_{\rm spin}
       \frac{\partial}{\partial\xi}
                 \sum_x f_x^{-1}Q_{f\xi}\chi_x\\
={}&\frac{S_W+
        \sum_{x,\rho<\sigma}\operatorname{tr}_{\mathbf2}
                                      F_{\rho\sigma}(x)^2}{g^2}
       +\frac38\lambda^TCD_W(m)\lambda\\
&-\frac1{16}\sum_{\substack{x,e=(y,\nu)\\a,b}}
 f_x^{-1}\left[
 f_y\lambda_y^{bT}C\gamma_\nu+
 f_{y+\nu}(\operatorname{Ad}U_{y\nu})^{bc}
                     \lambda_{y+\nu}^{cT}C\gamma_\nu\right]
                 \gamma(X_{e,b}F_x^a)\lambda_x^a .
\end{aligned}
\tag{7}
\]
The complete \(D_W=K+W+m\), its scalar mass, Wilson term,
hopping signs, and link dependence remain. This is a computed
local polynomial, not an assumed small residual. Its bosonic
part is the inherited nonnegative sum of quartic plaquette
prices and based-clover differences. The complete torus identity
counts each leaf with multiplicity four; an open patch needs its
actual boundary terms.

The factor \(3/8\) matches the complete four-spin kinetic
contraction because
\[
\sum_{\nu\ne\mu}\gamma_\nu\gamma_\mu\gamma_\nu=-3\gamma_\mu .
\tag{8}
\]
The original order of the two odd fields supplies the second
minus sign. Section 6 computes its exact finite-lattice
counterpart with the thermal test.

## 3. The complete source identity and the vacuum constant

Let \(O\) be any original ordered source polynomial, of either
parity, with all smooth gauge-dependent rows and external
sources retained. The even counting operator
\(\lambda^T\partial_\lambda\) uses the full left Grassmann
derivative and all \(12V\) original generators. Berezin
integration by parts gives
\[
\left\langle\frac12\lambda^TCD_W\lambda\,O\right\rangle
 =-6V\langle O\rangle
       +\frac12\left\langle\lambda^T\partial_\lambda O\right\rangle .
\tag{9}
\]
The integral of
\(\partial_\lambda\cdot[\lambda e^{-S_{\rm total}}O]\) is zero;
its terms are \(12V\langle O\rangle+
\langle\lambda^TCD_W\lambda\,O\rangle-
\langle\lambda^T\partial_\lambda O\rangle\).
No inverse or positive pointwise Pfaffian is used. A monomial
with \(r\) original gluino factors is sent to \(rO\), including
every external-source sign.

The inherited Ward law for the complete insertion \(\chi_xO\)
is
\[
\left\langle(Q_{f\xi}\chi_x)O\right\rangle
 =\left\langle\chi_xQ_{f\xi}O\right\rangle
   +\left\langle(Q_{f\xi}S_{\rm total})\chi_xO\right\rangle .
\tag{10}
\]
Here \(Q(\chi_xO)=(Q\chi_x)O-\chi_xQO\), for both parities
of \(O\). Every gauge-dependent row and every fermion factor
in \(O\) is varied. An external odd source on the left keeps
the original sign \(Q(\eta F\lambda)=-\eta Q(F\lambda)\).

For an even insertion \(A\), use the ordered expression
\(\operatorname{Cov}(A,O)=\langle AO\rangle-\langle A\rangle
\langle O\rangle\). This subtraction applies entry by entry to
the even product \((QS)\chi_x\) before its spin contraction.
Combining (9), (10), and normalized parameter differentiation
proves
\[
\begin{aligned}
\beta\partial_\beta\langle O\rangle
={}&\beta\langle\partial_\beta O\rangle
   +\frac38\langle\lambda^T\partial_\lambda O\rangle\\
&-\frac1{8g}\operatorname{tr}_{\rm spin}
       \frac{\partial}{\partial\xi}\sum_x f_x^{-1}
                                  \langle\chi_xQ_{f\xi}O\rangle\\
&-\operatorname{Cov}\!\left(
 \frac{S_W}{g^2}+\frac38\lambda^TCD_W\lambda
 -\frac1{8g}\operatorname{tr}_{\rm spin}
       \frac{\partial}{\partial\xi}
                     \sum_x f_x^{-1}Q_{f\xi}\chi_x,\ O\right)\\
&-\frac1{8g}\operatorname{tr}_{\rm spin}
       \frac{\partial}{\partial\xi}\sum_x f_x^{-1}
                \operatorname{Cov}\bigl((Q_{f\xi}S_{\rm total})
                                                 \chi_x,O\bigr).
\end{aligned}
\tag{11}
\]
The first connected insertion is exactly (7). Independent
vacuum normalization cancels. The source contact remains even
for a separated two-gluino source because its curvature and
transport rows are also varied.

At \(O=1\), (9) gives
\(\langle\lambda^TCD_W\lambda/2\rangle=-6V\), so
\[
\begin{aligned}
-\beta\partial_\beta\log Z_N-\frac92V
={}&\left\langle
 \frac{S_W}{g^2}+\frac38\lambda^TCD_W\lambda
 -\frac1{8g}\operatorname{tr}_{\rm spin}
       \frac{\partial}{\partial\xi}
                   \sum_x f_x^{-1}Q_{f\xi}\chi_x\right\rangle\\
&+\frac1{8g}\operatorname{tr}_{\rm spin}
       \frac{\partial}{\partial\xi}\sum_x f_x^{-1}
                   \left\langle(Q_{f\xi}S_{\rm total})\chi_x\right\rangle .
\end{aligned}
\tag{12}
\]
The positive constant is \((3/4)6V=9V/2\). The defect
terms in this original thermal identity have not been set to
zero.

## 4. Every Ward defect and the mixed mass contact

The source's full \(B\), including its mass term, is
\[
\begin{aligned}
B(x)={}&-R(x)+m\chi_x+\sum_a\gamma(F_x^a)(W\lambda)^a(x)\\
&+\frac{g^2}{4}\sum_{\mu,a}\gamma_\mu\lambda_x^a
\left[\lambda^TC\left(
 X_{(x,\mu),a}D_W+
 (\operatorname{Ad}U_{x-\mu,\mu}^{-1})^{ab}
                         X_{(x-\mu,\mu),b}D_W\right)\lambda\right].
\end{aligned}
\tag{13}
\]
\(R\) retains the original product, Bianchi, and force defects;
it is not redefined as (7). The exact finite Ward law is
\[
Q_{f\xi}S_{\rm total}
 =\frac1g\left[
 -\sum_{y,\mu}(\partial_\mu^cf)_y\xi^TCS_\mu(y)
 +\sum_y f_y\xi^TCB(y)\right].
\tag{14}
\]
The full spin contraction with the order in (11) is
\[
\begin{aligned}
&\frac1{8g}\operatorname{tr}_{\rm spin}
 \frac{\partial}{\partial\xi}\sum_x f_x^{-1}
         \operatorname{Cov}((Q_{f\xi}S_{\rm total})\chi_x,O)\\
={}&\frac1{8g^2}\sum_{x,y,\mu}f_x^{-1}(\partial_\mu^cf)_y
                         \operatorname{Cov}(\chi_x^TCS_\mu(y),O)\\
&-\frac1{8g^2}\sum_{x,y}f_x^{-1}f_y
                              \operatorname{Cov}(\chi_x^TCB(y),O).
\end{aligned}
\tag{15}
\]
In particular
\(\operatorname{tr}_{\rm spin}\partial_\xi
[(\xi^TCB)\chi]=-\chi^TCB\); its sign comes from the two
odd factors.

For \(O=\Sigma\), the counting operator returns \(2\Sigma\)
and (4) identifies the entire contact:
\[
\frac1{8g}\operatorname{tr}_{\rm spin}
 \frac{\partial}{\partial\xi}\sum_x f_x^{-1}
                       \langle\chi_xQ_{f\xi}\Sigma\rangle
 =\frac1{8g^2}\sum_{x,y}f_x^{-1}f_y
                                    \langle\chi_x^TC\chi_y\rangle .
\tag{16}
\]
The mixed coupling–mass response is consequently
\[
\begin{aligned}
\beta\partial_\beta\langle\Sigma\rangle
={}&\frac34\langle\Sigma\rangle
 -\frac1{8g^2}\sum_{x,y}f_x^{-1}f_y
                                      \langle\chi_x^TC\chi_y\rangle\\
&-\operatorname{Cov}\!\left(
 \frac{S_W}{g^2}+\frac38\lambda^TCD_W\lambda
 -\frac1{8g}\operatorname{tr}_{\rm spin}
       \frac{\partial}{\partial\xi}
                     \sum_x f_x^{-1}Q_{f\xi}\chi_x,\ \Sigma\right)\\
&-\frac1{8g^2}\sum_{x,y,\mu}f_x^{-1}(\partial_\mu^cf)_y
                   \operatorname{Cov}(\chi_x^TCS_\mu(y),\Sigma)
 +\frac1{8g^2}\sum_{x,y}f_x^{-1}f_y
                        \operatorname{Cov}(\chi_x^TCB(y),\Sigma).
\end{aligned}
\tag{17}
\]
Since \(\partial_m\log Z_N=-\langle\Sigma\rangle\), this is
also a mixed second derivative of the physical normalizer.
The two-point insertion is the original full clover–gluino
source, with all its electric and magnetic terms.

## 5. A relative estimate priced by explicit supersymmetry defects

Take the legitimate thermal test
\[
f(x)=e^{i\pi x_0/N},\qquad |f(x)|=1,\qquad
\partial_0^cf=i\sin(\pi/N)f,\qquad \partial_i^cf=0 .
\tag{18}
\]
These are exact, including the seam. Equations (11), (15) give
\[
\begin{aligned}
&\left|\beta\partial_\beta\langle O\rangle
 -\beta\langle\partial_\beta O\rangle
 -\frac38\langle\lambda^T\partial_\lambda O\rangle
 +\frac1{8g}\operatorname{tr}_{\rm spin}\frac{\partial}{\partial\xi}
                 \sum_x f_x^{-1}\langle\chi_xQ_{f\xi}O\rangle\right|\\
\le{}&
\left|\operatorname{Cov}\!\left(
 \frac{S_W}{g^2}+\frac38\lambda^TCD_W\lambda
 -\frac1{8g}\operatorname{tr}_{\rm spin}
       \frac{\partial}{\partial\xi}
                    \sum_x f_x^{-1}Q_{f\xi}\chi_x,\ O\right)\right|\\
&+\frac{\sin(\pi/N)}{8g^2}
             \sum_{x,y}\left|\operatorname{Cov}(\chi_x^TCS_0(y),O)\right|
 +\frac1{8g^2}
             \sum_{x,y}\left|\operatorname{Cov}(\chi_x^TCB(y),O)\right|.
\end{aligned}
\tag{19}
\]
The first input is the computed finite-range expression (7),
with its inherited positive gauge completion. The other inputs
are the original current and complete breaking insertion (13).
They contain no derivative of the unknown coupling response.
Thus (19) is a relative supersymmetry improvement criterion
with specified original contacts.
For a source polynomial containing external Grassmann variables,
the inequality applies simultaneously to every external-source
coefficient, with the displayed absolute value the complex modulus
of that coefficient. Every coefficient is retained. It may also
be summed over all coefficients with any fixed nonnegative weights.

For the vacuum, the absolute response
\(\left|-\beta\partial_\beta\log Z_N-9V/2\right|\) is bounded
by the absolute expectation of (7), plus
\[
\frac{\sin(\pi/N)}{8g^2}
 \sum_{x,y}|\langle\chi_x^TCS_0(y)\rangle|
+\frac1{8g^2}\sum_{x,y}|\langle\chi_x^TCB(y)\rangle|.
\tag{20}
\]
These are inequalities for the signed full physical functional.
No pointwise positive fermion measure is assumed. A useful
scale-uniform estimate must pay these connected original-source
quantities after the actual normalized block.

Further coupling differentiation differentiates
\(g=2/\sqrt\beta\), \(Q_{f\xi}\), its gauge velocity and gluino
shift, \(1/(8g)\), and the \(g^2/4\) term in (13).
They cannot be held fixed. Mass differentiation keeps \(Q\)
fixed and gives \(\partial_mB=\chi\), consistently with (16).
At fixed original fields and \(f\), the exact contacts are
\[
\beta\partial_\beta v=-v/2,\qquad
\beta\partial_\beta(Q_{f\xi}\lambda)=
                         (Q_{f\xi}\lambda)/2,\qquad
\beta\partial_\beta(1/(8g))=1/(16g),\qquad
\beta\partial_\beta(g^2/4)=-g^2/4 .
\tag{20a}
\]
Consequently (6) has the exact coupling derivative
\[
\beta\partial_\beta\!\left[
\frac1{8g}\operatorname{tr}_{\rm spin}
\frac{\partial}{\partial\xi}\sum_x f_x^{-1}Q_{f\xi}\chi_x\right]
=-\frac1{g^2}\sum_{x,\rho<\sigma}
                   \operatorname{tr}_{\mathbf2}F_{\rho\sigma}(x)^2 .
\tag{20b}
\]
Its complete kinetic term, with coefficient \(1/16\), is
independent of \(\beta\); no contact was discarded to obtain this.

## 6. Exact full-spin kinetic mismatch on the thermal free lattice

This section is at \(U=1\). It retains every lattice momentum,
all four spin positions, all three colors, and the thermal
spin structure. The dimensionless momenta and Wilson symbol are
\[
p_0=\frac{2\pi(n_0+1/2)}N,\qquad
p_i=\frac{2\pi n_i}N,\qquad
W(p)=\sum_{\mu=0}^3(1-\cos p_\mu).
\tag{21}
\]
Representatives may be shifted by \(2\pi\) in bounds below.
The exact four-clover linearization is
\[
F_{\rho\sigma}(p)
 =\frac i2\sin p_\rho(1+e^{-ip_\sigma})A_\sigma(p)
  -\frac i2\sin p_\sigma(1+e^{-ip_\rho})A_\rho(p).
\tag{22}
\]
In (2) the endpoint factor is
\(\frac g2[1+e^{i(p_\nu+\pi\delta_{\nu0}/N)}]\).
Together with the clover factor it gives, after removal of
the common \(g\),
\[
\frac i4\sin(p_\rho+\pi\delta_{\rho0}/N)
 [1+e^{-i(p_\sigma+\pi\delta_{\sigma0}/N)}]
 [1+e^{ i(p_\sigma+\pi\delta_{\sigma0}/N)}]
 =i\sin(p_\rho+\pi\delta_{\rho0}/N)
          \cos^2\!\frac{p_\sigma+\pi\delta_{\sigma0}/N}{2}.
\tag{23}
\]
Antisymmetry of the entire Grassmann bilinear averages the
symbols at \(p_0+\pi/N\) and \(p_0-\pi/N\). Thus the fermionic
term in (6) is exactly
\[
\begin{aligned}
\frac i8\sum_p\lambda(-p)^TC\Bigg[
&\gamma_0\sin p_0\cos(\pi/N)
                           \sum_{j=1}^3\cos^2(p_j/2)\\
&+\sum_{i=1}^3\gamma_i\sin p_i
 \left(\sum_{\substack{j=1\\j\ne i}}^3\cos^2(p_j/2)
             +\frac{1+\cos p_0\cos(\pi/N)}2\right)
\Bigg]\lambda(p).
\end{aligned}
\tag{24}
\]
The color sum remains in the full spinors. No thermal endpoint
has been replaced by a periodic one.

Subtracting (24) from the full \(3D_W/8\) bilinear leaves
the matrix
\[
\begin{aligned}
3(m+W(p))I
&+i\gamma_0\sin p_0\left[
 \sum_{j=1}^3\sin^2(p_j/2)
 +(1-\cos(\pi/N))\sum_{j=1}^3\cos^2(p_j/2)\right]\\
&+i\sum_{i=1}^3\gamma_i\sin p_i\left[
 \sum_{\substack{\nu=0\\\nu\ne i}}^3\sin^2(p_\nu/2)
                  +\frac{1-\cos(\pi/N)}2\cos p_0\right],
\end{aligned}
\tag{25}
\]
multiplied by \(\lambda(-p)^TC\) and \(\lambda(p)/8\).
Its squared operator norm is exactly \(9(m+W(p))^2\)
plus the sum of squares of the four displayed real
\(\gamma_\mu\) coefficients. In particular its operator norm is bounded by
\[
3|m|+3W(p)+
\left(\frac{W(p)}2+3(1-\cos(\pi/N))\right)
                                  \sqrt{\sum_\mu\sin^2p_\mu}.
\tag{26}
\]
For physical spacing \(a>0\), divide the matrix by \(a\).
The exact inequalities
\[
W(p)\le |p|^2/2,\qquad
\sqrt{\sum_\mu\sin^2p_\mu}\le |p|
\]
bound the actual bilinear coefficient, including \(1/8\), by
\[
\frac{3|m|}{8a}
+\frac{3a}{16}|p/a|^2
+\frac{a^2}{32}|p/a|^3
+\frac38(1-\cos(\pi/N))|p/a|.
\tag{27}
\]
At unit physical period \(Na=1\), the last term is at most
\(3\pi^2a^2|p/a|/16\). The mass, Wilson, clover derivative,
and thermal terms all remain. This bound holds at every
momentum; it does not restrict the source family.

## 7. Reproduction and the remaining closure input

The verifier checks the original spin algebra, complete
noncommuting compact clover derivatives on a finite
four-dimensional torus, the trace and Grassmann ordering
in (6), the full Wilson mismatch and thermal seam, the
complete free thermal symbol, and finite Berezin-Euler
source identities. Its certificate identifies each scope.

Equations (11), (12), (17), and (19) are new uses of the
original supersymmetry law. They remove an independent
leading vacuum response and replace coupling/mass
responses by the original supermultiplet contacts and
explicit breaking operators.
Exact normalized transport retains the kernel commutator
in the separately authored sibling block_transport packet.
The Euler identity applies to the full original quadratic
action before blocking; an interacting coarse density is
not assumed Gaussian.

The remaining input is a common-domain bound on the
connected source functionals in (19), including the
generated image of (7), the Wilson/cubic breaking, and
thermal current. Physical mass conditioning, current
mixing, every source degree, and all original variables
remain. No complete interacting renormalization-group
step, exact cutoff supersymmetry, Lean verification,
milestone change, or score change is claimed.
