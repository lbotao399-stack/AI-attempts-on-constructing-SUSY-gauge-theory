# An exact kinetic insertion in the original physical Wilson numerator

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201, Wilson–Majorana C14 and C18
at B08. Human operator Li Botao. OpenAI Codex GPT-6 /root,
22 December 2026 UTC. Input main **e065cbc10e3d3ad4eb2686bb6edb85a2c504fb5f**.

## 1. The two integrations

Use the full sequence and source conventions in the
[physical target](wilson_ward_physical_dec22.md). In particular
$3\mid N$, $N\ge36$, $t=N/3$, $g^2=1/\log N$,
$\beta=4/g^2$, the spin is antiperiodic only in time and the links
are periodic. The normalized expectation $\langle\cdot\rangle_m$
divides the signed, negative-action Majorana integral by the
original $Z_N(m)$, including the same $\operatorname{Pf}(C)$
division in both. No division is made at a fixed gauge field.

Use [the complete physical contractions (1)–(5)](../stage41_physical_20261125/mass/physical_ward_reflection_and_spectrum.md)
**559730c22753e2559903b381b06d4f3cdb5af2f7**.
For the complete spatial sum $\Phi_t$ of either the full $\chi$ or
its electric part $\chi^E$, use the full point probe $\chi(0)$ and
$\mathcal G^\Phi(t)=\langle\Phi_t\chi(0)^T\rangle_m$. Take
$\ell_1(G)=\operatorname{tr}(CG)$ and
$\ell_2(G)=\operatorname{tr}(C\gamma_0G)$ with the original charge
matrix $C$. Write $c_i=\ell_i(\mathcal G^\chi)$ and
$e_i=\ell_i(\mathcal G^{\chi^E})$. With $\partial_0^c$ half the
forward minus backward shift,
$$
 \begin{aligned}
 \tau_1&=\partial_0^c e_2,\qquad \tau_2=\partial_0^c e_1,\\
 \delta&=\widehat\delta/Z_N^2=c_1\tau_2-c_2\tau_1,\\
 P/Z_N^2&=(\partial_0^c c_1)\tau_1-(\partial_0^c c_2)\tau_2 .
 \end{aligned}                                                       \tag{1}
$$
The two factors of every product have independent full integrations.

Set $J=C\gamma_5$ on each site, including the identity on adjoint
color. Use the same letter on the direct sum. For a covariant
gauge matrix $Y$ with $Y^T J=JY$ use the following linear
insertions, with $\lambda$ the original Majorana field:
$$
 \begin{aligned}
 A_t^\Phi(Y)&=\tfrac12\left\langle
  \operatorname{tr}\big(J\Phi_t\chi(0)^T\big)
                      \lambda^T JY\lambda\right\rangle_m,\\
 \mathfrak L_t(Y)&=(\partial_0^c A_t^\chi(Y))\tau_1
               -(\partial_0^c c_2)\partial_0^c A_t^{\chi^E}(Y).
 \end{aligned}                                                       \tag{2}
$$
The difference moves only the sink. This includes both orders of
the clover planes, every collision, and any disconnected term.

## 2. Exact removal of an equation insertion

With $D_W(m)=m+R+K$ of the [axial law (4),(8)](../stage30_20261124/wilson/axial_mass/center_axial_law.md)
**32ae3aa3873b45c9a7826f49e846921b4034e075**,
let $H_m=\gamma_5D_W(m)$. Then $JH_m=CD_W(m)$ is skew,
$H_m^T J=JH_m$ and $H_m$ is Hermitian. At all three clock times,
$$
 A_t^\Phi(m+R)=\ell_1(\mathcal G^\Phi),\qquad A_t^\Phi(H_m^2)=0 .
                                                                        \tag{3}
$$
Indeed under $\delta_5\lambda=\mathrm i\gamma_5\lambda$ each of
the two field coefficients commutes with $\gamma_5$ since every
plane has even Clifford degree. The variation of
$\operatorname{tr}(J\Phi_t\chi(0)^T)$ is
$2\mathrm i\operatorname{tr}(C\Phi_t\chi(0)^T)$ by
$\gamma_5^TC=C\gamma_5$. The action variation is
$\mathrm i\lambda^T J(m+R)\lambda$. The Jacobian has zero first
variation.

For the second equality use $\delta\lambda=H_m\lambda$ at fixed
links. The trace of $H_m$ vanishes by the spin traces, and
$$
 \delta(\lambda^T JH_m\lambda/2)=\lambda^T JH_m^2\lambda .
$$
On either external field the variation is an equation row,
$\gamma_5D_W(m)\lambda$. The only possible partner is the
remaining ordinary field at a different site, so its contact
vanishes by [the undivided equation identity (3)–(6)](wilson_equation_distributions_dec07.md)
**3e30c28545f76b2563ca8681e35fe39fafca7275**.
Both changes hold in the finite exterior algebra also at exact
kernels. No fermion row of the probe or sink has been projected out.

Since $\{\gamma_5,H_0\}=2R$, one has
$H_m^2=H_0^2+2mR+m^2$. Thus
$(1+m)(m+R)-H_m^2/2=m+m^2/2+R-H_0^2/2$ gives
$$
 \boxed{(1+m)P/Z_N^2=(m+m^2/2)\mathfrak L_t(1)
                          +\mathfrak L_t(R-H_0^2/2).}               \tag{4}
$$
In particular $\mathfrak L_t(1)$ is a full pseudoscalar response
in one of the two histories. Equation (4) gives no identification
of this response with $\delta$.

## 3. The noncommuting kinetic term

For the signed adjoint shift $T_\mu$ on axis $\mu$, put
$R_\mu=1-(T_\mu+T_\mu^\dagger)/2$ and
$\nabla_\mu=(T_\mu-T_\mu^\dagger)/2$. Then
$R_\mu^2-\nabla_\mu^2=2R_\mu$ by unitarity. Using
$K=\sum_{\mu\ {\rm axes}}\gamma_\mu\nabla_\mu$,
$$
 \begin{aligned}
 H_0^2&=(R-K)(R+K)\\
 &=2R+[R,K]
    +\sum_{\mu<\nu\ {\rm planes}}
       \big(\{R_\mu,R_\nu\}
             -\gamma_\mu\gamma_\nu[\nabla_\mu,\nabla_\nu]\big).
 \end{aligned}                                                       \tag{5}
$$
Brackets are the difference of orders and braces the sum.
At identity links the Fourier symbol of $R-H_0^2/2$ is exactly
$-\sum_{\mu<\nu\ {\rm planes}}(1-\cos q_\mu)(1-\cos q_\nu)$ at
momentum $q$. The commutators in (5) remain in the interacting
insertion.

## 4. A localized decomposition of (4)

At every site $x$ use the translated tent $\alpha_x$ and the
twelve transported columns $\psi_x$ of
[axial symbol (1)](wilson_axial_symbol_dec22.md)
**200a53b163db9e993c73ac87c0075159bfa7f058**.
Take the integer range $r\ge2$ with $4r^2+r+3<N/2$.
In the following sum $T_\mu^+=T_\mu$ and $T_\mu^-=T_\mu^\dagger$:
$$
 \begin{aligned}
 Y_x&=\tfrac14\sum_{\mu,\pm\ {\rm oriented\ axes}}
       (T_\mu^\pm-1)^\dagger\alpha_x(T_\mu^\pm-1)
                           -\tfrac12 H_0\alpha_xH_0,\\
 r^{-4}\sum_{x\ {\rm sites}}Y_x&= R-H_0^2/2 .
 \end{aligned}                                                       \tag{6}
$$
This follows from $\sum_{x\ {\rm sites}}\alpha_x=r^4$ at each site.
All terms in $Y_x$ are Hermitian and $Y_x^TJ=JY_x$ by real adjoint
transport and $H_0^T J=JH_0$.

Fix a spatial oriented plaquette $f$ based at $x$. For $0\le u\le1$
allow a change of the test columns at the root,
$$
 \begin{aligned}
 d_x(y)&=\mathbf1_{y=x}\big(\operatorname{Ad}U_f(x)-1\big)
                           \otimes 1_{\rm spin},\qquad
 \psi_{x,u}=\psi_x+u\,d_x,\\
 E_{x,u}&=r^{-4}\psi_{x,u}^\dagger Y_x\psi_{x,u},\qquad
 V_{r,u}=R-H_0^2/2-\operatorname{diag}_{x} E_{x,u}.
 \end{aligned}                                                       \tag{7}
$$
Here $\operatorname{diag}_x$ puts each full matrix on its site.
This changes only the decomposition. With $J_x$ the site form,
$\psi_{x,u}^T J=J_x\psi_{x,u}^\dagger$ by
[the transport identity §1](wilson_axial_selection_dec22.md)
**189cc7b00ae7a2da87fab418acb951b7b4b1b6a7**.
Consequently $E_{x,u}^TJ_x=J_xE_{x,u}$ and $V_{r,u}^T J=JV_{r,u}$.
Define the exact difference field
$\xi_x=\lambda-\psi_{x,u}\lambda(x)$ on the entire lattice. Then
$$
 \lambda^T JV_{r,u}\lambda
   =r^{-4}\sum_{x\ {\rm sites}}\!
       \left(2\lambda(x)^TJ_x\psi_{x,u}^\dagger Y_x\xi_x
                         +\xi_x^T JY_x\xi_x\right).                 \tag{8}
$$
The two cross terms agree because the entries are odd and $JY_x$
is skew. This is an algebraic expansion. It imposes no slow-field
assumption on the spinor.

The onsite coefficient of (6) is particularly simple:
$$
 (Y_x)_{xx}
 =\tfrac84(2-1/r)\,1
         -\tfrac12\big(16+4(1-1/r)\big)\,1=-6\,1 .                  \tag{9}
$$
The eight neighbor terms of $H_0\alpha_x H_0$ contribute the
complementary Wilson projectors on each axis with weight $1-1/r$.
All adjoint links cancel on each return hop. In particular
$[u^2] E_{x,u}=-6r^{-4}d_x^\dagger d_x$ at every field.
