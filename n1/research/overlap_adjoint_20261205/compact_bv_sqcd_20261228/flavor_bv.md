# A finite quantum BV action for the full chiral flavor algebra

The nonabelian transformations of [Axial Ward (2)](axial_ward.md#1-one-generator-and-its-localization) close on the **summed** physical columns. They have an open algebra on the doubled coordinates. We give a local quadratic antifield that closes the exact quantum equation on those coordinates, with its complete Jacobian. This construction uses the interacting density, before eliminating any algebraic or null modes.

## 1. Rigid ghosts and the open square

Use [BV (1)–(3)](bv.md#1-conventions-density-and-gauge-sector) for the integration conventions, gauge ghosts and gauge antifields. Add odd constant ghosts of ghost number one in a compact flavor algebra preserving [Axial Ward (1)](axial_ward.md#1-one-generator-and-its-localization). Include an R direction if desired, using its actual infinitesimal generator. Let $v$ be the real skew part of the positive quark generator and $a$ its imaginary symmetric part, now both matrices with odd coefficients. Let $r$ be the odd scalar such that $i r$ generates the positive gluino phase. Take
$$
        s v=v^2+a^2,\qquad s a=va+av,\qquad s r=0 .                          \tag{1}
$$
The same ghost coefficients are used in all representations. Equation (1) is the matrix expression of $s c_F=c_F^2$ in the chosen Lie algebra. Indeed transposition of a product of odd matrices reverses order with a minus, so the skew and symmetric parts are as shown. The character $i r$ annihilates commutators. Use the compact Lie algebra coordinates for the ghost volume, even if a representation has kernel.

On the gluino set $(v_\lambda,a_\lambda)=(0,i r I)$, and on the quark $(v_\psi,a_\psi)=(v,a)$. Suppressing the block label define
$$
       T=\begin{pmatrix}\Gamma(1-D)&\Gamma\\ \Gamma D&0\end{pmatrix},
       \quad J=\binom I{-I},\quad
       s_F\Psi=(v+aT)\Psi,\qquad s_F\phi=(v+a+i r I)\phi .                    \tag{2}
$$
Use $v-a-i r I$ on $\bar\phi$ in the real basis. $s_F$ fixes the links and the gauge ghosts. The full field variation is $s=s_g+s_F$. Its square is zero on all ghosts, scalars, links and summed spin coordinates. Gauge cross terms vanish by equivariance. On a doubled block the remaining square is
$$
 \begin{aligned}
       s^2\Psi
        &=a^2(1-T^2)\Psi
          =-J a^2(1-D^\dagger)(D\eta+X_\eta),\\
          J^T\partial_\Psi^L\rho&=C(D\eta+X_\eta)\rho .
 \end{aligned}                                                               \tag{3}
$$
The first equality is $s(v+aT)-(v+aT)^2$ at fixed links since $v,a$ commute with the spin and gauge operators. Multiply $T$ out and use $D+D^\dagger=2D^\dagger D=2D D^\dagger$. The second line uses the opposite sign of the independent $X$ Gaussian. The derivatives of all the Yukawa and Hessian terms cancel in this **difference**, as they depend only on $L$. This identity also holds in every gauge and scalar sector with vanishing fermion vacuum.

The factor $a^2$ can be nonzero, even on a simple traceless flavor algebra. For two identical copies of a real color one may take the symmetric generators $i\sigma_1,i\sigma_3$ with independent odd coefficients. Their commutator is a nonzero real skew matrix. At trivial links $1-D^\dagger$ is invertible with the four even AP cuts. Thus the unsummed $X$ coefficient in (3) is genuinely present. A linear lift of the field table alone would fail the master equation here.

## 2. Exact weighted result

Write $\theta_\Psi$ for the even antifields of a doubled block, with the same row order as the fields. Put
$$
 \begin{aligned}
    M_F&=J a^2(1-D^\dagger)C^{-1}J^T,\\
    H_1&=\sum_i(-1)^{p_i}q_i^*s q^i,\qquad
    H_2=\tfrac12\sum_{\Psi}\theta_\Psi^T M_F\theta_\Psi,\qquad
    H=H_1+H_2 .
 \end{aligned}                                                               \tag{4}
$$
Here $H_1$ includes the gauge transformations and both ghost sectors with their antifields. Use each block's own $a,D$. $M_F$ is symmetric. In fact $a^2$ is skew under transpose, $[(1-D^\dagger)C^{-1}]^T=-(1-D^\dagger)C^{-1}$ by $D^T C=CD$ and $\Gamma^TC=C\Gamma$, and these factors commute. Its entries have exponentially local coefficient kernels by the overlap gap.

**Theorem.** With the original physical density,
$$
       e^{-H}\Delta(\rho e^H)
             =-\rho\sum_\eta\operatorname{Tr}\big(a_\eta\Gamma(1-D_\eta)\big).
                                                                            \tag{5}
$$
In particular every compact subalgebra passing [the cancellation test](winding.md#1-the-criterion) on each generator has a finite **quantum master equation with zero right hand side**. This refers to gauge and chiral flavor ghosts alone. Supersymmetry and translations have their own defect.

**Proof.** The scalar term is the Jacobian of [Axial Ward](axial_ward.md), since the field action preserves $\rho$, the compact ghost divergence is zero and $s_F$ has no link derivative. The entire term linear in antifields vanishes by (3), as the spinor portion before the overall minus is
$$
                 \rho s^2\Psi+M_F\partial_\Psi^L\rho=0.
$$
The new $H_2$ has zero divergence and zero self bracket. Although it depends on links, it has no link antifield, and its coefficients are independent of spinor coordinates and ghost antifields.

It remains to check $(H_1,H_2)=0$. Gauge terms cancel by covariance of $D^\dagger$ and both endpoint transformations, with gauge ghosts in their own unimodular algebra. On the flavor part write $M=v+aT$ for the field action on that block. The cotangent action is $(H_1,\theta_\Psi)=-M^T\theta_\Psi$ in these slots. Hence the assertion is
$$
                         s_F M_F=M M_F+M_F M^T .                              \tag{6}
$$
For $v$ this is $s_F(a^2)=va^2-a^2 v$ from (1). For the axial terms use $T J=-J\Gamma D$. They sum to zero since
$$
 \begin{aligned}
   \Gamma D(1-D^\dagger)C^{-1}
               +(1-D^\dagger)C^{-1}(\Gamma D)^T
       &=\big[\Gamma(D-D^\dagger D)+(D-D^\dagger D)\Gamma\big] C^{-1}=0 .
 \end{aligned}
$$
The last equality uses $D-D^\dagger D=(D-D^\dagger)/2$ and chirality. No other field row depends on these doubled fermions. This proves (6), hence (5) by the second-order product formula of BV. The trace term is a closed Lie algebra character on each gauge background. For example the trace of $(va+av)\Gamma(1-D)$ is zero by graded cyclicity, and the link dependence is gauge invariant. This also checks consistency of the anomalous equation.

## 3. Effect of the quadratic term on sources

A differentiated insertion depending only on $L$ is killed by $J^T\partial_\Psi$. Its closure relation therefore has no difference-coordinate contact. For two independent sources of the original and algebraic spinors the relevant Hessian acts on their **difference**, and its sign is opposite on a mixed pair and an equal-column pair, directly from $J,J^T$. In particular a calculation restricted to the ordinary action of the flavor group on $L$ cannot recover these unsummed contacts.

One may instead push the full identity (5) down along $X^*=0$ by Berezin integration over $X$ as in [Sources](sources.md). Every $\partial_X$ term integrates to zero and the other terms commute with this integration with the indicated orientation. On the right the trace is independent of $X$. The induced exponentiated source equation thus holds without an expansion of $\log Z$ or inversion of an auxiliary Hessian, even at a singular algebraic block. On any nonzero divided body one can extract connected products subsequently. The order of these operations matters for multiple marked variations.
