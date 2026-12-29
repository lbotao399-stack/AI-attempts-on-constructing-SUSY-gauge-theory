# One, three and seven ordinary auxiliary fields

Here is an off-shell lift of the [extended table](extended_classical.md) in its actual component units. For a vector multiplet with one or two four-spinors it uses all its supercharges. For four four-spinors it gives the nine-dimensional choice in [Ghost planes](extended_planes.md), and separately an ordinary four-dimensional $\mathcal N=1$ choice on the same fields. These last two choices cannot be nested. [A constrained source](extended_wick.md) instead keeps the full sixteen-component ghost at the cost of an auxiliary of positive ghost number.

## 1. Matrices in the physical basis

Use the canonical $\Psi^a$, the ten $\sigma_A$ and $T,V,M$ of [Clifford (1)–(4)](extended_clifford.md). On a vector truncation keep the indicated spinor rows and the surviving vector components, and take the corresponding principal block of $M$. Write $N$ for the matrix multiplying the ordinary auxiliaries. The required identities are
$$
          T_A N=0,\qquad N N^T=M,\qquad
                       N^T\sigma_A N=-V_A I_r.                     \tag{1}
$$
Here $r$ is the number of real adjoint auxiliaries. Use the following prescriptions, all with independent commuting components on the specified ghost spaces.

1. **One spinor.** For $z=\zeta$ take $N=\Gamma\zeta$. The first and third equations use anticommutation of $\Gamma$ with the spacetime gammas and commutation with $C$. The middle one is the one-column reduction in Clifford section 2.
2. **Two spinors.** Keep $\Psi^0,\Psi^1$ and $X^{01},X^{23}$ with all four spacetime components. For $A_i=i\sigma_i^{\rm Pauli}$ and $J_i=A_i\otimes P_+-A_i^T\otimes P_-$ take $N_i=i J_i z$, $1\le i\le3$. These $J_i$ obey $J_i J_j+J_j J_i=-2\delta_{ij}$ and $J_i^T\sigma_A+\sigma_A J_i=0$ on all six directions. In fact on four directions the chiral blocks pair dually, and on the two internal directions use $A^T\epsilon+\epsilon A=0$ for a traceless two by two matrix. This proves the first and last equations of (1). For $V\ne0$ the four vectors $z,J_i z$ give a basis of the image of $\widetilde\sigma(V)$ by the projector argument of [Ghost planes section 2](extended_planes.md#2-a-frame-and-an-explicit-solution) in dimension eight. The projector has trace four. This proves the middle equation, also at the remaining points by polynomiality.
3. **Four spinors, nine ghost components.** Use $N_i=i w_i$ in [Ghost planes (5)](extended_planes.md) and retain every field. All three equations follow there. To implement it in the original algebra, put $S=\sigma_4$, $D=S^{-1} i\sigma_3$. Then $D$ is diagonal with entries $(-1,1,1,-1)$ per spinor. Use the $+1$ eigenspace and the line of $y=(1,0,0,-1)$ in the first $-1$ spinor. For the seven perpendicular vectors $w$ in the negative half take $(1,0,0,-1)$ on the other three spinors and $i(1,0,0,1)$ on all four. All eight have squared $S$-length two. For transverse vector coordinates take $i$ times spacetime axes one and two, and $e_I-*e_I$, $i(e_I+*e_I)$ for the first three internal axes. For these eight $t$ form $C_t=S^{-1}\sigma(t)$. The column associated with $w$ on $z=x+a y$, $Dx=x$, is
$$
                N_w(z)=i\left(\tfrac12\sum_t
                       C_t w\,(C_t y)^T S x +a w\right).            \tag{2}
$$
   Indeed the map $C_t y\mapsto C_t w$ is precisely the right multiplication on the first half in (5) in the correspondingly normalized basis. This formula uses neither a selected root of a ghost norm nor a rank test.
4. **Four spinors, the ordinary four ghosts.** Put $z=(\zeta,0,0,0)$. Take one column $\Gamma\zeta$ on the gluino. On each other spinor take two columns $i\zeta,\Gamma\zeta$, each supported on that spinor alone. Their contribution to $NN^T$ is $-2(\zeta_+\zeta_-^T+\zeta_-\zeta_+^T)$ in that block. Every possible internal cross term in (1) is a multiple of $\zeta^T C P_\pm\zeta=0$. On each spacetime axis the two columns have equal quadratic form $-V_\mu$ and mutual form zero. These are real Gaussian coordinates for the three complex chiral auxiliaries and the single vector auxiliary of [Off shell](off_shell.md), in the canonical units of the extended theory.

**Incompatibility.** With all four spinors and all six scalars retained, no linear space satisfying the first two equations of (1) can strictly contain the four ghosts of item 4. To prove it, use the same first two forms as in item 3. The space in item 4 splits into the two planes of opposite $D$ eigenvalue in the first spinor. Each carries a nondegenerate bilinear form for $S$. Choose a unit in its positive half as $z_0$ and a unit of its negative half as $y_0$. Here the null line determined by $V(z_0)$ indeed gives the first-half kernel, by the frame formulas. With $A,Y$ of Ghost planes section 3, we have $\dim A\ge2$, $\dim Y\ge2$ and $1\in Y$. That proof from (6)–(7), which only needs the chosen non-pure point, forces $\dim Y=2$ and $\dim A\le2$. Hence $\dim L=4$. This also explains why item 2 uses a **field truncation**. Keeping the complementary adjoint hypermultiplet and turning on the second ghost on the full action would violate this bound.

## 2. Classical action and square

Add $r$ real auxiliary fields $H_i$ per adjoint color with exponent $-\int H^T H/2$. Their Grassmann parity and ghost number are both zero. Let $E=\sigma^A D_A\Psi$ in the notation of [Classical (5)](extended_classical.md). Replace only two rows of the spin law by
$$
       Q'\Psi=Q\Psi+N H,\qquad Q'H=N^T E .                           \tag{3}
$$
Use the gauge and translation actions on $H$ in the same adjoint module, either ordinary with (6) there or covariant with (9). Keep $s z=0$. All spin matrices commute with the color actions. With the positive exponent, the extra fermion variation is $H^T N^T E$ and the extra boson variation is its negative. The gauge and translation invariance statements are unchanged.

In the spin square on $B_A$ the extra term is $T_A N H=0$. On $\Psi$ the correction to (5) of Classical is $NN^T E=M E$, exactly canceling the equation term. On $H$ compute
$$
      (Q')^2 H=N^T Q E+N^T\sigma^A N D_A H=-V^A D_A H.              \tag{4}
$$
For the first term use the spin variation of the left derivative of the invariant action. In the graded anticommutator with that derivative only the variation $Q B_A=T_A\Psi$ differentiates, giving $Q E=\sum_A T_A^T\delta S_0/\delta B_A$. This argument with arbitrary smeared variations includes the cubic term and the gauge connection in the derivative. Contracting with $N^T$ kills it. The second term in (4) uses constant ghosts. The section 1 formulas already include mixed pairs.

The gauge rotation and translation cancellation of Classical sections 3–4 now gives $s'^2=0$ on **all** generators. The $c$ row in the covariant representative receives no extra square because it uses only $T_\mu\Psi$. Thus
$$
           S_0-\tfrac12\int H^T H+
                         \sum_i(-1)^{p_i}q_i^* s' q^i
$$
satisfies the classical master equation with only first powers of the antifields taken collectively. The $H^*$ term is included. Integrating at $H^*=0$ produces $+\theta^T M\theta/2$ in the exponent from the term $-\theta^T NH$, where $\theta=\Psi^*$. In particular a missing $i$ in the second or third prescription in section 1 would give the opposite equation contact. This calculation is local in the classical action, or an ordinary finite Gaussian calculation on a finite list of coordinates.

## 3. Weighted identity at every compact cutoff

Use the original density and all rows of [Extended lattice (1)–(4)](extended_lattice.md). Use the same independent auxiliary spinors $\chi$, the same coupling constants, scalar controls and ghost domains as there, with one of the restrictions of section 1. At each site use independent normalized real Gaussians $H$ of covariance $I_r$ with periodic continuation. For the actual left derivative take
$$
             E_x=\partial^L_{\Psi_x} S_{\rm spin},
             \qquad \partial^L_{\Psi_x}\rho=E_x\rho .
$$
It includes the independent spinor, Yukawa, superpotential, and any prescribed filter contributions, and $2CD\Psi$ in the kinetic term for the canonical spinors. Neither the collar nor an odd integral is inverted. Use (3) on the lattice and
$s'H=[c,H]+N^TE+\tau^\mu\nabla_\mu^c H$. Here $N^T$ carries the spin lift, making $N^T E$ periodic. Keep the original gauge, spin-profile and translation rows, including their antifields. In particular the column space of $N$ does not depend on other sites.

Let $\Omega'$ denote the density with the normalized Gaussian exponential, the old density and the new linear antifield exponential. The BV divergence uses flat reference on the added coordinates. For $\pi_*$ integrating $H$ with normalized flat reference at $H^*=0$ one has
$$
    \pi_*\Omega'=\rho e^{H_1+\theta^T M\theta/2},\qquad
    \pi_*\Delta'\Omega'=\Delta\big(\rho e^{H_1+\theta^T M\theta/2}\big).
                                                                    \tag{5}
$$
Here $H_1$ is the old linear function, distinguished from the auxiliary components. This is [Off shell (3)](off_shell.md) with (1) and the enlarged ghost law. The first equality is the actual Gaussian integral. In the second every extra derivative in $\Delta'$ integrates to zero term by term. Old derivatives, including the ghost derivative, act on the resulting expressions. This also applies with any marked polynomial before taking the divergence, using mean $-N^T\theta$ and covariance $I_r$ at fixed old variables.

Thus (5) returns the entire master defect of Extended lattice with its $c^*$ term and its profile term $B_2$. The extra variation of $\rho$ by $NH$ cancels the extra variation of the Gaussian by $N^T E$ before pushing. A local translation need not preserve the Gaussian. At $\tau=0$ after taking the square, the new fermion term in the square is $M E$ and the link term has no change. The compact square can therefore still have the nonzero terms in (7) of Extended lattice. Classical off-shell closure does not remove that breaking.

[Implementation](extended_auxiliary.py) and [checks](check_extended_auxiliary.py) verify (1) for all pairs of input ghosts. [Constrained auxiliary](extended_wick.md) replaces the fixed Gaussian columns by one singular Wick functional on the full ghost space.
