# The finite-ball projection in a complete collective variation

Use the old and finite-ball collective vectors of [§11](https://github.com/lbotao399-stack/Quantum-BPS-Ring/blob/86eeab26c07b5b144f67d4e5b7ebda3ff67b3b55/nonperturbative-lift/research/11-green-response.md) and [§12](https://github.com/lbotao399-stack/Quantum-BPS-Ring/blob/86eeab26c07b5b144f67d4e5b7ebda3ff67b3b55/nonperturbative-lift/research/12-finite-cutoff.md). This calculation separates two operations. First vary the vector with the family and the insertion held fixed. A change of the family itself would be a separate derivative. Use the section with the Berezinian-one odd shear, before a homogeneous section change.

## 1. The net transfer at each size and center

Set $\Delta=Q_L-Q_{\rm old}$ for the correction produced by the $\eta^{\dot 2}$ shear alone. In these coordinates the correction is tangent to the orientation and odd variables. Indeed position uses $\xi$ and the external fermions, size uses $\eta^{\dot 1}$, and the potential velocities use the external fermions. These are unchanged by the shear, which fixes those variables. The curvature parameter is held fixed. The external odd velocities vanish. The two divergence changes of §12 are
\[
    i b_H P_L(n^1-in^2)\eta^{\dot1},\qquad
   -i b_H P_L(n^1-in^2)\eta^{\dot1}.
\]
Here $P_L$ can depend on $\rho$. There is no $\partial_\rho P_L$ term in this divergence because the *difference* has zero size velocity. This argument concerns the completed vector, including its odd correction.

For a smooth scalar insertion $F$ and even test $W$ put $\mathcal I=\int dU\,d^2\xi\,d^2\eta$ with normalized Haar measure. External odd parameters are coefficients. At every fixed center and size,
\[
                \mathcal I[W(-\Delta F)]
                          =\mathcal I[(\Delta W)F].               \tag{1}
\]
Indeed the integral of the divergence of $\Delta$ with insertion $WF$ vanishes on the compact orientation group and by Berezin integration. The product rule gives the stated sign. Consequently there is no transfer in the full normal insertion with $W=1$, on any finite cylinder, including at the coefficient $b_H^2 e_1e_2$. There is no size or spatial face in this **difference**. Both faces remain in the original Ward calculation. Applied at fixed profile to $F=\Phi(M_1)$, (1) fixes the sum of all nonconnection transfer terms to the negative of the connection transfer in the same Haar-integrated test. It holds also for [the one-$b$ representative](partner.md). For a weight that varies with the orientation or the odd variables the term on the right is necessary.

## 2. A number in the specified colour chart

The sign and finite cutoff dependence of a compensator can be determined without assigning a fixed orientation the value of a Haar average. Split the normal field variation in the colour convention of [§13](https://github.com/lbotao399-stack/Quantum-BPS-Ring/blob/86eeab26c07b5b144f67d4e5b7ebda3ff67b3b55/nonperturbative-lift/research/13-connection-matching.md) into the gauge variation with connection part $-D\chi$ and its remainder, as in [normal.md (1)](normal.md). Use the **original** $M_1$. The sum of the two elementary gauge slots $[\chi,c]$ and $\operatorname{ad}^*_\chi b$ cancels $-D\chi$ on the invariant insertion pointwise. This statement requires neither (1) above nor a change of integration variables.

Write $v=L^2/(L^2+\rho^2)$, let $B_v(a,b)=\int_0^v t^{a-1}(1-t)^{b-1}dt$, and strip the common loop factor. In the same component and angular test as §13 the elementary gauge slots together give
\[
       \frac{\pi^2P_L}{\rho^4}
         \frac{16}{9}\big(463 B_v(5,7)-51 B_v(6,6)\big).          \tag{2}
\]
To see this, negate just the projected term of the connection angular average. With $s=|y|^2$ and position measure $\pi^2s\,ds$ the two dimensionless integrands are $x^4/(1+x)^{12}$ and $x^5/(1+x)^{12}$ at $x=s/\rho^2$. The substitution $t=x/(1+x)$ gives (2). No limit in $\rho$ was taken.

The factor multiplying $\pi^2P_L/\rho^4$ tends to $3364/10395$ with error $O((1-v)^6)$. At fixed $\rho>0$, (2) therefore equals
\[
       \frac{\pi^2g^2}{\rho^2}
       \left(\frac{841}{41580}\log(L^2/\rho^2)
                    -\frac{841}{17820}+o(1)\right).
\]
Adding this piece to the **full connection** result of §13 leaves
$-724901/27941760$ in units $\pi^2g^2/\rho^2$, including the finite part. The remaining elementary slots in this decomposition must now be evaluated after subtracting the two gauge slots. This procedure avoids counting the compensator twice.

Equation (2) is a chartwise gauge contribution. At fixed body colour the rest of the transfer need not vanish. Equation (1) concerns the sum over orientations and odd coordinates, and does not identify a fixed-colour answer with that average. Neither argument evaluates the unprojected physical two-fermion response. The limit at fixed size also gives no uniform estimate when integrating over sizes comparable to $L$. These distinctions matter for using the finite part in the common subtraction.
