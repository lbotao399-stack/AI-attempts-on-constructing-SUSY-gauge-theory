# Uniform Wilson one-block mass jet for the complete defect

Pinned main ce301a0aa5a4d3428e4f948e7f7bd04e8845f23d. This is an independent Wilson comparison only. It uses the physical initial block, the complete [Wilson defect at zero bare mass](../../joint60_20261209/wilson/full_defect_compact_block.md), and the original [interacting compact component theorem](../../stage40_connected_20261124/compact/uniform_interacting_compact_component.md). The approximation of later physical retained integration and the true mass tuning remain separate.

## Keep the original Gaussian reference and put the mass in its actual local input

The bare Wilson operator is \(D_W(m)=D_W(0)+mI\), with the exact fermionic exponential \(\exp[-\lambda^TCD_W(m)\lambda/2]\) and AP temporal signs. Use the very same \(m=0\) reference and put
\[
V_m=-m\mathcal M,\qquad \mathcal M=\sum_x \lambda_x^TC\lambda_x/2
\]
in the allowed unintegrated connected interaction. This equals the original density for every \(m\), without evaluating a different reference or treating a Pfaffian ratio as a source coefficient. The charge matrix is a signed permutation block on the twelve spin/color components. The half-factor counts at most six coefficient units at each site, at weight \(h_{\rm fine}^2\); a safe rooted bound in both the complete GOOD and separate global norms is \(C_M=12e^{1024a}h_{\rm fine}^2\). The support is one site and there is no gauge slot, displacement composition, or extra transport to this quadratic.

The exact raw defect has \(B(m)=B(0)+m B_1\), \(B_1(x)=\sum_a\gamma(F^a(x))\lambda^a(x)\): the link derivative of the scalar \(mI\), including in the point-split cubic, is zero. This uses the literal current convention and changes no spectator. Adjoin the same independent odd marks \(\zeta_x\) to the left of \(CB(m,x)\) as in the previously reviewed packet. On the mass coefficient disk \(|m|\le R\), \(R=\min(1,\epsilon_{\rm P}/(108 C_M))\), the mass input has GOOD and global budget at most \(\epsilon_{\rm P}/108\). Keep the previous mark radii \(r_\zeta\) from its equation (10): its equation (9), which already bounds the mass term for coefficient norm \(R\le1\), gives \(\epsilon_{\rm P}/54\) in each budget. Their sum is at most \(\epsilon_{\rm P}/36<\epsilon_{\rm P}/27\), and the global cap one remains valid. The \(\lambda\)-quadratic and the odd-fine/odd-external marked term are even in the full algebra. No coupling- or mass-dependent new cap is used.

The component theorem's absolutely convergent connected series is analytic in the additional scalar \(m\) on the interior of this disk, with estimates uniform on the disk from the coefficient majorants. No positivity of the complex-mass deformed physical Pfaffian is asserted. Every source, original field, full/GOOD scalar and compact rough complement remains in the convergent formal generating series with a mass-independent external reference. In particular conditional differentiation does not require division by any physical pointwise Pfaffian.

## Uniform mixed jets and first exact contact

Let \(\mathcal B_{\rm full}(m)\) denote the complete single-\(\zeta\) coefficient of the physical full conditional log, with all original sources retained. Let \(\mathcal B_{\rm GOOD}(m)\) be the corresponding original GOOD restriction. Exactly the same estimates as in the prior packet now give, for \(j\ge0\),
\[
\begin{aligned}
\|\partial_m^j \mathcal B_{\rm full}(0)\|_{\sigma/2}
 &\le j!R^{-j}\frac{\sigma}{2r_\zeta},\\
\|\partial_m^j(\mathcal B_{\rm full}-\mathcal B_{\rm GOOD})(0)\|_{\sigma/2}
 &\le j!R^{-j}\frac{4\sigma}{9r_\zeta}
      e^{-h r^2/(4\pi^2g^2)} .
\end{aligned}
\]
For example the first follows from the coefficientwise Cauchy estimate on disks tending to \(R\) and the single-mark extraction. Both hold in the declared connected full coarse/source coefficient norm, not only for a numerical bare-mass curve. The same coefficients give Lipschitz variation for \(|m|\le R/2\) with constant proportional to \(R^{-1}\) times the respective unmarked bound. The scalar mass does not alter the support-decay exponent.

At zero extra marks the first mixed derivative is exactly the original conditional insertion of \(B_1\) minus the connected insertion of \(\mathcal M\) with \(B(0)\). More explicitly on the same conditional branch (with original retained sources),
\[
\left.\partial_m\langle CB(m,x)\rangle_m\right|_{m=0}
 =\langle CB_1(x)\rangle_0
 -\bigl(\langle CB(0,x)\mathcal M\rangle_0
              -\langle CB(0,x)\rangle_0\langle\mathcal M\rangle_0\bigr).
\]
The even \(\mathcal M\) does not cross an odd source sign; the explicit \(B_1\) is required. This is mass differentiation in the original physical density, not differentiation of a calibrated continuum mass or an altered current. Both changes to the defect and mass-source contacts are retained in the exact analytic coefficient.

A one-block analytic jet supports a possible *same-history* mass-tuning argument but supplies no sign bracket, no mass-derivative lower bound in the physically normalized channel, and no next-scale interaction or radius inheritance. The estimate is valid only for the original initial physical block at couplings in the inherited interval. No grade/ledger change.
