# B08.5: a spectrally tapered native guard removes only genuinely subphysical right poles

December 5, 2026. Let \(D\) be the actual normalized massless AP adjoint overlap, \(D+D^\dagger=2D^\dagger D\), at the physical original terminal \(b\asymp N\). Use the literal rooted cell average \(Q\), \(QQ^\dagger=I\), \(P=Q^\dagger Q\), \(F=I-P\), original pivot \(A=D+\alpha P\), and \(\alpha,\eta\asymp b^{-1}\). The original gauge weight and body \(p_A\) remain unchanged. This is an alternative diagnostic to the prior whole-cell guard, which saturates to full \(F\) on typical histories and exhibits a native order-one removal effect on engineered actual fields. It proves a true all-field comparison gap and sharper residual criterion, not the missing ambient coefficient bound.

## A charge-compatible, frequency-selective comparison with genuine gap

For \(0<\kappa\le1\) set \(s=\kappa/b\) and use the actual positive filter and contact
\[
 L_s=s^2(D^\dagger D+s^2 I)^{-1},\qquad B_\kappa=F L_s^2 F,\qquad
 A_\kappa=A+\eta B_\kappa,\qquad T_\kappa=A_\kappa^{-1}.
\]
Here \(0\preceq B_\kappa\preceq I,\ QB_\kappa=0\), and the original charge/chirality compatibility is retained because \(|D|\) and \(F\) each commute with \(\Gamma,\mathcal J\). No commutation of \(F\) with \(L_s\) is used. The elementary scalar bound \(x^2/(x^2+s^2)\le x/(2s)\) gives the true geometry-free mixed estimate
\[
 \|u\|\le(2s)^{-1}\|Du\|+\|Pu\|+\|L_sF u\|.
\]
If \(g=A_\kappa u\) then
\[
 \alpha\|Pu\|^2+\eta\|L_sFu\|^2\le\|g\|\|u\|,\qquad
 \|Du\|\le\|g\|+\alpha\|Pu\|+\eta\|L_sFu\|.
\]
Substitute into the mixed inequality and absorb the square root. This proves the unconditional singular gap
\[
 \|T_\kappa\|\le C b\kappa^{-2}
\]
on the actual admitted histories even when original \(A\) is singular. For fixed \(\kappa\) independent of volume, this is a \(c_\kappa/b\) gap without any positivity probability or whole-cell good condition.

The locality is also native, not a pointwise freezer. For the self-adjoint Hermitian dilation \(\mathcal D=\bigl(\begin{smallmatrix}0&D\\D^\dagger&0\end{smallmatrix}\bigr)\), the relevant block of the exact filter is the difference of the resolvents at \(\pm is\) times \(s/(2i)\). With a real one-Lipschitz lattice position weight \(e^{a\ell}\), conjugation changes \(\mathcal D\) by \(O(a)\) (the true overlap has a uniform admitted-field exponential kernel), so for \(a\lesssim s\) the weighted resolvents have norm \(O(1/s)\) and the filter difference has norm \(O(a/s)\). The actual cell projection \(P\) changes by \(O(ab e^{Cab})\). Combining the two differences for the actual \(B_\kappa\) gives \(\|e^{a\ell} A_\kappa e^{-a\ell}-A_\kappa\|\le C a/\kappa\), for \(a\lesssim\kappa/b\). At \(a=c\kappa^3/b\) with fixed sufficiently small \(c\), the inverse Neumann estimate proves weighted norm \(O(b\kappa^{-2})\). Thus the diagnostic range is \(O(b\kappa^{-3})\). Letting \(\kappa\to0\) can destroy genuine physical locality in a terminal torus of side comparable to \(b\); no such locality is inferred from this comparison.

## The exact same-source hard remainder now cuts below the physical terminal scale

Fix a literal coarse row \(\nu\) on an original regular coarse conditional history, \(x=T_\kappa Q^\dagger\nu\), and \(v=B_\kappa x\). Stable energy gives \(\eta\|L_s F x\|\le C\|\nu\|\). The original exact right reentry is
\[
 d_\nu^\kappa=\alpha Q(A^{-1}-T_\kappa)Q^\dagger\nu
             =\alpha\eta Q A^{-1} F L_s^2 F x .
\]
For \(h>0\), split **between the two filters** with \(J_h=\mathbf1_{[0,h/b)}(|D|)\), \(H_h=I-J_h\). The earlier sharp \(Q A^{-1}D\) contraction gives \(\|Q A^{-1}H_h\|\le b/h\), and the original compressed contact contraction gives \(\|\alpha Q A^{-1}P\|\le1\). Thus
\[
 \alpha\|Q A^{-1}F H_h\|\le 1+C/h .
\]
The hard part in the exact original reentry is at most
\[
 C(1+1/h)\frac{\kappa^2}{\kappa^2+h^2}\,\|\nu\|,
\]
because \(H_h L_s\) costs the displayed small scalar and the other \(L_s F x\) is paid by exact stabilized energy. In particular at \(h=\sqrt\kappa\) the hard part is \(O(\sqrt\kappa)\), although the remaining singular cutoff \(h/b\) lies **below** the physical terminal scale \(1/b\). The full-\(F\) diagnostic comparison previously needed to leave modes up to \(\xi\gg 1/b\) in the unresolved inverse.

The entire unresolved right vector is now
\[
 r_{\kappa,h}=F L_s^2 J_h F T_\kappa Q^\dagger\nu .
\]
It is supported in \(F\operatorname{ran}J_h\), not asserted to lie in \(\operatorname{ran}J_h\) after the final \(F\); this order matters. For the actual original conditional \(p_A\)-weighted body, use the usual rank-at-most-four positive chiral/charge orbit detector of this exact vector with normalization \(C b^2\|\nu\|^2\) in its outer product, zero on original zero-body sectors for this normalized observable. Its first ratio coefficient \(h_{\kappa,h}^{\mathrm{raw}}\) is the true conditional expectation of \(\operatorname{Re}\langle r_{\kappa,h},A^{-1}r_{\kappa,h}\rangle/(2C b^2\|\nu\|^2)\). Then
\[
 \frac{\big(\mathbb E_A\|d_\nu^\kappa\|^2\big)^{1/2}}{\|\nu\|}
 \le C(1+1/h)\frac{\kappa^2}{\kappa^2+h^2}
       +C\sqrt{h_{\kappa,h}^{\mathrm{raw}}/b}.
\]
The exact squared relation to the residual uses
\(\alpha\eta^2\operatorname{Re}\langle r,A^{-1}r\rangle
=\|\alpha\eta Q A^{-1}r\|^2+\alpha\eta^2\|r-\alpha P A^{-1}r\|^2\).
For \(h=\sqrt\kappa\), the second term is \(O(\alpha)\|\nu\|^2\) because both full compressed actions contract, the hard estimate is bounded, and \(\eta\|r\|\le C\|\nu\|\). Thus the coefficient has deterministic size \(O(b)\) and an actual \(o(b)\) bound in a vanishing-\(\kappa\) regime is not proved. No change of measure, positive bare mass, or stronger locality is used to hide that point.

## This alternative avoids the proven native fixed-defect failure mechanism

On any actual field with \(\min\sigma(|D|)\ge c/b\) and original \(\|A^{-1}\|\le Cb\), \(\|B_\kappa\|\le C'\kappa^4\). For sufficiently small \(\kappa\) depending on the original comparator constants, direct resolvent comparison gives \(\|T_\kappa\|\le2Cb\) there and
\[
 \|\alpha Q(A^{-1}-T_\kappa)Q^\dagger\|\le C''\kappa^4 .
\]
This applies in particular to the prior native, fixed nonflat boundary-defect witnesses: their preserved gap for the fine \(D\) itself follows by the exact same localized Neumann argument used there for \(D+\alpha P\), with the free AP inverse column estimate before any contact. In those fields the saturated full-\(F\) comparison had a signed \(O(1)\) kinetic difference on the cosine-symmetric AP coarse row. A sharp nonlocal head \(F\mathbf1_{[0,\kappa/b)}(|D|)F\) would vanish exactly on this comparably gapped class when \(\kappa<c\), but lacks the weighted locality of the displayed rational filter.

No probability of this comparatively gapped class is claimed. Future use in a physical local continuum construction must track locality for \(\kappa\) fixed or justify an appropriate double limit, and must bound the true residual coefficient at the subphysical scale. No B08.5 or score criterion is closed.
