# Uniform scalar mass slope on the full compact conditional Wilson fiber

Use the original thermal Wilson–Majorana regulator and the exact first ratio-three block. Fix every retained coarse link \(\bar U\) and impose the complete curvature and coupling hypotheses of the [actual compact-law whitening and replica theorem][law]. In particular the fine integration is over the entire compact fiber, with the normalized 81-path kernel and positive lifted Pfaffian. Write \(\delta=\sup_{\bar p}\|I-\bar U_{\bar p}\|\) in the fundamental representation. The four fine periods are the same \(N\), divisible by three. Assume \(|m|\le d/2\) with \(d=1/2592\). The constants below depend only on the already fixed kernel and admissible-domain constants. They are independent of the volume, retained holonomies, \(m\) and \(g\).

Let \(L=D_W(U,m)+Q^\dagger Q\), \(P_m(U)=\operatorname{Pf}_{\rm or}(CL)>0\), and \(S_m=I-Q L^{-1}Q^\dagger\). Use the [transported scalar projection][earlier] with the same shortest coordinate paths and the thermal signs:
\[
 M_x(U,\bar U;m)=\frac1{12}\operatorname{Re}\operatorname{tr}
    \sum_y(S_m)_{xy}\mathcal T_{\bar U}^x(y,x).
\]
Let \(\nu_{\bar U,m,g}\) be the actual conditional fine-gauge probability with weight \(P_m(U)e^{-\beta S_W(U)}K_g(\bar U\mid U)\), and \(F_{\bar U,g}(m)=\mathbb E_{\nu_{\bar U,m,g}}M_x(U,\bar U;m)\). At each fixed \(\bar U\), this is a linear gauge-invariant projection of the quadratic coefficient of the logarithm of the positive-body-normalized exact retained output. It is an actual first-block scalar condition. The original finite-time supersymmetric Ward condition is separate. [Original physical Ward prescription][ward]

We prove that for some \(C,c>0\), with fine vertex distance \(d(x,z)\) from the representative of \(x\),
\[
 \left|\operatorname{Cov}_{\nu_{\bar U,m,g}}(M_x,h_z)\right|
 \le Cg^2(\delta+g+e^{-cN})^2 e^{-c d(x,z)},\qquad
 h_z=\tfrac12\operatorname{Re}\operatorname{tr}_{12} (L^{-1})_{zz}.
 \tag{1}
\]
In particular both
\[
 \left|F_{\bar U,g}(m)-\frac m{1+m}\right|
 \le C(\delta^2+g^2+e^{-cN}),\qquad
 \left|F_{\bar U,g}'(m)-\frac1{(1+m)^2}\right|
 \le C(\delta^2+g^2+e^{-cN})
 \tag{2}
\]
hold for the **same** mass in the lifted Pfaffian and quadratic kernel. When \(\delta^2+g^2+e^{-cN}\) is sufficiently small there is a unique simple zero on \([-d/2,d/2]\) with absolute value at most \(C'(\delta^2+g^2+e^{-cN})\). In particular, for retained curvature at most \(A g\) with \(A\) fixed, \(g^2=K/\log N\) permits an \(O(g^2)\) simple zero. This result integrates the rough fine fields at each such fixed \(\bar U\).

## 1. Compact local scalar estimates in the stationary coordinates

Use the exact forest change and staircase field \(E(\bar U)\), so nonforest variables are \(U_e=E_e(\bar U)\exp(iu_e\cdot\sigma/2)\). In this gauge both \(M_x\) and \(h_z\) are invariant under the independent forest orbit variables. The staircase plaquettes are identity or the specified coarse plaquettes. Coarse path products equal the fine staircase products on the corresponding straight refinements. [Exact staircase identities (2), (4), (6)][stair]

Here are uniform scalar derivative facts used below. Write \(O_x=M_x\) or \(O_a=h_z\) with anchor \(a=z\) respectively. Then there is \(\gamma>0\) with
\[
 \|\partial_{u_e}O_a\|
 \le C e^{-\gamma d(a,e)}
 \left[\delta+e^{-\gamma N}
             +\sum_f e^{-\gamma d(a,f)}|u_f|\right].
 \tag{3}
\]
Equation (3) holds for **every** real coordinate configuration \(u\), not only principal representatives or typical fields. In addition, for \(j=0,1\) the pointwise estimate
\[
 \left|\partial_m^j\left(M_x-\frac{m}{1+m}\right)\right|
 \le C\left[\delta^2+e^{-\gamma N}
             +\sum_e e^{-\gamma d(x,e)}|u_e|^2\right]
 \tag{4}
\]
holds. Here \(d(a,e)\) can use the initial fine endpoint of a positively oriented edge.

For details, use the [uniform all-compact first-block gap][inverse] and expand \(L^{-1}=\Lambda^{-1}\sum_{n\ge0}(I-L/\Lambda)^n\) with one fixed \(\Lambda\) and a common operator norm bound \(q<1\) on the geometric-series matrix. These bounds extend to a small simultaneous complex link neighborhood and complex mass neighborhood of the stated real values. The \(n\)-th traced contribution to \(M_x\) contains the outer \(Q,Q^\dagger\) and its attached coarse path. That path has \(O(n+1)\) factors, because the matrix term from \(x\) to \(y\) vanishes outside a ball of radius \(C_0(n+1)\). The kernel and every factor in the term depend only on links in that enlarged ball. There are \(O((n+1)^4)\) possible \(y\). Take a smaller per-link complex radius so that the possible growth \(e^{C_1r(n+1)}\) of the attached path is absorbed into a common \(\tilde q<1\). The traced terms for \(h_z\) follow without the outer factors. Cauchy's formula gives a fixed \(C\tilde q^n\) bound for one or two link derivatives of these terms, including independent perturbations entering by multiplication on either side or by additive Pauli coordinates. For the additive coordinates, the real exponentials remain unitary and the imaginary displacement bound follows from Duhamel's formula uniformly in the real arguments. One additional mass derivative is bounded by Cauchy's formula in the fixed mass neighborhood. Summing the atom bounds gives a first derivative bound \(Ce^{-\gamma' d(a,e)}\). Two link derivatives give \(Ce^{-\gamma'[d(a,e)+d(a,f)]}\) after reducing \(\gamma'\), because a term seeing both links requires \(C_0(n+1)\ge\max(d(a,e),d(a,f))\ge[d(a,e)+d(a,f)]/2\). The same argument covers an additional variable in the same link factor.

For the extra small factor, root a deterministic coordinate-ordered tree gauge for the staircase \(E\) at the anchor \(a\). Apply its corresponding endpoint rotations to the retained coarse links. A fine staircase link within distance \(N/4-O(1)\) differs from identity in this gauge by at most \(C(1+d(a,e))\delta\), by the coordinate square sweep. A retained coarse link in the same region satisfies the same bound after changing the constant, by the exact staircase transport. If \(a\) is a fine site and not a coarse root, no coarse path is present for \(h_z\). Outside that region one can use the compact bound two. This deterministic gauge also conjugates the right-hand Pauli coordinates by fixed rotations, without changing their norms. Relocate the spin convention to a seam on the far side of the coordinate chart. At identity all scalar atoms have zero first variation under any one fine or coarse color angle, including at the spin seam: they are invariant under common color conjugation, which admits no nonzero invariant linear functional on \(\mathfrak{su}(2)\).

To derive (3), write each transformed deterministic staircase and retained link as an exponential of a principal Lie-algebra angle, whose norm is at most a fixed multiple of its distance from identity. Interpolate those angles and the actual \(u\) to zero. Apply the two-derivative kernel bound to the difference of the \(u_e\) derivative from its zero value at simultaneous identity. In coordinates where the deterministic exponential and the relative exponential multiply on the same edge, the mixed derivative is covered by the same Cauchy bound for the two variables of that product. The weighted sum of the staircase and retained angles costs \(C\delta+Ce^{-\gamma N}\), since the weighted polynomial ball counts are summable, and all angles outside distance \(N/4-O(1)\) are bounded. This proves (3) with a decreased exponent. For (4) use the same vanishing first variation and the second-order estimate for the scalar itself, also after one explicit mass derivative. A weighted squared sum bounds the resulting quadratic products by Cauchy–Schwarz. At simultaneous identity the mass projection is \(m/(1+m)\) with periodic time, since \(Q\) maps fine constants to nine times coarse constants and \(Q^\dagger Q\) is the identity on fine constants. The distant thermal seam alters only the exponentially small atom tail, including for the explicit mass derivative. This proves (4).

## 2. Two-replica covariance with the extra color-singlet gain

Apply the already verified [actual full compact-law theorem][law] in its fixed whitened coordinates \(u=v+gT\phi\). The finite polynomial matrix \(T\) and its inverse satisfy the stated volume-uniform weighted row and column bounds. The stationary estimate gives \(\|v\|_\infty\le C(\delta+g^2)\). The full compact replicated law has one-site exponential moments uniformly by the [simultaneous marginals][moments] and the inverse-whitening Hölder bound. The same input and the exact positive swap representation give \(\mathcal S_\kappa\le1/4\) and
\[
  \mathbb P(i\leftrightarrow j)\le \tfrac43 e^{-\kappa d(i,j)}
 \tag{5}
\]
for the replica connectivity of the complete law. In particular this is not a product good-region law. [Swap bounds (5), (9), (12)][replica]

For replicas \(\phi,\psi\), set
\[
 D_a=\delta+g^2+e^{-\gamma_1 N}
       +g\sum_j e^{-\gamma_1d(a,j)}(|\phi_j|+|\psi_j|)
\]
with a fixed smaller \(\gamma_1>0\). At an arbitrary hybrid of these replicas and on any straight replacement segment of one of its link-coordinate blocks, the individual coordinate norm is at most \(|\phi_j|+|\psi_j|\). The uniform weighted sums of \(T\) and (3) therefore give the random site variation bounds
\[
 d_i(O_a)\le Cg e^{-\gamma_1d(a,i)}D_a |\phi_i-\psi_i|.
 \tag{6}
\]
To see the two applications of the matrix bounds, first use the weighted row sum of \(T\) to bound the weighted \(|u_f|\) sum in (3) by \(C D_a\). Next use the weighted column sum to bound \(\sum_e e^{-\gamma d(a,e)}\|T_{ei}\|\) by \(C e^{-\gamma_1d(a,i)}\). The derivative can be evaluated on every such hybrid because every real Pauli exponential is defined and unitary even away from the principal domain. The swap law itself still retains the true hard compact domain. The sitewise exponential moment and Minkowski's inequality give uniform eighth moments for \(\phi_i-\psi_i\) and \(\|D_a\|_8\le C(\delta+g+e^{-\gamma_1N})\).

In the exact swap covariance inequality use (6) for \(M_x\) and \(h_z\). Apply Cauchy–Schwarz to the connectivity indicator. Apply Hölder with exponent eight to the four remaining random factors \(D_x,D_z,|\phi_i-\psi_i|,|\phi_j-\psi_j|\) in the resulting \(L^2\) norm. No independence between them and the open graph is used. Combining with (5) gives
\[
 |\operatorname{Cov}(M_x,h_z)|
 \le Cg^2(\delta+g+e^{-\gamma_1N})^2
 \sum_{i,j}e^{-\gamma_1 d(x,i)-\kappa d(i,j)/2-\gamma_1d(j,z)}.
\]
For any positive \(c<\min(\gamma_1,\kappa/2)\), extract \(e^{-c d(x,z)}\) by the triangle inequality. The remaining weighted rows and columns have uniformly finite geometric sums. This proves (1).

## 3. Complete normalized derivative and scope

The original real compact integral can be differentiated before the mass-dependent stationary change of coordinates. Its exact derivative uses \(\partial_m\log P_m=\sum_z h_z\); the original gauge density and normalized gauge kernel are mass independent. Hence
\[
 F_{\bar U,g}'(m)
  =\mathbb E_{\nu_{\bar U,m,g}}\partial_m M_x
       +\sum_z\operatorname{Cov}_{\nu_{\bar U,m,g}}(M_x,h_z).
\]
The same result follows by differentiating the normalized compact quotient before any source truncation. There are no derivatives of the stationary coordinate or whitening matrix in this formula. The compact Ruelle moment gives
\(\mathbb E|u_e|^2\le C[(\delta+g^2)^2+g^2]\) for every link. Apply this to (4) and sum (1) over \(z\) to give both estimates (2). In particular the pure connected correction is \(O(g^4)\) if \(\delta=O(g)\) and the winding error is smaller than \(g\). The two signs at the endpoints of \([-C'(\delta^2+g^2+e^{-cN}),C'(\delta^2+g^2+e^{-cN})]\), continuity and strict positive slope prove the unique-root statement. The thresholds and constants are uniform at fixed admissible retained field, including arbitrary holonomies.

The same estimate provides a local-mass response. Introduce a real mark \(s_z\) by replacing \(L\) in both the lifted weight and probe by \(L+s_zP_z\), where \(P_z\) is the full twelve-coordinate site projection. At zero mark its exact connected contribution is (1). Its explicit probe derivative is
\[
 \partial_{s_z}M_x
 =\frac1{12}\operatorname{Re}\operatorname{tr}
    \sum_y (Q L^{-1}P_z L^{-1}Q^\dagger)_{xy}
                       \mathcal T_{\bar U}^x(y,x).
\]
The all-compact resolvent decay and the local endpoint maps bound this explicit term by \(Ce^{-c d(x,z)}\) before integration. Thus the complete first-order scalar response to a local mass mark is summable in its fine position, both as an explicit change of the quadratic kernel and as a normalized measure perturbation. The sum of all such site derivatives equals the uniform mass derivative above.

The coarse field is fixed in this result. If it is also integrated, the exact total-covariance formula contains the additional covariance of the two conditional means over the retained gauge law. The argument does not bound that term on the unrestricted coarse domain, identify this scalar root with the prescribed physical Ward determinant at \(t=N/3\), or give the source-norm induction through later interacting scales. The conditional proof does not change the official B08 criterion or award points.

## Finite replay

~~~sh
OPENBLAS_NUM_THREADS=1 python3 -I -B verify_b08_conditional_slope.py
~~~

The checker uses the actual 1,944-dimensional thermal Wilson matrix and path pin from the companion verifier. It takes four prescribed noncommuting link arrays as a discrete diagnostic law at fixed retained identity links. The weights include their full lifted Pfaffians and are differentiated with a scalar mass mark on one fine site. The normalized derivative \(-0.00134915297913\) agrees with the centered finite difference \(-0.00134915298017\). Halving the common fine-link angle divides the connected mark by about \(15.95\) and \(16.02\) in two successive tests. These checks concern the exact finite quotient and the local color-singlet cancellation. The actual compact-Haar covariance and its spatial decay follow from the separate proof in Sections 1–2.

[earlier]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/b74549346ffb0ab49cb829d180e1a5911ed7796f/n1/research/stage45_20261128/b08_compact_mass_root.md
[law]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1393f147044ca7e3357b55e805cbdd4beca172c6/n1/research/stage40_followup_20261124/quartic/finite_range_whitening_and_actual_law.md
[replica]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1393f147044ca7e3357b55e805cbdd4beca172c6/n1/research/stage40_followup_20261124/quartic/replica_swap_percolation.md
[moments]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1393f147044ca7e3357b55e805cbdd4beca172c6/n1/research/stage40_followup_20261124/integration/curved_compact_marginals.md
[stair]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1393f147044ca7e3357b55e805cbdd4beca172c6/n1/research/stage35_followup_20261124/compact/staircase_reconstruction.md
[inverse]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1393f147044ca7e3357b55e805cbdd4beca172c6/n1/research/stage40_followup_20261124/compact/global_compact_inverse_logarithm.md
[ward]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1393f147044ca7e3357b55e805cbdd4beca172c6/n1/research/stage41_physical_20261125/mass/physical_ward_reflection_and_spectrum.md
