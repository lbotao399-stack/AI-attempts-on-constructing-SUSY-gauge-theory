# The total Wilson plaquette action does not determine either mass mark

This is an algebraic obstruction to deriving a connected mass bound from the total plaquette susceptibility alone by a pointwise comparison. It uses two genuine SU(2) Wilson fields and the genuine first-block Majorana pin. The two-point mixing law in the last paragraph is a diagnostic law. It is separate from the physical compact Haar law.

Use the thermal fine lattice with periods \((9,3,3,3)\), where the last direction is time, and the exact ratio-three fermion block \(Q\) with increasing-coordinate forest paths. Fix the retained gauge field \(B=I\) in the scalar probe. Let \(L_0=D_W(U,0)+P\), \(P=Q^\dagger Q\), and \(L_m=mI+L_0\).

In each of the following two fields exactly one fine link is \(\exp(i\theta\sigma_3/2)\) with \(0<\theta<\pi\). All other links are identity.

* In \(U_A\) the link is the direction-zero edge based at \((0,1,0,0)\), internal to the first cell at \(x=0\) and absent from its forest.
* In \(U_B\) it is the direction-zero edge based at \((5,0,0,0)\), between the other two cells and absent from every cell forest.

Each edge affects six plaquette occurrences, each with the same fundamental trace \(2\cos(\theta/2)\). Thus the total Wilson action is exactly the same in the two fields. The complete forest is identity, so \(Q\) and \(P\) are the same in both. In particular \(P_{xy}=\mathbf1_{12}/81\) for two sites in one cell, and zero across distinct cells.

The trace of \(D_W(U,0)\) is constant. The trace of \(D_W(U,0)^2\) is also constant, because every closed two-edge path is a backtrack and its two Wilson spin projectors are complementary. The diagonal and crossed diagonal terms have no link dependence. For a modified internal edge, the trace of \(D_WP\) changes by
\[
 -\frac{4}{81}\big(\operatorname{tr}_{\rm ad}\operatorname{Ad}U_e-3\big)
             =\frac8{81}(1-\cos\theta).
 \tag{1}
\]
For the remote intercell edge it does not change, since \(P\) has no entries across that edge. Therefore, with \(\Delta\) denoting the value on \(U_A\) minus its value on \(U_B\),
\[
 \Delta\operatorname{Tr}(L_0)=0,\qquad
 \Delta\operatorname{Tr}(L_0^2)=\frac{16}{81}(1-\cos\theta).
\]

Let \(H_m(U)=\tfrac12\operatorname{Re}\operatorname{Tr}L_m^{-1}\), and \(M_x(U,I;m)\) be the actual projected quadratic scalar of the [compact conditional root][root]. In the large-positive-mass Laurent expansion the last identity gives
\[
 \Delta H_m=\frac{8(1-\cos\theta)}{81m^3}+O(m^{-4}).
\]
For the probe at \(x=0\), the first gauge-dependent term of \(I-Q L_m^{-1}Q^\dagger\) is \(m^{-2} Q L_0 Q^\dagger\). Its anchored row changes only for \(U_A\), because neither endpoint of the remote \(U_B\) edge can enter the leftmost \(Q\) at \(x\). The \(U_A\) change is exactly the internal trace in (1), divided by twelve, with no effect from a coarse path. Hence
\[
 \Delta M_x=\frac{8(1-\cos\theta)}{972m^2}+O(m^{-3}).
\]
Both differences are real parts of rational functions in \(m\) and are nonsingular on the physical first-block mass interval. The nonzero Laurent coefficients prove that they are nonzero outside a finite exceptional set in that interval.

Consequently the equal-weight auxiliary mixture of these two fields has \(\operatorname{Var}(S_W)=0\) but \(\operatorname{Cov}(M_x,H_m)=\tfrac14\Delta M_x\Delta H_m\ne0\) at a generic admitted mass. A bound depending only on the variance of the total Wilson action cannot follow merely from algebraic determinacy of the two marks by that action. The result leaves open the needed connected estimate under the actual unconditioned compact weighted sea law. Spatially resolved curvature correlations or additional measure information can in principle distinguish these two configurations.

The same conclusion holds if the auxiliary initial two-point law is followed by sampling all \(B\) with the exact normalized 81-path kernel. For nonempty shortest coordinate paths the conditional expectation of transport tends to zero as \(g\to\infty\), by [the adjoint attenuation formula][calibration]. For the large-\(m\) coefficient of the conditional probe difference only its diagonal term survives in this limit, giving the nonzero coefficient calculated above. This coefficient is real analytic for \(g>0\), since the original finite compact integrals of a matrix coefficient and its strictly positive Haar denominator are real analytic even at a zero path average. It can vanish only at isolated \(g\)'s. Thus at generic fixed small \(g>0\) the exact \(B\)-averaged probe difference is a nonzero rational function of \(m\), and \(\Delta H_m\) is unchanged. The combined diagnostic law still has exactly zero total fine-action variance and generically nonzero connected mass mark.

## Finite replay

~~~sh
OPENBLAS_NUM_THREADS=1 python3 -I -B verify_b08_susceptibility_obstruction.py
~~~

The program computes the actual antiperiodic Wilson matrix and first-block pin on \((9,3,3,3)\), using two exact rank-twenty-four inverse updates. At \(m=-1/7000\), \(\theta=0.18\), the differences with retained \(B=I\) are \(-2.1438971\cdot10^{-5}\) for the probe and \(-5.698366293\cdot10^{-5}\) for the sea mark. With the actual normalized conditional transport at \(g=0.15\), the probe difference is \(-2.111133304\cdot10^{-5}\). The large-\(m\) test checks the displayed leading trace coefficients.

[root]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/b74549346ffb0ab49cb829d180e1a5911ed7796f/n1/research/stage45_20261128/b08_compact_mass_root.md
[calibration]: b08_projection_noise.md
