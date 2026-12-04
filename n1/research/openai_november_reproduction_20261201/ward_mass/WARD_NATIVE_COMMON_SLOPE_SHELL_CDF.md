# Native Ward sign certificate through a common slope and shell CDFs

Use one positive integration anchor \(\rho_0\), with the original signed, undivided six AP ordered source readings \(f=(\tau_1,\tau_2,s_1,s_2,c_1,c_2)\) inside the integral. A single physical matching \(L\) (or a positive likelihood on a lifted common history with the correct marginal) gives \(z=\int Lf\,d\rho_0\). Use two independent copies of this one-copy target law for its bilinear Ward determinants. In particular
\[
P=s_2\tau_1-s_1\tau_2,\qquad \delta=c_1\tau_2-c_2\tau_1.
\]
The shared normalization is positive and can be taken out at the end as a square. Do not use independent uncertainty for the two histories or change the source marks with a scalar gauge tilt. The statement also applies to a coupled fine/coarse one-history law if \(f\) is the true target tape on that law and its physical marginal is verified. A missing source difference cannot be inferred from the likelihood.

### Input convention for the compressed native replay

The two-vectors in the slope formula are oriented coordinates, not the unmodified labels of every coefficient tape. In particular, the \([t_1,t_2,w_1,w_2,k_1,k_2]\) vector in `check_ward_native_neighbor_spectator_mixed_hessian.mjs` contracts as \(P_{\rm raw}=2(t_2w_1-t_1w_2)\) and \(\widehat\delta_{\rm raw}=-2(k_1t_2+k_2t_1)\) after summing the original independent histories. Therefore feed \(\tau=(t_1,t_2),\ s=(-w_1,-w_2),\ c=(-k_1,k_2)\) to the oriented slope formula and multiply both outputs by 2 before assigning that replay's magnitudes. Verify the contraction map again for any other raw tape. The SO(2) rotation below acts only after this convention change. The scalar support functions and sign tests are unchanged.

## Necessary and sufficient robust test on a convex envelope

Let \(C\) be a nonempty compact convex set containing the feasible six-vectors. A robust strict \(P<0,\delta>0\) on all of \(C\) excludes \(0\) from \(\tau(C)\). Since \(\tau(C)\) is compact convex, strict separation gives a unit direction with first coordinate \(\tau_1\ge a>0\) after one common orientation-preserving rotation of the three two-vectors. (This rotation changes neither determinant.) Fix such a pivot. The feasible slopes \(r=\tau_2/\tau_1\) form a compact interval, by continuity and connectedness. On the slice \(\tau_2-r\tau_1=0\), the two signed determinants are
\[
-P=\tau_1(rs_1-s_2),\qquad \delta=\tau_1(rc_1-c_2).
\]
For a linear objective \(g(z)\) and \(b_r(z)=\tau_2-r\tau_1\), the exact slice minimum is
\[
\inf_{z\in C,\ b_r(z)=0}g(z)
=\sup_{\lambda\in\mathbb R}\inf_{z\in C}\{g(z)+\lambda b_r(z)\}.
\]
The lower direction follows by evaluating on the slice. For the upper direction, let \(v\) be the slice minimum and separate the point \((0,v-\varepsilon)\) strictly from the closed convex upward epigraph of the compact image \(\{(b_r(z),g(z)):z\in C\}\). The coefficient of the second coordinate is nonnegative by upward closure and nonzero because \((0,v)\) is in the epigraph. Normalize that coefficient to one to get \(\lambda\). Let \(\varepsilon\downarrow0\); the supremum need not be attained at an extreme feasible slope. Take \(g=rs_1-s_2\) and \(g=rc_1-c_2\) separately. This test is exact **on the envelope**; if \(C\) strictly overestimates physical likelihoods, failure need not refute the physical sign.

Uniform positive slice margins \(b_s,b_c\) imply \(-P\ge a b_s\), \(\delta\ge a b_c\); conversely robust strict signs imply uniform positive margins by compactness and bounded \(\tau_1\). A witness \(\lambda\) at \(r_0\) gives the same lower margin for \(|r-r_0|\le h\) less \(h\sup_C|s_1-\lambda\tau_1|\), or the analogous \(c_1\) expression. Thus finitely many certified dual directions suffice to cover all feasible slopes when strict margins hold. Their extremes can be enclosed by testing the minima and maxima of \(b_r\), which are strictly decreasing at rate at least \(a\). A positive upper bound on the actual common partition \(Z\) converts these undivided margins into lower bounds after division by \(Z^2\). To get exact magnitude rather than the pivot-times-margin bound, slice additionally at \(\tau_1=t>0\) and dualize that equality too.

## Exact support query from one-copy shell CDFs

For each dual direction \(v\), set \(h(Y)=E_{\rho_0}[v\cdot f\mid Y]\) for the honest frozen shell tag. Suppose the bounds \(\ell,u\) and the bins \(B_j\) are \(Y\)-measurable and each admissible \(Y\)-measurable likelihood satisfies \(\ell\le L\le u\) and disjoint calibrated bin masses \(E_{\rho_0}[L1_{B_j}]=m_j\). Let \(dM_j=(u-\ell)1_{B_j}\,d\rho_0\), \(q_j=m_j-E_{\rho_0}[\ell1_{B_j}]\in[0,M_j(\Omega)]\). Then the exact directional infimum over the induced moment envelope is
\[
E_{\rho_0}[\ell h]+\sum_j
 \sup_{\kappa\in\mathbb R}
  \left(\kappa q_j-\int(\kappa-h)_+\,dM_j\right).
\]
To prove this, write \(L=\ell+(u-\ell)a\), \(0\le a\le1\). The pointwise cost obeys \(ah\ge\kappa a-(\kappa-h)_+\). Assign \(a=1\) below the required quantile and zero above; a constant fractional assignment on the tie realizes any required intermediate mass. At budget zero or full capacity use an endpoint limit if necessary. Equivalently the additional cost is the integral of the lower capacity quantile from mass zero up to \(q_j\). If the actual likelihood is not measurable in the chosen tag, enlarge the tag before this step. The support function also applies to the closure of the induced convex image, and the closure is compact in the finite moment space when the row envelope is integrably bounded. Conditional projection onto an exterior is exact only when its likelihood/tag and all required marks are retained as dictated by the physical marginal. Thus this reduces the audit to finitely many one-copy directional hinge integrals, not odds between two-copy sign strata. Any certified upper enclosure of a hinge integral gives a safe corresponding lower support bound.

## Sharp check

For one binary tag \(T\), let \(\tau=(1,T)\), \(s=(T,T-1/4-\epsilon)\), \(c=(0,-1)\), \(0<\epsilon<1/4\), and use normalized likelihood. With \(r=E T\), \(P=-(r-1/2)^2-\epsilon\) and \(\delta=1\), for every target law. The dual witness \(\lambda=1-r\) makes the slice lower direction independent of \(T\), and \(\lambda=0\) works for the other determinant. The symmetric two-copy \(P\) kernel nevertheless has diagonal entries \(-1/4-\epsilon\) and off-diagonal entries \(1/4-\epsilon\); at fair \(T\) its sign odds approach one as \(\epsilon\downarrow0\). This is a rational comparator, not a claim of native sign calibration.

The actual \(m=-1/2,\beta=4\log N\) shell-directional CDF data and normalized margin are not supplied by this theorem. No score or heavy-endpoint claim.
