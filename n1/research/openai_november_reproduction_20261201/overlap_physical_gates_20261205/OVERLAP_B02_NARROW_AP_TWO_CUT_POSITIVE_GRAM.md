# A strict exact AP Gram after both cut Haar integrations on a narrow physical lattice

This is an analytically computed finite all-cut diagnostic in the actual adjoint overlap action, **not** the isotropic scored cutoff: use the periodic \(1\times1\times1\) spatial lattice, even time size \(T\ge4\), Wilson \(r=1\), massless overlap height \(\rho=1\), and the literal AP fermion boundary condition. Fix the half-field spatial loops to the identity. The timelike links not crossing the two cuts may be chosen arbitrarily. Integrate **both actual timelike crossing links** with their unrestricted SU(2) Haar law. No replacement of the crossing fields by their fixed, flat, mean, or Cartan values is made.

The physical Wilson plaquettes in this specified half configuration are all the identity, for every temporal field: on each time-space plaquette the same temporal link occurs with its own inverse, while the intervening spatial loops are identities. Thus the exact Wilson weight is constant on both cut Haar variables and any interior temporal variables, with the same common factor in every entry. This simplification is particular to spatial width one.

## Exact adjoint Wilson kernel and AP propagation

Use dimensionless lattice units, and absorb the AP signs into the genuine adjoint temporal shift \(T_U\), so \(T_U\) is unitary on the full color-time space for every temporal field. The Wilson kernel shifted by the overlap height is
\[
 X=D_W-1=-P_-T_U-P_+T_U^\dagger,\qquad P_\pm=(1\pm\gamma_0)/2 .
\]
All three spatial hoppings cancel their onsite terms at unit spatial width and \(U_i=1\). Since the spin projectors are orthogonal and commute with \(T_U\), \(X^\dagger X=1\) exactly, even for unequal, noncommuting timelike links and the two actual AP seam signs. The massless overlap is therefore
\[
 D_{\rm ov}=1+X=1-P_-T_U-P_+T_U^\dagger .
\]
In particular the underlying Hermitian Wilson sign kernel has gap 1 uniformly over **all** cut links at these half fields. Any conventional positive common normalization \(\kappa\) multiplying \(D_{\rm ov}\) multiplies the two-hole Gram by \(\kappa^2\). Below \(\kappa=1\).

## Two legal even saturated probes, one at each interface

Take \(\gamma_0=\mathrm{diag}(1,1,-1,-1)\), choose a real antisymmetric charge matrix \(C\) with \(C^2=-1\), \(C\gamma_0=-\gamma_0C\), and use the standard reflected primitive Majorana factor \(R=-\gamma_0 C\). Here \(R\) is real symmetric orthogonal. Use reflected time order, ordinary graded order reversal of primitive variables and the same orientation for the top test and all two-hole tests. Write \(O_{v,w}\) for the dual complement in the full positive-half top form: for orthonormal coordinate axes \(v,w\), \(O_{v,w}\psi_v\psi_w=\Omega_+\). Extend by bilinearity. At one site on the positive side of each crossing, choose two different spin axes in the **same** rank-two eigenspace of \(\gamma_0\), using the projector selected by the temporal direction across that crossing. For each of the three adjoint colors \(a\) let \(v_a,w_a\) be those two spin axes in color \(a\), and set
\[
 F_s=\sum_{a=1}^3 O_{v_a,w_a},\qquad s=1,2.
\]
This even Grassmann polynomial is gauge invariant: the top volume is invariant and the two omitted color indices are contracted by the invariant adjoint metric. At both interfaces this is a genuine half-only test, independent of the cut gauge links.

In \(\Theta O_{v,w}\) the two omitted primitives are reversed once, giving the negative of the dual complement with omitted vectors \(Rv,Rw\), relative to the same reflected top orientation. In the four surviving primitive coordinates, same-half entries are identically zero: the complement vectors on each half have one fixed \(\gamma_0\) eigenspace, so the on-site \(C\) bilinear between them is zero. The remaining Pfaffian is \(-\det B\) for mixed \(2\times2\) block \(B\) in minus-then-plus order. Its minus cancels the omitted reversal. Moving the missing pairs across even complements costs no extra sign. At one interface, the spin factor on the omitted subspace is
\[
 R^T(-CP_\pm)=-\gamma_0P_\pm;
\]
the AP sign multiplies each entry of the mixed block and so squares to 1, as required. For colors \(a,b\) the mixed determinant is consequently \((\operatorname{Ad}U_s)_{ab}^2\), with the same result for inverse transport. Summing over \(a,b\) gives exactly 3, by orthogonality of the actual adjoint matrix. For \(s\ne t\) the cross entries are zero because opposing selected slices from different interfaces are not nearest neighbors for even \(T\ge4\); the same-half entries still vanish, so this Pfaffian vanishes exactly. Thus the raw cut Gram relative to the even top-volume raw sign is
\[
 \boxed{G_{\rm cut}/G_{\rm top}
      =\begin{pmatrix}3&0\\0&3\end{pmatrix}}.
\]
In the usual even top orientation \(G_{\rm top}>0\) here: half dimension is a multiple of 12 so full primitive reversal is even; block permutation of reflected sites is even; and every spin reflection block has determinant \(+1\). The stated relative ratio also makes the orientation comparison independent of global positive measure normalization. Each entry has already undergone true full crossing Haar integration; before integration it has the same value for every cut field. The original Wilson weight and both AP cuts have therefore been accounted for exactly.

At this narrow cutoff the uniform sign gap makes the cut matrix continuous under sufficiently small perturbations of the half links, uniformly in both cut links. Hence the finite cut result transfers to a strictly positive two-dimensional raw Gram for actual separately gauge-invariant orbit bumps in the **unrestricted** narrow-lattice gauge integral, by averaging the continuous cut matrix in those bumps. This shows a tested finite subspace is positive; it neither proves positivity of all probes nor yields anything quantitative for the canonical four-dimensional isotropic scored lattice. The diagonal calculation uses only the bare overlap parameter \(\rho=1\); it does not assume the canonical draft uses that height unless verified independently.

The independent exact integer run verifies the reflected spin factor, same-half nulls, two crossing choices including AP minus, and quaternion color sums on 250 cut fixtures, for 4,750 exact checks. Spatial width one remains an intentional control. No B02 gate or score claim.