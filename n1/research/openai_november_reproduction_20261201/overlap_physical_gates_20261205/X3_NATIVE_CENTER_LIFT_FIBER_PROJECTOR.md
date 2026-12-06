# Exact one-form center projector for the original admitted X3 law
Dec 6, 2026 02:12 UTC. Probe selection and exact quotient; no ambient sign or score claim.

Take the periodic 4D gauge lattice with V vertices, E=4V positively oriented links. On each positively oriented plaquette set \(D_p=1-\frac12\Re\operatorname{tr}U_p\). Use the original strict positive plaquette cap \(D_p<h<1/120\) (a smooth collar is supported there). Fermionic AP phases remain fixed independent spin phases throughout. Project each gauge link by \(\pi:\mathrm{SU}(2)\to\mathrm{SO}(3)\), write \(v=\pi(U)\). Let \(d^1\) be the usual cochain coboundary on mod-two unoriented link cochains. Use normalized Haar on both gauge groups.

## Which projected histories occur?
For any projected history whose plaquette has sufficiently small rotation angle so its unique positive-trace lift meets the cap, choose any measurable set of independent link lifts \(U^0_e\). Define \(b_p\in\mathbb F_2\) by \(U^0_p=(-1)^{b_p}\overline U_p\), where \(\overline U_p\) is the positive-trace lift of \(v_p\). Replacing lifts by \(U_e=(-1)^{a_e}U^0_e\) replaces b by \(b+d^1a\). Thus the admitted lift set is empty unless \(d^1a=b\) has a solution; otherwise it is precisely one affine copy of \(Z^1=\ker d^1\). The collar product might be zero at additional projected points; this zero is shared by the entire affine fiber.

The obstruction is a cocycle: use the lattice non-Abelian Bianchi identity written as product of the six plaquettes transported to a common vertex and oriented outwards. For arbitrary SU(2) lifts the product is identity. After replacing by positive-trace lifts the product is central with sign \((-1)^{\sum_{\partial c}b_p}\). Each positive face has SU(2) angle at most \(\arccos(1-h)<0.13\), conjugation/inversion preserves that angle, and any product of six has distance less than \(6(0.13)<\pi\) from identity in the unit-quaternion metric. It cannot be \(-1\). Hence \(d^2 b=0\), and the obstruction is \([b]\in H^2(T^4;\mathbb F_2)\). This says nothing about the integer adjoint overlap index within the liftable subset.

## Exact Haar disintegration and original signs
Independent Haar link lifts given v are uniform among \(2^E\) signs. On a connected periodic four-torus, \(\dim Z^1=\dim B^1+\dim H^1=V-1+4=V+3\). Thus every liftable admitted v has identical Haar fraction
\[
 c_V=2^{V+3-E}=2^{3-3V}.
\]
The pure Wilson factor and the actual smooth collar agree on the fiber, since not just conjugacy but the full SU(2) plaquette matrices are unchanged by closed cochains. The adjoint AP massive overlap donor and its Pfaffian are unchanged, entry by entry. The same holds for the true terminal and the raw literal two-pin mark when their gauge transports are adjoint and fundamental ingredients are local contractible clover loops: any closed cochain has trivial pairing with a contractible plaquette chain, so those loops are unchanged as matrices; local open adjoint transports are exactly unchanged. This covers the center action test termwise without replacing the true terminal, curvature, source or their mixed contacts. If an additional winding fundamental loop were inserted, it must instead be projected as below, not treated as invariant.

Writing a bar for the descended quantities, one obtains the exact signed and absolute identities
\[
 I=c_V\int_{\mathrm{liftable}}\bar W\,\bar n\,d v,\quad
 Z_{\rm abs}=c_V\int_{\mathrm{liftable}}\bar W\,|\bar n|\,d v,\quad
 Z_{\rm top}=c_V\int_{\mathrm{liftable}}\bar W\,\bar q\,d v .
\]
These are pushforwards of the complete original law: using all SO(3) histories, or assigning naive Wilson action to nonliftable histories, is not valid. The factor cancels in physical ratios. A sign classifier using only lift choice or the four center holonomy labels has zero conditional power because true n is constant on the entire fiber. The AP spin cocycle is NOT among the gauge lift labels and must not be averaged.

For any additional gauge-invariant marked \(\mathcal O(U)\), the exact symmetry projector of this original law is \(\mathsf P\mathcal O(U)=|Z^1|^{-1}\sum_{a\in Z^1}\mathcal O((-1)^aU)\). On gauge invariant quantities, \(B^1\) acts trivially, so this reduces to 16 honest one-form gauge-center shifts. If an observable carries a nontrivial center character, e.g. multiply a legitimate adjoint odd probe by a traced fundamental loop of odd mod-two winding, its projected insertion against original signed or absolute n is identically zero. If it has trivial total winding, no sign follows. This rules out using an extra fundamental Polyakov reference as a positive-time sign anchor while preserving the original mark and measure. In particular a fermion-parity odd probe stays fermion-parity odd under this averaging; the annihilation here is a separate gauge 1-form character obstruction, not a fermionic AP cancellation.

## Exact finite verification
The Pauli quaternions \(i,j\) have \(ij=-ji\), \([i,j]=-1\); their SO(3) images commute. Assign them to x- and y-wrap links respectively, with identity elsewhere. Projected plaquettes are all identity, but the product of b on an xy torus is 1, from the unique pair of wrap lines crossing in that plane, so no admitted SU(2) lift exists. This checks necessity of the liftability restriction even at zero projected plaquette action. On the trivial projected history all admitted lifts are closed sign cochains; an x-winding fundamental loop takes values +2 and -2 equally under the single x-center sheet, while adjoint AP hopping and all fundamental plaquettes are literally identical. This checks the projector without assuming a continuum limit, local source sign, or a sign-balanced cover for the actual adjoint mark.

## Status
The quotient removes an irrelevant center gauge variable and exactly excludes a family of gauge-invariant readouts. It does not control the sign of the even projected X3 source averaged over the full liftable SO(3) law, nor does it identify signs between topological index sectors.