# Canonical capped \(2^3\times T\) AP overlap: strict 64-dimensional contact-retaining graded Gram

Extend the prior canonical capped two-cube 15-probe result to the **full 64-vector two-seam product exterior sector**, 32 odd and 32 even. In particular, keep the actual cross-seam same-half contractions and compare the whole mixed-degree matrix, not just its diagonal. Same geometry: spatial widths all two, even \(T\ge4\), actual donor massless overlap \(D=\kappa(1+\operatorname{pol} H_0)\), \(\kappa=1/2\), actual antiperiodic temporal seam and complete \(W_\beta=w\cdot\mathrm{Wilson}\) weight at arbitrary \(\beta\ge0\). Nominate identity within both halves, integrate **both complete true cut fields**, and then transfer to actual unrestricted finite Haar using a common gauge-invariant half-orbit bump. The result is still a localized finite subspace, not full B02.

## Tight actual-collar anchor via rotation barycenter

At the nominated pair let \(O_x=\operatorname{Ad}g_{j,x}\in SO(3)\) for either cut sheet; use the complete physically admitted sheet fields. Neighbor differences are \(\le1/60\) in operator norm by the fundamental \(1/120\) collar. On the spatial \(2^3\) periodic graph, the **mean** distance from any vertex to all eight vertices is \(3/2\). Hence the arithmetic rotation mean \(M=\frac18\sum_x O_x\) obeys \(\|O_x-M\|\le1/40\) for every vertex. It has positive determinant by the unit-norm-neighborhood path to any \(O_x\). The identity
\[
 I-M^TM=\tfrac18\sum_x(O_x-M)^T(O_x-M)
\]
gives \(\|I-M^TM\|\le1/1600\), so its real polar \(O_*=\operatorname{pol}M\) lies in \(SO(3)\) with \(\|O_*-M\|\le 1-\sqrt{1-1/1600}\le1/1600\). Each full actual cut rotation is consequently within \(d=41/1600\) of an independent flat reference rotation for its own sheet. This is a comparison only; every true rotation remains in the original Wilson-collar integration.

As in the 15-probe argument, the common full temporal shift and actual/reference \(H\) difference is at most \(d\), without summing two disjoint cut layers. The flat reference has gap 1 for arbitrary AP holonomy; the actual cut at the nominated halves has gap at least \(1-d\). The resolvent sign bound therefore gives
\[
 \|D-D_*\|\le\kappa a,\qquad a=d/(1-d)=41/1559 .
\]

## Full two-cut polarized omitted fiber

At each cut use the active temporal \(\gamma_4\) chirality (opposite between the two seams, as checked with the literal AP sign) and three adjoint colors in both selected spin axes, on the normalized spatial-constant mode. Extend to actual half fields by within-slice gauge-covariant spanning-tree dressing. Let \(V=V_1\oplus V_2\), \(V_j\simeq\mathbb R^3\otimes\mathbb R^2\), \(\dim V=12\). Take tensor products of the two independently invariant local exterior bases. Their multiplicities are \((1,0,1,4,1,0,1)\) at each seam, yielding an orthonormal 64-dimensional subspace \(\mathcal U\subset\bigwedge^\bullet V\) of omitted tensors. The dual exterior complements in the full half top are the actual legal Grassmann probes (their polynomial degrees grow with half volume). The tensor product is correct for separate local anchor gauge actions at the two seam slices even though the rotations need not agree.

Let \(B\) be the actual reflected mixed matrix on \(V\); let \(A_+,A_-\) be the actual positive- and negative-half skew restrictions to omitted coordinates, with the negative coordinates transported by the actual Majorana reflection spin factor. At flat reference \(A_{\pm,*}=0\) **on all of** \(V\). For same-seam this is the opposite temporal chirality of \(C\); between the opposite seams, the temporal spin chosen on the two sides makes the same-half nearest-neighbor block inactive: in the plus half use \(t=1\), \(\gamma_4=-1\) and \(t=m\), \(\gamma_4=+1\); \(C\) flips the row chirality, and the \(+\) projected nearest hop from row \(t=1\) points to time 0, not time \(m\), even at \(m=2\). The reflected negative-half version points away in the same way. This uses the exact constant-spatial zero-momentum reference, not a point probe. The AP mixed reference is \(B_*=\kappa\,\operatorname{diag}(O_{*,1}^{\pm1}\otimes I_2,O_{*,2}^{\pm1}\otimes I_2)\) in the actual reflected spin ordering, with both positive signs. Consequently
\[
 \|B-B_*\|\le \kappa a,\qquad \|A_\pm\|\le\kappa a .
\]
On the actual sheets, the cross-seam terms of \(A_\pm\) are **not** assumed zero.

## Two-sided ordered Wick identity and a strict uniform bound

Scale each physical probe of omitted degree \(k\) by \(\kappa^{-k/2}\). Equivalently scale each of \(B,A_\pm\) by \(1/\kappa\) in the raw ordered coefficient formulas. Set \(b=B/\kappa\), \(\omega_\pm=A_\pm/\kappa\). Relative to the positive reflected top orientation, let \(\mathcal M=\bigoplus_{r=0}^{12}\Lambda^r b\) on the full exterior algebra, and \(W_-=\exp(-\iota_{\omega_-})\), \(W_+=\exp(\iota_{\omega_+})\) for same-half even exterior contraction. The raw full Gram is the compression to \(\mathcal U\) of
\[
 W_-^*\,\mathcal M\,W_+ ,
\]
where negative coefficients are expressed in the reflected conjugate exterior basis (transpose in the real case). This is an identity for the original Grassmann insertions, not a gauge-dependent change of physical probes: the contraction matrices are used to evaluate that raw Gram and need not themselves come from half-local sources.

For the sign, take \(k,l\) omitted slots on the two sides, with \(k+l\) even. The reflected dual complement plus bringing negative missing variables to the front gives total \((-1)^{k(k-1)/2}\) before the ordered remaining Pfaffian. A term with \(p\) negative same-half pairs, \(q\) positive same-half pairs and \(r=k-2p=l-2q\) cross pairs has the mixed Pfaffian sign \((-1)^{r(r-1)/2}\) after the usual alternating exterior contractions within each half. Their product is exactly \((-1)^p\), giving the displayed minus sign in \(W_-\). Factorials and permutations are those of the finite contraction exponentials. Opposite total parities vanish from the original even action. In particular the formula retains mismatched-degree terms and every real source-contact contribution, including at zeros of the full Majorana Pfaffian. The exact checker compares 3,072 such raw ordered Pfaffians with the contraction/compound formula, with both mixed and same-half entries present.

A complex skew matrix of operator norm at most \(a\) on a 12-dimensional fiber has a unitary congruence into at most six two-dimensional antisymmetric blocks, each singular value at most \(a\). Exterior contraction by each normalized two-plane has operator norm at most one, so \(\|\iota_{\omega_\pm}\|\le6a\). Also \(\|\mathcal M-\mathcal M_*\|\le(1+a)^{12}-1\) by the antisymmetric tensor-power expansion, whereas \(\|\mathcal M_*\|=1\) and it is exactly the identity on \(\mathcal U\) because both reference color transports are in \(SO(3)\). Thus the entire scaled raw Gram before gauge averaging obeys
\[
 \|W_-^*\mathcal M W_+-\mathcal M_*\|
 \le e^{12a}(1+a)^{12}-1
 \le e^{24a}-1<1 .
\]
The last strict inequality uses \(24a=984/1559<2/3<\log2\); the latter follows from the series of \(2\operatorname{artanh}(1/3)\). Positivity here means a positive Hermitian part pointwise relative to the top, not a pointwise Hermiticity claim for arbitrary cut fields. After the physical reflection-symmetric cut average the Gram is Hermitian and uniformly bounded below by \(2-e^{24a}>0\) in these scaled coordinates. No assumption \(W_-=W_+\) for a given pair of actual cut sheets, no ambiguous Pf square root, and no Wilson transfer theorem is used. The physical overall \(Z_{\rm phys}\) is retained; dividing by the positive cut top just removes a common factor.

The actual smooth plaquette product times all original ordered source coefficients is continuous, including where the collar weight vanishes. One common separately gauge-invariant half-orbit bump therefore transfers the finite joint strict positive cut Gram into the genuine unrestricted finite physical gauge integral. This includes the mixed product degrees from both seams, but still only the declared 64-dimensional high-degree sector at this geometry; the complement, fixed bounded-degree continuum probes, a cutoff-uniform localization, and full B02 remain unproved. No score claim.

## Quadratic projected cutoff control and the unclosed null-complement sign

Let \(P_0\) denote the full spatial-constant projection at every time, spin and color, \(Q_0=1-P_0\), and \(\Delta=H-H_*\). The flat reference commutes with \(P_0\). At each seam the spatial-constant block of the temporal shift difference is precisely \(M_j-O_{*,j}\), of norm at most \(b=1/1600\). The two seam shifts are still disjoint; \(\|P_0\Delta P_0\|\le b\) whereas \(\|\Delta\|\le d=41/1600\). This improves the projected source bound because the **actual first resolvent variation** between spatial-constant packets contains only \(P_0\Delta P_0\). Write \(R_*=(H_*-it)^{-1}\) and \(R=(H-it)^{-1}\). The exact expansion \(R=R_*-R_*\Delta R_*+R_*\Delta R\Delta R_*\), and the physical sign integral (use symmetric truncation before subtraction), give
\[
 \frac1\kappa\|P_0(D-D_*)P_0\|
 \le b+\frac{d^2}{1-d}
 =\frac1{1600}+\frac{(41/1600)^2}{1-41/1600}<\frac1{750}.
\]
The second bound uses \(\|R_*\|\le (1+t^2)^{-1/2}\), \(\|R\|\le(1-d)^{-1}\), and \(\frac1\pi\int(1+t^2)^{-1}dt=1\). It applies before actual Haar integration on every nonzero-weight true cut field. Since all 64 probe rows at the nominated half pair lie in \(P_0\), the same proof above improves its strict normalized bound to at least \(2-\exp(24/750)\).

For an inactive/null reference sector, retain the actual second-order term instead of replacing it by a norm:
\[
 P_0(\operatorname{sgn}H-\operatorname{sgn}H_*)P_0
   =\frac1\pi\int_{\mathbb R}R_{*,0}\big[-\Delta_{00}
       +\Delta_{00}R_{*,0}\Delta_{00}
       +\Delta_{01}R_{*,1}\Delta_{10}\big]R_{*,0}\,dt +\mathcal R,
 \qquad \|\mathcal R\|\le d^3/(1-d).
\]
The second-order return through \(Q_0\) is thus part of the actual leading projected perturbation; dropping it cannot be justified by cancellation of spatial means. The deterministic mean correction obeys \(M_j-O_{*,j}=O_{*,j}(\sqrt{I-C_j}-I)\) with the true sheet covariance \(C_j=\frac18\sum_x(O_{j,x}-M_j)^T(O_{j,x}-M_j)\), so it too starts at quadratic order. These terms are finite cutoff perturbation in admitted cut fluctuations, not quantum-loop estimates. Their normalized interacting Haar contraction with a general omitted-space null test has not been signed; a small absolute correction cannot make that null complement positive. Thus the bound improves the positive sector and offers an explicit target for the complementary Schur problem, without crediting B02.