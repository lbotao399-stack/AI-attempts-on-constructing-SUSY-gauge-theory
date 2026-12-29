# BS ordinary qP: common vertex radial IR-source cutoff change cancels exactly in the computed primitive ledger

This comparison addresses the IR polynomial-extension ambiguity of the ordinary selected qP local-current and explicit P-local endpoint integrals. It is not an identification of the original lattice high source nor a proof of equality with an arbitrary physical separated detector. Start from the same auxiliary independent scalar heat primitive, type-II summed gauge UV derivative, hard sequential spin UV derivative and fixed compact shell as the preceding notes. The question here is whether the residual \(-5/108\) of that expanded primitive ledger is caused by a mismatch of the two indicated IR regularizations of the *same* exterior harmonic polynomial. We calculate the change, not a counterterm chosen to match a target.

## 1. Exact scalar mixed polynomial cutoff

Use a normalized homogeneous harmonic exterior jet \(X_k(v)=(p\cdot v)^k/k!\), \(p^2=0\), \(k\le 2\). The two inner scalar kernels are \(G(x-v)G(y-v)\) with \(G(z)=1/(4\pi^2|z|^2)\). The independent heat upper cutoff replaces each by \(e^{-|z|^2/\Lambda^2}G(z)\); the alternative vertex cutoff instead multiplies the **common exterior polynomial vertex** by \(1_{|v|<\Lambda}\), with no upper heat cutoff on either line. Retain the same UV contact prescription. A smooth compact radial vertex cutoff in place of the sharp one adds one common radial moment, discussed below.

The difference of these two IR extensions, for bounded \(x,y\), has a finite homogeneous polynomial of total degree \(k\) in the limit. Indeed Taylor expand the two kernels at large \(v\) in their endpoint variables. Harmonic sphere orthogonality kills every term of total degree less than \(k\); degrees greater than \(k\) are power suppressed in the cutoff difference, by the fixed finite Taylor remainder. At finite \(v\) both upper cutoffs tend to identity. The local upper heat difference is \(O(\Lambda^{-2})\) after the literal fixed UV regularization, or in the simultaneous controlled cutoff comparison; this is not a claim about arbitrary UV scheme changes. At degree \(k\) split the derivatives between the endpoints as \(a+b=k\). Only the highest angular part of the derivatives of each radial kernel survives. Their independent upper heat factor relative to the uncut radial derivatives is \(e^{-2u}E_a(u)E_b(u)\), \(u=|v|^2/\Lambda^2\), \(E_a(u)=\sum_{l=0}^a u^l/l!\). The exact common radial difference is
\[
 d_{ab}=\int_0^\infty {du\over2u}(1_{u<1}-e^{-2u} E_a(u)E_b(u))
 ={1\over2}(\gamma_E+\log2-H_{ab}),
\quad
 H_{ab}=\sum_{l+m>0}{(l+m-1)!\over l!m!2^{l+m}} .
\]
Here the sum is \(0\le l\le a,0\le m\le b\). In particular
\(H_{00}=0,H_{10}=H_{01}=1/2,H_{20}=H_{02}=5/8,H_{11}=5/4\).

For the normalized scalar convolution convention \(I_{\rm actual}=-I_{\rm bar}/(16\pi^2)\), the angular coefficient of \(k\) derivatives at the endpoints is \(a!b!/(k+1)!\) times the contraction of all derivative directions with \(p\). This follows from the even sphere tensor of order \(2k\): the \(k\) null factors must pair with the other \(k\) factors, leaving \(1/(2^k(k+1)!)\) after the \(1/k!\) normalization of \(X_k\); the two highest radial derivatives contribute \(2^k a!b!\). The radial scale is \(1/(8\pi^2)\,dr/r\). Hence in the \(I_{\rm bar}\) Taylor polynomial the heat-to-common-vertex coefficient shift is exactly \(-2d_{ab}=-\gamma_E-\log2+H_{ab}\).

A direct check for the all-x coefficient \(a=k,b=0\): integrate the uncut scalar convolution with \(y=0\) by spherical harmonic decomposition. The inner shell \(|v|<|x|\) gives \((2k+2)^{-1}\), and the outer shell gives \(\log(\Lambda/|x|)\), with common factor \(X_k(x)/(k+1)\). This yields the stripped \(I_{\rm bar}(x,0)=X_k(x)/(k+1)(\log |x|^2-2\log\Lambda-1/(k+1))\), in exact agreement with the heat-to-vertex finite shift.

The previous heat common constant \(C=\gamma_E+\log2-1-2\log\Lambda\) is thus replaced by \(C'=-1-2\log\Lambda\). The heat finite beta shifts \(+1/24\) at \(k=2,a=0,2\), \(-1/12\) at \(k=2,a=1\) are retained, with the explicitly additional \(H_{ab}\), not silently erased. When evaluating an endpoint derivative with \(y=0\), every remaining polynomial degree is assigned to x, so its coefficient is the full \(H_{k-b,b}\) where b counts derivatives falling on the y polynomial.

## 2. Re-evaluation of the actual selected primitive rows

Rerun the previous signed angular enumeration, changing only this explicitly derived inner polynomial. The type-II f/r term remains \(-2/9\); its fprime angular constant is \(+7/648\) instead of \(-11/648\), with the same coefficient \((\log R+C')/108\). The nonlinear-current angular constant is \(-37/648\) instead of \(-1/648\), with same coefficient \(-13(\log R+C')/108\). Their combined constant changes by \(-1/36\); integrating the compact radial profile derivative, \(\int f'=-1\), adds \(+1/36\) to the common bracket.

The new type-II outer heat nonlog moment table is \(A_2=-1/6,A_3=37/162,A_4=-17/324\); the log table is unchanged. With the previously proved gamma log moments, the finite outer heat counterpart is \(67/108-2\gamma_E/9\) instead of \(16/27-2\gamma_E/9\), adding a further \(+1/36\). The common cutoff constant replacement in the complete bracket has coefficient \(2/9\) and hence contributes \(-2(\gamma_E+\log2)/9\). Both the punctured and separated outer Gaussian powers of the extra background gauge-fixing term still vanish after this polynomial replacement; its UV strip is unchanged.

The genuine sequential inner curvature mixed line has at least three derivatives of this scalar mixed polynomial, because the source P curvature is differentiated at least once. All exterior harmonic degrees are at most 2. Its IR polynomial change therefore vanishes. The corresponding UV domain and boundary integrals are unaffected, as they are local high-frequency cut differences, not upper cutoff changes.

For the P-local endpoint with one common integration vertex exterior harmonic jet, the IR heat weight was \(e^{-2u}E_0 E_1/6-e^{-2u}E_0 E_2/9\), including factorials. The sharp vertex cutoff change in its own bracket is \((1/6)d_{01}-(1/9)d_{02}\). Multiply by the previous factor 8 to return to the common normalization:
\[
 \Delta_{\rm endpoint}= {2\over9}(\gamma_E+\log2)-{1\over18}.
\]
Hence the **whole change** of these identified primitive terms is
\[
 +1/36+1/36-2(\gamma_E+\log2)/9+2(\gamma_E+\log2)/9-1/18=0.
\]
This is independently calculated from the actual IR source tail moments. In particular it does not fix the residual by definition.

A smooth radial vertex cutoff changes the common \(\log\Lambda\) radial constant by \(\int dr/r(\chi(r)-1_{r<1})\). The scalar mixed polynomial change is the same coefficient at each allocation, and the P-local endpoint receives the same radial moment times its angular coefficient. The already checked cancellation of the common logarithm implies cancellation of this smooth radial moment as well, with all cutoff functions attached to the actual same exterior integration vertex. It does not apply when different cutoff profiles or independently tuned physical sources are substituted.

## 3. Scope

The computed \(-5/108\) residual is therefore insensitive to this explicit consistent IR source cutoff replacement, even after the local summed-time gauge/spin UV variations. The fixed-shell upper domains and local soft/Maxwell contacts were independently bounded in the earlier notes. This still does NOT give a complete regulated supersymmetric/BRST source: true remaining finite local proper-source and relative EOM/end/profile responses, full coupled gauge/ghost and current regulator identities, actual high joined source/Gram receiver and original fixed physical normalization remain. The prior no-feed classification of a literal spectator is not a proof of equality of the actual compact restoration. No conclusion about actual qP, Q1 P, a physical d2 survivor or an intrinsic two-loop discrepancy should be drawn. Exact checker re-enumerates the changed angular tables and the combined cancellation.
