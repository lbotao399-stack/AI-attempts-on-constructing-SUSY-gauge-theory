# X4: canonical local contacts and native multipoint replacement

Use the original one-AP physical transfer \(T\), \(Z=\operatorname{Tr}_{\rm phys}T^N\), coherent field \(a(f)\), and \(b=B/(2\kappa)=(1+m)I+W_{\rm sp}=(4+m)I-A_s\) of [the equal-time CAR note](AP_NATIVE_EQUAL_TIME_CAR_CONTACT.md), at immutable head 051783a468c6296fa5377833db86201b4ef65bd2. The following modifies **source prescriptions**, not \(T\), the AP seam, or the underlying Berezin measure.

## Exponentially local canonical completion

Set \(d(f)=a(b^{1/2}f)\) and take its actual coherent adjoint. Pointwise
\[
\{d(f),d^\dagger(g)\}=\langle f,g\rangle I,\qquad
\{d(f),d(g)\}=\{d^\dagger(f),d^\dagger(g)\}=0 .
\]
Indeed \(b^{1/2}b^{-1}b^{1/2}=I\) in the native mixed contraction and the same-type contractions of \(a\) vanish. \(d(f)\) has norm at most \(\|f\|_2\). The transform and its inverse are gauge covariant. It gives a prescribed local Clifford algebra with the exact ultralocal CAR for coordinate rows at every cutoff. Isolated color rows remain covariant, not necessarily physical; complete invariant contractions act on the physical Hilbert space. To obtain the original Grassmann source for a specified Clifford product, reorder the \(d\)'s using the canonical CAR with original permutation signs, then map each antinormal word to the corresponding antinormal Grassmann word with \(b^{1/2}\)-transformed rows. Equation (8)–(9) in the native source theorem sends that sum (including contractions) to the specified Clifford product. In particular the literal unequal-order Grassmann word is not asserted to agree with that product.

For either exponent \(\sigma=\pm1/2\), a quantitative approximation comes from the actual spatial shifts:
\[
B_R^{(\sigma)}=(4+m)^\sigma\sum_{r=0}^R(-1)^r
 {\sigma\choose r}\,(A_s/(4+m))^r .
\]
On any fixed compact bare-mass cap contained in \(m>-1\), \(\|A_s/(4+m)\|\le q<1\) and \(|{\sigma\choose r}|\le1\); thus \(\|B_R^{(\sigma)}-b^\sigma\|\le Cq^{R+1}\). Polynomial rows extend the support by at most \(R\) spatial lattice links on the same time slice; if bounded gauge spectators multiply a row, count their original support too. At fixed degree \(k\) of bare-mass or fixed normalized link-generator derivatives of this coefficient map, the remainder is \(\le C_k(R+1)^k q^{R+1-k}\) for \(R\ge k\): distinguish the positions of the differentiated factors in each operator power, bound undifferentiated positions by \(q\), and sum the \((r+1)^k\)-weighted tail. Derivatives of the normalized shift with respect to fixed links are uniformly bounded, and determinant/Pfaffian derivatives are not asserted by this argument.

At truncation use the **canonical** contraction constants \(\langle f,g\rangle\) when forming the approximating Grassmann symbol, approximating the rows in every antinormal term. Uniform normal-ordered word bounds and telescoping control the operator error \(Cq^{R+1}\) times the row norm and spectator weights for the entire specified finite family. Alternatively one can form products of truncated operators and use their own exact kernel \(f^\dagger B_R^{(1/2)}b^{-1} B_R^{(1/2)}g\); it differs from the canonical kernel by the same scale. Matrix elements, correlations, and reflected Grams of finitely many gauge-invariant completed words have this error multiplied by the other operator-norm weights even when physical time gaps vanish. To see this, write \(\rho=T^N/Z\), replace each \(T^{n_j}\) by \(\rho^{n_j/N}\) in the normalized trace, and use Schatten Hölder with \(N/n_j\) (infinity for gap zero). The trace remains the ordinary AP trace, with existing parity and ordering. If the finite degree/row/spectator/renormalization factor grows at most like \(N^A\), take \(R=\lceil c\log N\rceil\) with \(c>A/|\log q|\) to make the error vanish at fixed physical scale, while \(R/N\to0\). This constructs a local representative of the **contact-completed** algebra to arbitrary fixed polynomial accuracy. It gives no polynomial-accuracy replacement of the *untransformed* mark by the transformed mark and no convergence of the dynamics.

## Multipoint replacement for the original smooth rows

For the untransformed smooth axial rows in the near-pole strip of the same equal-time CAR note, write \(E\) for the difference of two completed word prescriptions in which compression \(K\) is replaced by row overlap \(Q\) only. Fix \(p\ge2\). The same Minkowski proof as for the fourth face moment gives
\[
 \big\|\|E(U)\|_{\rm op}\big\|_{L^p(\nu)}\le C_{p,r} (|m|+L^{-2}+L^2/\beta)=C_{p,r}\epsilon_L
\]
using the native one-face \(L^{2p}\) chord bound \(C_p\beta^{-1/2}\) from the same exponential insertion. It is applied to squared ribbon sums in \(L^p\) and then to the off-diagonal compressed contact products by Cauchy–Schwarz. No product-law estimate enters.

For any native physical AP trace with a single such \(E\), suppose an adjacent gap has length \(n\ge N/p\). Split from that gap a fraction \(s=1/p\) of the whole thermal circumference, which can be implemented by fractional powers of the original transfer without creating a new marked time. For a right gap, noncommutative Hölder isolates the factor \(E\rho^s\). Araki–Lieb–Thirring with \(r=p/2\ge1\) gives
\[
 \|E\rho^{1/p}\|_p\le
 (\operatorname{Tr}\rho(E^\dagger E)^{p/2})^{1/p}
 \le \big\|\|E(U)\|_{\rm op}\big\|_{L^p(\nu)}.
\]
For a left gap apply the adjoint form. Normalize every other fractional transfer by the matching powers of \(\rho\); their Schatten factors have norm one. This proves a full multipoint trace error at most \(C_{p,r}\epsilon_L\) times the product of all other operator norms. Several such replacements telescope if **each** bad slot has an adjacent gap of at least the stated fixed fraction; adjacent slots may choose the same gap because each telescoping term has only one isolated error. There is no factor from signed-Pfaffian absolute normalization. At \(L\asymp\beta^{1/4}\) this supplies \(O(\beta^{-1/2})\) for macroscopic separated words after multiplying spectator and renormalization factors, useful when the resulting product of factors is \(o(\sqrt\beta)\), not generically after powers of \(N\). Unlike the exponentially local Darboux chart above, it compares to the original untransformed row operators.

## Sharp reason this does not prove X4

Take three orthonormal frame-color rows using the same real root path and normalized bump, and set \(P_j=d(f_j)+d^\dagger(f_j)\). The Majorana blade \(O=iP_1P_2P_3\) is a gauge-invariant selfadjoint unitary: the adjoint gauge rotation is in SO(3) and the Clifford product of the orthonormal frame is its volume element. Its boundary norm is exactly \(\operatorname{Tr}\rho O^2=1\). The timelike screening proof in ../rg/ODD_NATIVE_RADIAL_TIMELIKE_SCREENING.md applies to its bounded-degree transformed canonical rows; for every fixed \(0<\theta<1\) the original \(C_O(\lfloor\theta N\rfloor)\to0\) on a strict all-period angular mass strip. In the collar of total width \(N/2\), the translated amplitude \(T^u O T^{N/2-u}/\sqrt Z\) has squared norm exactly \(C_O(2u)\), including at \(u=0\). Thus uniform cut continuity fails in physical time on that strip, despite the exact completed equal-time algebra and a strictly positive boundary norm. This is a concrete native example of loss of boundary gap tightness, not a proof against a critical limit on an actual outside-strip trajectory. The algebra and multipoint comparison close neither a native dynamic hierarchy nor a score gate.
