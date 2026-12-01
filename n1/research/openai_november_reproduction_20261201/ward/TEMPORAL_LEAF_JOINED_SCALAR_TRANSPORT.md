# Joined scalar transport of the actual time-paired Wilson electric leaf

The complete time-paired temporal-clover contribution is an anticommutator in the native kinetic frame. Its joined high scalar derivative retains this anticommutator. The standalone canonical-force commutator does gain an external gap, but that gain does not pass to the complete time-paired leaf.

## The two temporal orientations

Use \(X=K^{1/2} A K^{1/2}\) and the original Wilson--Majorana coherent pin map of *dressed_thermal_mark_bound.md*. Work locally in the admitted disjoint open temporal gauge. Put \(U,V,W\) for one spatial link at the source time, one step later, and one step earlier, respectively. In a positively oriented \(F_{0i}\) clover based at \(x\), the two outgoing-link holonomies are \(VU^{-1}\) and \(UW^{-1}\); the incoming-link holonomies are \(U^{-1}V\) and \(W^{-1}U\). Here the incoming link has spatial start \(x-\hat i\), so right differentiation is based at \(x\). Use the based outgoing or incoming derivative \(D^a\), with the convention \(f(U)\mapsto f(e^{s t^a}U)\) or \(f(Ue^{s t^a})\), \(t^a=i\sigma_a/2\). If \(Q=qI+i\sum_a w^a\sigma_a\), differentiation at the **target of the time step** gives \(-w^a/2\) on \(q=\operatorname{tr}(Q)/2\), in each of the four cases. Right and left central Wilson convolution coincide, so \(D^a K=K D^a\). The two different temporal placements therefore lead to \(D^a J_H\) and \(J_H D^a\), with the same coefficient proportional to \(\beta^{-1}\), where
\[
 J_H=K^{1/2}A_HK^{1/2}
 =X H^a \quad\hbox{or}\quad H^a X .
\]
Here \(H^a\) is the literal constant canonical pin; in the right channel \(A_H=A H^a\), in the left \(A_H=H^aA\). Fixed canonical spin, Grassmann-order and orientation factors remain common within each such pair; this statement does not equate the two pin channels. For example the forward mark before sliding is \((D^aK)A_HK\), and the backward mark is \(K A_H(D^aK)\). Taking a derivative at the source rather than at the step's target switches the sign on the kernel, and integration by parts switches it back on the operator. The correct result is not a difference of the two terms.

Since \([D^a,H^a]=0\), the central kinetic column is consequently a sum of \(\{D^a,X\}H^a\) or \(H^a\{D^a,X\}\), including both based spatial links. Apply the outer \(X^{1/2}\) factors of the full two-step polar equivalence exactly as in the donor note. No derivative of another source or coincident Berezin contact is covered by this disjoint identity. The sources remain on the same complete physical AP trace.

## Join the exact high mass transport before estimating

Let \(\delta_h X=[C,X]\) be the high scalar transport of *high_scalar_source_transport.md*, with \(C^\dagger=-C\). This derivative piece acts on the occurrence of \(X\) at the marked leaf and in each adjacent unmarked arc; \(H^a,D^a\) are fixed. In the two-step identity at each mass, the outer \(\delta_h X^{1/2}=[C,X^{1/2}]\) pieces cancel against their joined commutators. For the right-pin central term the complete remaining high response is
\[
 \delta_h\big(\{D,X\}H\big)-[C,\{D,X\}H]
 =\{[D,C],X\}H+\{D,X\}[H,C].
 \tag{1}
\]
For the left pin it is \([H,C]\{D,X\}+H\{[D,C],X\}\). These are literal matrix identities before bounding anything. If \(J=[D,C]\) then
\[
 \{J,X\}H=\{JH,X\}+J[X,H],\qquad
 H\{J,X\}=\{HJ,X\}+[H,X]J.
\]
By contrast the right standalone force component \([D,X]H\) gives
\[
 \delta_h([D,X]H)-[C,[D,X]H]
 =[JH,X]-J[H,X]+[D,X][H,C].
\]
Thus an external low gap exists for the first term of the *isolated force* decomposition, not for the first term of the actual forward/backward pair. In heated spectral coordinates \(X^{-1/2}\{Q,X\}X^{-1/2}\) has multiplier \(2\cosh(\xi_{ij}/2)\), while \(X^{-1/2}[Q,X]X^{-1/2}\) has multiplier \(-2\sinh(\xi_{ij}/2)\), where \(\xi_{ij}=\log(\lambda_i/\lambda_j)\). This is a statement about matrix entries, not a claim that the heated inverse is everywhere defined. Any suppression of (1) at low external gaps must exploit additional Wilson structure in the **signed sum** of its terms and the other original marks, rather than only the low-gap factor on an isolated commutator. This does not assert that (1) has any definite sign.

For the intermediate equal-colour factors in (1) one can first use the unprojected kinetic transfer and its unprojected mass derivative; the corresponding modular \(C\) commutes with gauge actions, and its restriction is exactly the physical \(C\). Each complete contracted sum is gauge invariant because \(D,H\) transform in the same adjoint representation at the source. Restrict after contraction; no intermediate charged partition or replacement of the signed physical normalization is made.

## No inverse kinetic operator is needed for the new local commutators

Let \(L_X=\log X\) and \(G=\partial_m L_X\) for the original real bare-mass derivative. Relative transfer bounds on the fixed mass cap give \(X'=X^{1/2}H_X X^{1/2}\), \(\|H_X\|\le M=O(V_s)\). Below one may subtract any scalar from \(G\): the off-resonant multiplier kills it. If \(Y=[D,X]\), let \(L_D\) majorize its \(X\)-relative form norm. The single-link donor supplies \(L_D=O(1+\beta)\), because the four plaquettes of that spatial link contribute \(O(\beta)\) and the canonical force from the two endpoint fermion block contributes \(O(1)\). The mixed form \([D,X']\) has relative norm \(L_{Dm}=O((1+\beta)V_s)\): in the triangular frame \(A=L L^\dagger\), \(A'=L H_0 L^\dagger\), its exact coefficient is
\[
 L^{-1}(D A')L^{-\dagger}=\Omega H_0+H_0\Omega^\dagger+D H_0,\qquad
 \Omega=L^{-1}DL .
\]
Use the same local canonical-force derivative and \(D H_0=O(1)\) from the differentiated \(b^{-1}\) at the two endpoints in *near_pole_spatial_sum_and_marked_mass_response.md*. The \(K^{1/2}L\) polar transfers these relative forms without inverting \(K\). For the canonical bare pin, the commutators \([H,X]\) and \([H,X']\) have relative bounds \(L_H=O(1)\), \(L_{Hm}=O(V_s)\). This follows by writing the left and right relative linear pins \(L^{-1}HL\), \(L^\dagger H L^{-\dagger}\), respectively; both are bounded by the native canonical CAR estimate, and \(H\) commutes with \(K\).

For \(P=D\) or \(H\), resolvent differentiation and the positive integral yield
\[
 \|[P,L_X]\|\le L_P,\qquad
 \|G\|\le M,\qquad
 \|[P,G]\|\le L_{Pm}+2 L_P M .
 \tag{2}
\]
Precisely \(G=\int_0^\infty R_s X' R_s\,ds\), where \(R_s=(X+s)^{-1}\), and the mixed commutator integral is
\[
 \int_0^\infty\!\big[
 R_s[P,X']R_s
 -R_s [P,X] R_s X' R_s
 -R_s X'R_s[P,X]R_s\big]\,ds .
\]
For either last term, between the outside \(R_s X^{1/2}\) one uses \(\|X R_s\|\le1\) and the two relative bounds. It is then bounded using \(\int_0^\infty R_s X R_s\,ds=I\) and Cauchy--Schwarz in \(s\). The same argument proves the first two inequalities. These are bounded forms even though \(L_X\) is unbounded. For \(D\), implement the derivative by the link's left or right translation, which commutes with \(K\); translated \(X\) remains relatively comparable to \(X\) in a fixed parameter neighborhood. To pass the resolvent differentiation to the bounded form, the small-\(s\) tail on any fixed vector is bounded by a fixed constant times \(\langle v,\epsilon(cX+\epsilon)^{-1}v\rangle\to0\) as \(\epsilon\downarrow0\) for some \(c>0\), and large-\(s\) tails are uniformly integrable by bounded \(X\). For the pin one can separately use the real and imaginary Hermitian combinations, or the displayed bounded resolvent commutator directly. At finite spatial lattice the central Wilson convolution is smoothing in each link, so \(DX\) and \(XD\) have bounded extensions; in fact the two factors are trace-class by the character coefficient decay. An independent coincident contact involving a differentiated pin is not estimated by this argument.

The very same \(C\) can be written
\[
 C=- f_\Lambda(\operatorname{ad}_{L_X})G,\quad
 f_\Lambda(\xi)=\frac{\chi(\xi/\Lambda)}{\xi}.
\]
Indeed \(G_{ij}=\xi_{ij}(H_X)_{ij}/[2\sinh(\xi_{ij}/2)]\), with the continuous value at \(\xi=0\). The scale-one multiplier and its derivative belong to \(H^1(\mathbb R)\), so \(\int|\widehat f_\Lambda(t)|\,dt=O(\Lambda^{-1})\) and \(\int |t||\widehat f_\Lambda(t)|\,dt=O(\Lambda^{-2})\). From (2), \(\|[P,e^{it L_X}]\|\le |t|L_P\). The modular Fourier representation therefore supplies
\[
 \|[P,C]\|
 \le C_\chi\left(\frac{L_{Pm}+2L_PM}{\Lambda}
                   +\frac{L_P M}{\Lambda^2}\right).
 \tag{3}
\]
For \(D\) the bounded commutator also preserves its domain, using closedness of the generator and the weak commutator form. The local constants in (3) retain the true fixed pin/force and suffice to give meaning to (1) at finite cutoff. The estimates are extensive through \(M=O(V_s)\); they give neither smallness at the original \(W\) scale nor an integrated mass slope.

The exact verifier includes a finite graded algebra fixture that
distinguishes these two multipliers at an exactly degenerate external
pair. With \(X=\operatorname{diag}(4,4,1)\otimes I_2\), let \(D\) be
a skew \(0\leftrightarrow2\) gauge matrix, \(C\) a skew
\(1\leftrightarrow2\) gauge matrix, and \(H=I_3\otimes\sigma_x\) odd
in the two-state pin space. Then \([H,X]=[H,C]=0\), \(C\) is entirely
off-resonant, and the low \(0\leftrightarrow1\) block of \([D,C]H\)
is nonzero. The standalone force joined contact vanishes in this
block while the time-paired response is eight times that block.
This is an algebra check, not a counterexample to a special
interacting Wilson-history cancellation.

## The based spatial pair is not a Gauss divergence

At the flat links, put the linear electric derivative at the spatial
edge midpoint. The outgoing and incoming members just derived have
the same kernel sign; the right-based derivative equals the
left-coordinate derivative at identity. Thus their based spatial
sum has factor \(2\cos(k_i/2)\) in spatial Fourier direction \(i\).
The linearized gauge generator at that vertex instead uses outgoing
minus incoming, because the link transforms by a gauge matrix on
the left and its inverse on the right. Its divergence factor is
\(2i\sin(k_i/2)\), up to an overall sign. For \(k\ne0\) along axis
\(j\), take the electric mode polarized along any \(i\ne j\):
it is in the transverse kernel of the linearized divergence, yet the
star factor of this actual paired electric direction is exactly two.
The bare Clifford tensor \(\sigma_{0i}\) is nonzero (invertible on
the four-component free spin space), so with a suitable pin of
opposite momentum the zero-total-momentum color-contracted linear
electric source retains this contribution. This flat-symbol statement
rules out interpreting the whole electric star at the source as a
Gauss divergence, not a claim about virtual spectral weight or about
possible cancellation against the magnetic mark in a given physical
Ward row.
