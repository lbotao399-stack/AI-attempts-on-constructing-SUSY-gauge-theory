# Native magnetogluino contact floor and one-step dissipation at strict subpole masses

Use the original positive physical AP transfer \(T\), gauge projection and signed \(Z_N=\operatorname{Tr}T^N\) at \(\beta=4\log N\). This note concerns the original relative normalization and the strict strip \(-b/\beta\le m\le0\), fixed \(0<b<b_{\rm pole}\), within the physical bare cap for all sufficiently large \(N\). The signed strip and compensating lift are those of [the all-period comparison](../majorana_elimination/all_period_subpole_conditional_boxes.md) at its verified input afe14cfd98714b2128ecf5cff4926120d0a760da.

Let \(F(U)=F_{12}^{\rm clover}(U,x)\) be the magnetic clover at a fixed site on one physical time slice. It is the imaginary quaternion average over four oriented unit plaquettes, using the same normalization on each leaf. Contract it with one fixed unit spin row and the native coherent Majorana slice field; equivalently use the Hermitian odd sum \(O=a(f)+a(f)^\dagger\) of the coherent annihilation insertion and its actual adjoint, where \(f\) is the clover color vector supported at \(x\), including its unit spin row. The local spin/color contraction is gauge invariant. More generally take \(f_s=e^{-sL_{\rm sp}(U)}f\) and \(O_s=a(f_s)+a(f_s)^\dagger\), with the original spatial covariant Laplacian and \(s=O(\log N)\) nonnegative. Spatial heat involves no change of vacuum or temporal seam. Write
\[
 C_s(j)=Z_N^{-1}\operatorname{Tr}_{\rm phys}(T^{N-j}O_sT^jO_s),
 \qquad 0\le j\le N.
\]
The contact at \(j=0\) is the actual completed operator product, not the bare coincident Grassmann product. The [native coherent slice CAR](AP_NATIVE_EQUAL_TIME_CAR_CONTACT.md) gives
\[
 C_s(0)=\mathbb E^{\rm AP}_{\rm slice}
        [f_s^\dagger((1+m)I+W_{\rm sp})^{-1}f_s] .
\]
Indeed the same-type terms square to zero and only the mixed anticommutator remains. Gauge functions on this slice commute with the chosen coherent fermion maps, so the CAR extends to their coefficients by linearity and bounded approximation. The pointwise CAR value is scalar in Fock space, so its trace is exactly the original signed AP expectation of that gauge multiplication observable. Although the gauge path integral is signed, use inequalities of scalar gauge functions only on the donor's positive unmarked event, not over the signed exceptional complement.

## An inverse-stiffness floor in the true signed AP slice law

Choose a boundary link \(q\) belonging to exactly one of the four clover leaves. Freeze the other links when differentiating in this variable only. As smooth functions on the fundamental round \(S^3\) with normalized Haar measure, the link-dependent pure Wilson log weight and the clover take the forms
\[
 w(q)=\lambda\cdot q,\qquad F(q)=h+\tfrac14 PRq,
 \qquad |\lambda|\le6\beta,
\]
where \(R\) is an orthogonal quaternion translation, possibly composed with inversion, and \(P\) projects onto the three imaginary coordinates. These formulas are global on the sphere. In particular \(\Delta w=-3w\), \(|\nabla w|\le6\beta\), \(\Delta F=-3(F-h)\) and
\[
 \sum_{a=1}^3|\nabla F_a|^2=(3-|PRq|^2)/16\ge1/8 .
\]
All constants in \(F,\Delta F,\nabla F\) are bounded independently of the exterior.

Denote by \(\mathcal G\) the no-mark event of the positive adaptive lift in the all-period comparison, and write \(\langle A\rangle_{\mathcal G}=Z_N^{-1}\int_{\mathcal G} Wp\, A\) for its positive subprobability expectation in the original law; \(W\) is the original pure Wilson weight and \(p\) the oriented Pfaffian. It has total mass \(1+O(e^{-c\beta^2})\). On \(\mathcal G\) the donor's uniformly bounded site entries of the Wilson inverse give \(|\nabla\log p|\le C\) on this link by the finite rank of a link derivative and the exact log-Pfaffian trace. In fact the donor's inverse estimate there uses \(A=0\), since the unmarked local box floors suffice. On the complement, use no log derivative. Each component of \(\nabla p\) is a finite linear combination of native two-row Pfaffian cofactors with bounded coefficients, by the Grassmann derivative of a single link in the original skew precision. The donor's exceptional marked estimate (its comparison for the original complementary mass and finitely marked normalized absolute cofactor integrals) gives
\[
 Z_N^{-1}\int_{\mathcal G^c}W\bigl(|p|+|\nabla p|\bigr)
 =O(e^{-c'\beta^2}),
\]
absorbing any fixed power of \(\beta\). This follows from the donor's degree-uniform pointwise marked lift bound and its exponentially small complementary exponential moment; at fixed degree two there are only boundedly many local coordinate entries. No derivative of the marking indicators is taken.

Haar integration by parts is performed on the **whole** smooth signed original numerator. Testing first with \(w\), and only afterwards splitting its terms into \(\mathcal G\) and \(\mathcal G^c\), gives
\[
 Z_N^{-1}\int Wp|\nabla w|^2
 =3Z_N^{-1}\int Wp\, w-Z_N^{-1}\int W\,\nabla w\cdot\nabla p .
\]
The right side has magnitude at most \(C\beta\), using the uniform \(6\beta\) bounds, the good-event logarithmic derivative, and the exceptional estimate. This implies \(\langle|\nabla w|^2\rangle_{\mathcal G}\le C'\beta\). Now Haar integrate \(\operatorname{div}(F_a\nabla F_a\, Wp)\) and sum over \(a\). The positive good-event left contribution is at least \((1/8)\langle1\rangle_{\mathcal G}\). All exceptional terms are \(O(e^{-c''\beta^2})\), and the remaining terms are bounded using Cauchy **only on \(\mathcal G\)**. Explicitly the \(\Delta F_a\) and logarithmic Pfaffian terms are bounded by \(C\langle |F|^2\rangle_{\mathcal G}^{1/2}\), and the Wilson term by \(C\langle |F|^2\rangle_{\mathcal G}^{1/2}\langle|\nabla w|^2\rangle_{\mathcal G}^{1/2}\). Thus
\[
 \langle |F|^2\rangle_{\mathcal G}\gtrsim\beta^{-1}.
\]
The original bounded gauge-only squared clover expectation has the same floor because its signed exceptional absolute error is superpolynomially small.

Apply \(0\preceq W_{\rm sp}\preceq6I\), \(L_{\rm sp}=2W_{\rm sp}\), to the nonnegative scalar CAR functional on \(\mathcal G\): pointwise \(f_s^\dagger b^{-1}f_s\ge \frac17 e^{-24s}|F|^2\) when \(m\le0\). This functional has a uniform upper bound on the entire path space since \(m>-1/2\), spatial heat is contractive, and \(F\) is bounded. The actual signed CAR expectation therefore satisfies
\[
 C_s(0)\ \ge\ c\beta^{-1} e^{-24s} - O(e^{-c'\beta^2})
 \ \ge\ c'\beta^{-1}e^{-24s}\qquad\text{for }0\le s=O(\log N).
\tag{1}
\]
This estimate involves the true signed AP ensemble, not a division by a configuration Pfaffian or a lower bound on the Pfaffian everywhere. The \(s=0\) contact lower bound is of inverse-stiffness size. It gives a polynomial-scale floor for \(s=O(\log N)\) but not physical \(s\asymp N^2\), where the deterministic heat loss is too large.

## Native one-clock commutator obstruction and a converse test

For Hermitian \(O_s\) the spectral coefficients \(|(O_s)_{ij}|^2\) in the positive transfer expansion are nonnegative. Hence \(C_s(j)=C_s(N-j)\) and \(C_s\) is log-convex at the integer clocks. At \(t=\lfloor N/3\rfloor\), both operator insertions are separated; the original coherent source rule uses a finite sum of signed degree-two coefficients with separation at least \(t-O(1)\). The heat is only spatial: entrywise covariant heat has scalar stochastic majorant, and the clover is bounded. Thus the signed matching theorem gives
\[
 C_s(t)\le C N^p e^{-cN/\log N}.
\]
The scale constants absorb any fixed spatial normalization. Combining log convexity \(C_s(t)\ge C_s(0)(C_s(1)/C_s(0))^t\) with (1) implies
\[
 C_s(0)-C_s(1)\ \ge\ \frac{c'}{\log N}\,C_s(0)
\tag{3}
\]
on every fixed strict strip, for large \(N\). If \(C_s(1)=0\) the conclusion is immediate. There is an exact operator identity for the same numerator, with no additional vacuum:
\[
 2Z_N[C_s(0)-C_s(1)]
 =\sum_{k=0}^{N-2}
 \|T^{(N-2-k)/2}[T,O_s]T^{k/2}\|_{\rm HS}^2 .
\]
For eigenvalues \(a,b\) the elementary equality is
\((a-b)(a^{N-1}-b^{N-1})=(a-b)^2\sum_{k=0}^{N-2}a^{N-2-k}b^k\); symmetrizing the two clocks gives the factor two. Even when \(T\) has a zero eigenvalue the integer spectral polynomial and termwise formula assign the genuine zero-power identity at its endpoint. Finite positive-power trace and the bounded source make these sums meaningful.

Conversely on any prospective trajectory where the original coarse source is controlled in the same coherent convention, a certified \(C_s(0)\ge d N^{-p}\), \(C_s(0)-C_s(1)\le K C_s(0)/N\) gives a lower bound \(N^p C_s(t)\ge d(1-K/N)^t\) at \(t\asymp N\), bounded away from zero. This is an actual AP magnetogluino transport test using two native clocks; (3) forbids it strictly below the subpole coefficient. It is not an interacting continuum limit, a proof of a bounded physical odd spectrum beyond the strip, or a Ward score change. The one-clock small loss outside the strip remains unevaluated.

[Exact local replay](check_ap_native_odd_contact_dissipation.mjs).
