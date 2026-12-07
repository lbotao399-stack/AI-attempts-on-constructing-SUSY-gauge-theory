# Native later-width retained kernel: vanishing row tail with no unmarked pivot gap

Fix any actual finite ternary width b independent of N, literal positive Gaussian A=D+αP with P=Q†Q, QQ†=I, α>0, full AP and original collar, original β=4 log N. Let μ_A denote the unchanged positive body law normalized by \(Z_A\); invertible pivot holds μ_A-almost surely by definition of body weight. The actual retained compression is \(M=QA^{-1}Q^\dagger\), with the fixed original \(1/b\) source dilation to be inserted on both kernels if needed. Define the auxiliary approximant \(M_\delta=Q(A+\delta I)^{-1}Q^\dagger\) on the **same** gauge history. No change to law, original M, or original contacts is made in the comparison.

## Exact few-slot rank estimate

Accretivity \(\Re A=D^\dagger D+\alpha P\) gives \(\|M\|,\|M_\delta\|\le\alpha^{-1}\): pair \((A+\delta I)u=Q^\dagger v\) with u and use \(\alpha\|Qu\|^2\le\|Qu\|\|v\|\). The same proof applies at δ=0 when A is invertible. Let \(r_A(t)\) count complex singular slots of A at most t. The exact resolvent difference is \(\delta Q A^{-1}(A+\delta I)^{-1}Q^\dagger\). Split each inverse by its own singular decomposition at threshold t. Terms with the first low part have combined rank at most \(r_A(t)\); the term with first high and second low has rank at most \(r_A(t+\delta)\), by singular-value perturbation of A. The remaining high–high term has operator norm at most \(\delta/t^2\). Singular-value rank interlacing plus the norm bound on the actual difference give
\[
 {1\over V_c}\|M-M_\delta\|_{\mathrm{HS}}^2
 \le C_b\left({r_A(t+\delta)\over V}+{\delta^2\over t^4}\right)
\]
with b fixed and \(V_c=V/b^4\). No condition number of the full pivot occurs.

## Native count supply and genuinely normalized expectation

On the span of right singular vectors of A with singular value ≤s, all vectors obey \(\|D u\|^2\le \Re\langle u,A u\rangle\le s\|u\|^2\). Thus by exact Hermitian min–max \(r_A(s)\le n_D(\sqrt{s})\). The [covariant native physical CLR count](OVERLAP_NATIVE_CURVATURE_CLR_AND_MASS_PRESSURE.md) applies on the entire actual collar and yields \(r_A(s)\le C(1+Vs^2+S)\) for s≤1. Use exact maximal-tree gauge to improve the fixed-b near-identity anchor: all tree links become identity, the remaining \(3V+1\) independent Haar coordinates are restricted to \(c_b/\sqrt\beta\), and the native comparison pivot remains uniformly invertible. This gives \(\log Z_A(\beta)\ge-(9/2)V\log\beta-C_bV-O(\log\beta)\). The upper at \(\beta/2\) uses \(\sup p_A\le C_b^V\) times the [pure axial upper](c15_axial_pressure_and_local_source_1942.md), i.e. \(\log Z_A(\beta/2)\le -(9/2)(V-V/N)\log\beta+C_bV\). The actual positive law and convexity in β give \(E_{\mu_A} S/V\le C_b/\beta\) at β=4logN. This pressure argument only varies Wilson coupling and does not require an even-torus chessboard or new gauge law. With \(t=\beta^{-1/2}\), \(\delta=\beta^{-3/2}\) one gets the body-averaged retained approximation error
\[
 E_{\mu_A}\big[V_c^{-1}\|M-M_\delta\|_{\mathrm{HS}}^2\big]
 \le C_b\,{1\over\beta}.
\]
The coarse cell law and rows are equivariant under the literal block translations, with any AP wrap a harmless unitary phase for squared rows; otherwise one can state this as the spatially averaged row result. No assertion of a uniform estimate across unrelated residue classes is needed.

The true A is exponentially local on the full collar with fixed-b constants. Weighted conjugation by a Lipschitz potential of slope \(c_b\delta\), followed by the accretive inverse bound \(\|(A+\delta I)^{-1}\|\le\delta^{-1}\), gives exponentially decaying \(M_\delta(x,y)\) with rate \(c_b\delta\). Summing its squared row beyond \(R=\beta^{3/2}(\log\beta)^2\) (in fine or coarse distances differing by fixed b) gives a remainder smaller than any power of β. Hence the actual retained M has averaged native squared row tail beyond this subphysical radius \(O_b(1/\beta)\). This is locality of a retained kernel in **row mean square** under the original positive terminal law, and explicitly bypasses the positive-support near-singular pointwise obstruction. It says neither pointwise locality of the unregularized inverse nor static covariance, full Ward source matching, or a signed ratio bound.

## Controlled extension if a source factor is actually in energy form

For a uniformly bounded F such that the actual matrix insertion is \(L=E^\dagger F E\), \(E:u\mapsto(Du,\sqrt{\alpha}\,Qu)\), the native \(\Re A=E^\dagger E\) gives uniform energy-leg bounds for \(EA^{-1}Q^\dagger\) and \(QA^{-1}E^\dagger\) (the second using A†), and similarly with δ. Therefore \(QA^{-1} L A^{-1}Q^\dagger\) is uniformly bounded. Compare to both shifted inverses by expanding the difference into two resolvent terms, isolate low-SVD terms exactly as above, and use the bounded opposite energy legs. The averaged rank estimate persists up to fixed bounded F norms. If such an L is also actually local it has the analogous approximant kernel tail. The entrywise original Ward/mass and general source contacts have **not** been identified with this factorization; this conditional result cannot be counted as their estimate.

For the actual block-constant axial multiplication \(X=\gamma_5 g\), one has \(XP=PX\), \(QX=X_c Q\), so the complete algebraic anticommutator insertion reduces exactly to a polynomial of the retained compression:
\[
 QA^{-1}\{D,X\}A^{-1}Q^\dagger
 =\{M,X_c\}-2\alpha M X_c M .
\]
Indeed replace \(\{D,X\}=\{A,X\}-2\alpha PX\) and cancel the inverse on the appropriate side. Replacing M by the explicitly constructed \(M_\delta\) in this polynomial is a local approximation in the same normalized row \(L^2\) estimate for bounded block-constant g, by uniform retained operator bounds and the ideal property of Hilbert–Schmidt norm. It is not the literal insertion with both inverses mass-shifted: that object has an extra term \(-2\delta Q(A+\delta)^{-1}X(A+\delta)^{-1}Q^\dagger\). In particular neither \([D,g]\) alone nor the unmodified mass insertion \(I-D\) follows from this anticommutator identity.
