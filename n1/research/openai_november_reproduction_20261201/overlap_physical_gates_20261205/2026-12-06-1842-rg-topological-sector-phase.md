# Fixed topological patch: the original microscopic complex Pf phase

Use the canonical even AP four-torus, literal identity reference \(D_0\), and a cap-admitted history \(D\) differing only on a bounded finite link patch of bounded diameter. Keep the native overlap mass \(D_z=zI+(1-z)D\) and exact Pf orientation. Bilateral Wilson sign locality gives \(C(D-D_0)=W L W\) with exponentially decaying scalar \(W\) about the patch and \(\|L\|\le C\), without an interpolated Wilson gap. Write \(p_U(z)=\operatorname{Pf}(CD_z)\), \(p_0(z)=\operatorname{Pf}(CD_{0,z})\), and
\[
F_U(z)=p_U(z)/p_0(z)=
\frac{\operatorname{Pf}\begin{pmatrix}G_z&I\\-I&L\end{pmatrix}}
{\operatorname{Pf}\begin{pmatrix}G_z&I\\-I&0\end{pmatrix}},
\qquad
G_z=(1-z)W(CD_{0,z})^{-1}W.
\]
This exact skew Schur identity extends through native Pf zeros and never divides by the interacting Pf. The block denominator is a constant unit sign. For skew \(G\), the block polynomial \(\mathcal F_L(G)\) has absolute value at most \(\exp(\|G\|_1\|L\|/2)\) by squaring and using the determinant inequality; thus bounded-order trace-norm Fréchet derivatives are bounded uniformly on fixed trace-norm balls (Cauchy in auxiliary directions).

At the identity flat AP history put \(K=D_0^{-1}-I\). On momentum blocks it is anti-Hermitian, odd in \(p\), with scalar \(K(p)^2\), and \(\|K(p)\|\le C/|p|\). The actual even AP frequency grid has exact \(p\leftrightarrow-p\). Before the spatial sandwich and onsite \(C^{-1}\) take the even and odd parts of \(T_z=(1-z)(I+K)(I+zK)^{-1}\):
\[
T_{\rm e}=I+K+z^2(I+K)(K+K^2)+
z^4\frac{K^3+2K^4+K^5}{1-z^2K^2},\quad
T_{\rm o}=-z(I+K)^2-z^3\frac{(I+K)^2K^2}{1-z^2K^2}.
\]
For \( |\arg z|\le\pi/4\), \(|1-z^2K^2|\ge1\) on each flat momentum; the \(-z\) expressions are also valid since the same squared denominator is nonzero. In \(T_{\rm e}\) the odd \(K^5\) Fourier contribution acquires a factor \(|\sin(p\cdot(x-y))|\le C|p|d(x,y)\) by pairing opposite momenta (use closest site displacement and AP sign). It therefore costs \(C d(x,y)\log(2+N)\) per block, as does the even \(K^4\) term without the distance factor. Other powers have finite free sums. The corresponding odd remainder needs only powers through 4 and costs the same log. The weighted sums of \(W_x W_y(1+d(x,y))\) are bounded for the fixed patch diameter. Thus in trace norm \(G_{\rm e}=G_0+z^2G_2+O(z^4\log(2+N))\) and \(G_{\rm o}=zG_1+O(z^3\log(2+N))\), with \(G_0,G_1,G_2\) uniformly bounded. Here \(G_0,G_1,G_2\) are weighted flat coefficients, not interacting source matrices.

The overlap chiral/Kramers spectral pairing and index divisible by four give even Pf mass polynomials in this convention: each nonzero, non-unit nonreal pair of Kramers modes contributes \(h+(1-h)z^2\); \(h_{\rm ker}\) complex zero modes contribute \(z^{h_{\rm ker}/2}\), with \(h_{\rm ker}\equiv0\pmod4\). In particular \(F_U(z)\) is even. Average \(\mathcal F_L(G_{\rm e}+G_{\rm o})\) and \(\mathcal F_L(G_{\rm e}-G_{\rm o})\). Cauchy Taylor expansion cancels odd powers of \(G_{\rm o}\); their quadratic term differs from the \(z^2\) term by \(O(z^4\log(2+N))\), and fourth-order remainder is \(O(z^4)\). The even term has the same \(O(z^4\log(2+N))\) error. Hence uniformly at \(|z|\le C/N\) in the sector,
\[
F_U(z)=F_U(0)+z^2A_U+O(z^4\log(2+N)).
\]
No cutoff-uniform complex disc across the flat imaginary poles or assumption that the patch is probable was used.

If the actual history has exactly four complex zero modes, \(F_U(0)=0\), and \(A_U=\lim_{s\downarrow0} p_U(s)/(s^2p_0(s))>0\) at fixed cutoff, by the exact spectral product. On any native class with a cutoff-uniform lower bound \(A_U\ge a>0\), for \(z^2=(m^2+i\mu^2)/(1+i\mu^2)\) and \(\mu=c/N,m=d/N\), the original k=2 Pf phase differs from the fixed reference plus \(2\arg z\) by \(O(N^{-2}\log N)\). This yields \(O(N^{-4}\log^2N)\) attenuation after one deterministic sector phase, weighted by the true absolute-mark normalizer for any unchanged real signed mark. The real-mass bridge \(L,T\) shifts equal the corresponding deterministic combinations of \(2\log m_j\), with \(O(N^{-2}\log N)\) remainder, since each coefficient sum is zero and cancels \(\log A_U\). A uniform reduced lower margin has not been proved here; it is distinct from the invertible-history Birman–Schwinger margin, which is impossible in this sector.

There is a two-sector obstruction to using one deterministic phase on both classes. On invertible patches with the previously proved native localized inverse margin, the phase relative to flat is \(O(N^{-2})\). The four-zero class described above differs by \(2\arg z\), approaching \(\arctan(c^2/d^2)\) (or \(\pi/2\) for \(d=0\)). For a common nonnegative mark with k=2 positive weights \(w_0,w_4\) restricted to these classes, the maximal one-phase real part has unavoidable loss at least
\[
\frac{w_0w_4}{w_0+w_4}(1-\cos(2\arg z))-O((w_0+w_4)N^{-2}\log N).
\]
Indeed replace the phase by its clustered values with the triangle error, then use \(u-|w_0+w_4e^{i\theta}|=2w_0w_4(1-\cos\theta)/(u+|w_0+w_4e^{i\theta}|)\), \(u=w_0+w_4\). There is no claim that either class has large relative weight under the actual ambient law. This is a signed absolute upper estimate per sector and a positive-mark attenuation lower estimate for their mixture, not signed denominator control or extra score.
