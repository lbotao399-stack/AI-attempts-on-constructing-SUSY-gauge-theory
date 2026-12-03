# Exact inverse-transfer cost for forward-dressed finite Peter–Weyl trials

The [deconvolved constant obstruction](WARD_CURRENT_TRIAL_INVERSE_FORM_OBSTRUCTION.md) does not apply to building trials **forward** as \(\psi=A^{1/2}\phi\) with \(\phi\) of finite Peter–Weyl degree. On the physical Hilbert space \(T=A^{1/2}K A^{1/2}=CC^\dagger\) with \(C=A^{1/2}K^{1/2}\) injective with dense range. Its polar decomposition gives the exact inverse-form identity
\[
 \|T^{-1/2}\psi\|^2=\|K^{-1/2}\phi\|^2,\qquad
 \|\psi\|^2=\langle\phi,A\phi\rangle .
\]
This is an actual form-domain result, not a boundedness assertion about \(T^{-1/2}\) on all physical states or a substitution of an approximate transfer. With the native padded \(J_\chi=A^{1/2}K L_\chi K A^{1/2}\), the corresponding matrix entry between these trials is the \(A K L_\chi K A\) form.

For the normalized SU(2) convolution in each link, the eigenvalue at spin \(n/2\) is \(\lambda_n=I_{n+1}(\beta)/I_1(\beta)\), by the character integral and the Bessel recurrence. For \(k\ge1\), \(r_k=I_{k+1}/I_k\le1\) (it is the mean \(\cos\theta\) in the positive integral representation with weight \(\sin^{2k}\theta\,e^{\beta\cos\theta}\)). The recurrence \(I_k-I_{k+2}=2(k+1)I_{k+1}/\beta\) implies \(r_k\ge\beta/(\beta+2(k+1))\). Therefore
\[
 -\log\lambda_n\le\min\{n(n+3)/\beta,\ n\log(1+2(n+1)/\beta)\}.
\]
If the doubled spins are \(\le C\log\beta\) outside a fixed collar and \(\le\beta^a\) on the collar, the normalized product kinetic inverse on this cap costs at most \(\exp[O(V(\log\beta)^2/\beta+\beta^a\log\beta)]\), \(V=N^3\). Apply the bound to the physical projected coefficients; the product kinetic operator and site gauge projection commute. This permits higher spin on finitely many marked links without paying that rate at the full spatial volume. For multiple trials the exact norm/inverse-form comparison is for the generalized Gram matrices with entries \(\langle\phi_i,A\phi_j\rangle\) and \(\langle\phi_i,K^{-1}\phi_j\rangle\).

The kinetic cost is now separate from the genuinely missing quantitative lower overlap in \(A K L_\chi K A\) and lower norm in the original \(A\) metric. Unpadded overlap and finite spin before an inverse gauge weight did not resolve either normalization; this forward construction only controls the inverse-form side.

## Domain-free relative commutator sufficient test

There is an alternative that does not use inverse-form vectors. For \(3\le k\le N-5\), \(J=J_\chi\), set \(a=(N-k-4)/2\), \(b=(k-2)/2\),
\[
 M=T^a(TJ)T^b,\qquad E_s=T^a(JT-sTJ)T^b,\quad s>0 .
\]
In the original unequal-arc expression \(\|M\|_{\rm HS}^2=N^3Z C(k)\). Under its normalized spectral weights, \(\|E_s\|_{\rm HS}^2/\|M\|_{\rm HS}^2\) is exactly the expectation of \((\lambda_{\rm right}/\lambda_{\rm left}-s)^2\). Also \(C(t)/C(k)\) for a later disjoint clock is the expectation of that eigenvalue ratio to the power \(t-k\). For \(0<r<s\), discard ratios below \(r\) and use Chebyshev to get
\[
 C(t)\ge C(k)\,r^{t-k}\left[1-\frac{\|E_s\|_{\rm HS}^2}{(s-r)^2\|M\|_{\rm HS}^2}\right]_+ .
\]
In particular \(s=1\), \(\epsilon=\|E_1\|_{\rm HS}/\|M\|_{\rm HS}<1/4\), \(r=1-2\epsilon\) gives \(C(t)\ge(3/4) C(k)e^{-4\epsilon(t-k)}\) (zero error by the limit \(\epsilon\downarrow0\)). The exact square uses \(C(k+2)-2s C(k+1)+s^2 C(k)\). A polynomial short-clock lower bound and \(\epsilon=O(\log N/N)\) would retain a polynomial lower bound at \(t=N/3\). This is a sufficient test **at the actual propagated-current normalization**, with only nonnegative powers of \(T\); no claim is made that its relative commutator estimate holds.

For evaluation directly on the native source core,
\[
 JT-sTJ=A^{1/2}K(L_\chi K A-sA K L_\chi)K A^{1/2}.
\]
At \(s=1\) the inner operator is \([L_\chi,K]A+K[L_\chi,A]+[K,A]L_\chi\). In \(L_\chi=A_B+(2/\beta)\sum\{X,H\}\) one has \([X,K]=0\); the electric contribution to \([L_\chi,A]\) is \((2/\beta)\sum(\{X,[H,A]\}+\{[X,A],H\})\). The latter commutator differentiates the actual Wilson density and coherent Fock factor; it is a source contact, not a removable vacuum normalization. The padded identity concerns the complete original mark.
