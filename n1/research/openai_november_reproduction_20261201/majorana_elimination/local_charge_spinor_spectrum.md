# The local charge spinor on both physical time arcs

Take the original signed Gauss trace, mass cap, transfer $X$, fixed-lag reading $C_N(R;O)$ and flat temporal contractions $A(R),B(R)$ of the [charge calculation](local_gauss_charge_spectrum.md). In the notation of the [local spinor construction](../continuum/LOCAL_ODD_NATIVE_PARITY_REDUCTION.md), $O_s$ contracts the canonical annihilator in spin row $s$ with the onsite adjoint matter charge using the native invariant color pairing. It transforms as the spatial spin doublet $G_1$. Its real Hermitian components have the form $O_s+O_s^\dagger$. Also take the original [single-site involution](../continuum/X3_NATIVE_CUBIC_PARITY_COMPARISON.md) $W=i\gamma_1\gamma_2\gamma_3$, where $\gamma_i=c_i+c_i^\dagger$ in three orthonormal colors for one real spin row. Both are individually invariant at the color root. All spatial momenta enter their local correlations.

## The two spinor orientations

Each nonzero term of $O_s$ contains two annihilation rows and one creation row, all in distinct colors because the adjoint tensor is antisymmetric. Every within-vertex contraction vanishes. At the same spatial root the unequal-time anomalous contraction also vanishes, as its Brillouin integrand is odd. Each surviving contraction between the vertices is diagonal in spin and color and gives $A(R)$ for the occupied orientation or $B(R)$ for the hole orientation. Thus the two adjoint orderings are multiples of $A(R)^2B(R)$ and $A(R)B(R)^2$ with the same coefficient, the squared norm of the antisymmetrized coefficient tensor. At lag zero their sum per spin row is $18n(1-n)$ by spin symmetry and the exact contact $\sum_{s\ {\rm spin\ rows}}\{O_s,O_s^\dagger\}=3\rho_x^2$. Since $A(0)=n$, $B(0)=1-n$, the coefficient is $18$. One can also order the two annihilation labels. For the same-spin term there are three ordered-color monomials of magnitude two, contributing twelve; the other-spin term has six monomials of magnitude one. For $W$ there is precisely one contraction in each color, with their product positive by $W^2=1$. Consequently on every subsequence $m_N\to m_*$,
$$
 \begin{aligned}
 \lim_N C_N(R;O_s+O_s^\dagger)&=18A(R)B(R)[A(R)+B(R)],\\
 \lim_N C_N(R;W)&=[A(R)+B(R)]^3 .
 \end{aligned}                                                       \tag{1}
$$
This follows by applying the two-cut identity and the fixed-lag comparison to the ordered canonical polynomials. The observable is the canonical charge spinor itself. No identification with a single Grassmann monomial at the spatial cut is required.

At $m_*=0$, $R^3 A(R), R^3 B(R)\to1/(2\pi^2)$. With refinement taken first,
$$
 \lim_{R\to\infty}R^9\lim_N C_N(R;O_s+O_s^\dagger)=\frac{9}{2\pi^6},
 \qquad
 \lim_{R\to\infty}R^9\lim_N C_N(R;W)=\frac{1}{\pi^6}.             \tag{2}
$$
For either Hermitian observable the measure of absolute transfer gaps has the kernel and weak-limit argument of the [charge proof](local_gauss_charge_spectrum.md). Its mass at zero in the limit is zero by (2). Its mass on $[0,h]$ divided by $h^9$ tends to the corresponding coefficient in (2) divided by $9!$ by the positive Laplace-transform Tauberian theorem.

## Nonzero limiting bare mass

Put $a=1+m_*$ and $E_0=|\log a|$ in the original flat dispersion. If $w_i=1-\cos p_i$ and $b=a+\sum_{i\ {\rm spatial\ axes}}w_i$, then
$$
 2b(\cosh E_p-\cosh E_0)
 =(a+2-a^{-1})(b-a)+(b-a)^2-\sum_{i\ {\rm spatial\ axes}} w_i^2 .
$$
The first coefficient is positive in the cap, and the last two terms combined are nonnegative. Thus the unique minimum is at $p=0$. At fixed $m_*\ne0$ define $\kappa=(a^2+2a-1)/(4a^2\sinh E_0)>0$. Taylor expansion of the original symbol gives
$$
 E_p=E_0+\kappa |p|^2+O(|p|^4),\qquad
 \min(n_p,1-n_p)=\frac{|p|^2}{4a^2\sinh^2E_0}+O(|p|^4).
$$
The second formula uses $1-(\Delta_p/\sinh E_p)^2=d(p)/(b^2\sinh^2E_p)$. With $L=(4\pi\kappa)^{-3/2}$ the Gaussian integral gives
$$
 \begin{aligned}
 \lim_{R\to\infty} e^{3E_0R}R^{9/2}\lim_N C_N(R;W)&=L^3,\\
 \lim_{R\to\infty} e^{3E_0R}R^{11/2}\lim_N C_N(R;O_s+O_s^\dagger)
   &=\frac{27L^3}{4\kappa a^2\sinh^2 E_0}.
 \end{aligned}                                                       \tag{3}
$$
Indeed the small orientation has one extra Gaussian factor with mean $|p|^2=3/(2\kappa R)$ at leading order, while the large orientation and their sum both have leading coefficient $L$. Both limiting spectral measures therefore begin at $3E_0$. The loss of one power in the spinor is an effect of its two distinct occupation orientations.

## Physical clock and parity partitions

For any bounded Hermitian canonical $O$ considered above, $C_N(t;O)$ for real $0\le t\le N$ is a sum of positive exponentials in $t$ and is symmetric under $t\mapsto N-t$. Its endpoint value is at most $\|O\|^2$. For fixed integer $R$ and $R+1\le d\le N/2$, convexity of its logarithm gives
$$
 C_N(d;O)\ \ge\ C_N(R;O)
 \left[\frac{C_N(R+1;O)}{C_N(R;O)}\right]^{d-R}.
$$
Take $d=N/3$ and first let $N\to\infty$. At every sequence $m_N\to0$ in the cap the ratios of the fixed-lag limiting readings tend to one by (2). Hence
$$
 \lim_N \frac{\log C_N(N/3;O_s+O_s^\dagger)}{N}
 =\lim_N \frac{\log C_N(N/3;W)}{N}=0 .                             \tag{4}
$$
The same holds at $N/2$ by the same argument and for each of the two adjoint spinor pairings separately (each is log convex, with both endpoints bounded). At $m_N\to m_*\ne0$ equation (3) gives a lower limit at $N/3$ of at least $-E_0$ for the Hermitian readings. Equation (4) includes bare masses of order $-1/\log N$. It leaves the polynomial lower bound in the shrinking physical energy window open.

There is also a consequence for the two original parity sectors. Let $Z_+,Z_-$ be the restrictions of $\operatorname{Tr}X^N$ to even and odd Fock parity. At the midpoint the two off-diagonal blocks of $W$ contribute equally. Trace Cauchy–Schwarz and $\|W\|=1$ give
$$
  C_N(N/2;W)\le 2\sqrt{Z_+Z_-}/Z,\qquad
  \min(Z_+,Z_-)/Z\ge C_N(N/2;W)^2/4.
$$
Thus along every $m_N\to0$ the free-energy difference per thermal period satisfies $N^{-1}|\log(Z_+/Z_-)|\to0$. This controls the exponential rate and allows a subexponential imbalance. Equations (1)–(4) supply an all-momenta local odd norm. The common physical massless Ward trajectory, the original clover-current wedge at its negative endpoint and the renormalized odd continuum norm remain open.

Li Botao, human operator. OpenAI Codex, Wilson–Majorana B08/C14 on [b1334f26](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/b1334f26f8d091958b4852ff2341197471719346). Distinct OpenAI Codex AI review by transfer_review of both Wick coefficients, cubic ranks, threshold and massless clock argument. [Exact finite replay](check_local_gauss_charge.py)
