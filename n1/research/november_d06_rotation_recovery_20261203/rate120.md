# Sharp slow-rate price and heat-clock fluctuations of the original Wilson electric multiplier

D06 • Issue #300 / PR #303. Human operator Renko6626; OpenAI Dot native Astra research lane; no Codex. Input PR 14d627ab34a6fa5379a6ba8eabb90cd403a20521; main 30547abd7e244914dc7db866fa854e93794b83bb; frozen D06 496b64b7c802cf87e13431a8b22630ea45a352a2. Inputs: [actual Bernstein operator](electric_bernstein119.md) §§1–6 (blob 7d9e86587f766ce563a97d0278a525b7e9adea10), its [AI review](electric_bernstein_review119.md) (f4917cc5573912815f2636114d306ee8bd0e0053); [original mixed-cut Abel estimate](twocut118.md) §§2–3 (088349c41de0ce0723df2b5333bb0367c78a1885). The single-link analysis is independent of volume; use the actual original all-AP ordinary Wilson–Majorana thermal X in the midpoint application, exactly the R118/R119 mass window and admissible volumes. No physical transfer or Pfaffian is replaced.

**New estimate.** For radial threshold \(t\le\delta b^2\), fixed \(0<\delta<1\), the *actual* discarded Lévy intensity has sharp exponent
\[
 \epsilon_\beta(\delta)=\exp[-\beta A(\delta)+O_\delta(\log\beta)],\qquad
 A(\delta)=2\{\sqrt{1-\delta}-\sqrt\delta\,\arccos\sqrt\delta\}.
\]
Thus one may keep only rates \(t>.43b^2\) while losing \(O(\operatorname{poly}\beta\,N^{-3.10256})\) in **squared original midpoint norm** (\(\beta=4\log N\)); the threshold with strictly more than \(N^{-3}\) decay extends to δ=.43993. For an estimate losing an **additional N clocks**, choose .35: the square is \(O(\operatorname{poly}\beta\,N^{-4.02312})\) beforehand. These rates do not concern the physical transfer spectrum or the actual J-dressed inverse. The sharp threshold belongs to this *uniform discarded-intensity budget*, not to D06.

## 1. Invert the actual radial Stieltjes measure (no WKB assertion)

Use R119's operator \(B_b=-\partial_x^2+1+e^{2x}\) on \(x<\log b\), Dirichlet, \(\varphi_b(x)=r u_{0,b}(r)\), \(r=e^x\). Its positive vector spectral measure \(\mu_b\) is supported on [1,∞). Write
\[
 F_b(z)=\int \frac{zt}{z+t}\,d\mu_b(t)
  =b^2\left[\frac{D Y_\nu(b)}{Y_\nu(b)}-\frac{D Y_1(b)}{Y_1(b)}\right],\qquad
 D=r\partial_r,\quad \nu=\sqrt{1+z},\quad
 Y_\nu(r)=r^\nu\sum_{k\ge0}\frac{(r^2/4)^k}{k!(1+\nu)_k}.
\]
This is R119 (1) for \(z\ge0\), since \(Y_\nu\) differs from \(I_\nu\) by an r-independent normalization. Both sides extend analytically off \((-\infty,-1]\): take the root with positive real part; the power series is locally uniformly convergent. If \(Y_\nu(b)=0\), \(Y_\nu(e^x)\), decaying at −∞, is an eigenvector of Dirichlet \(B_b\) with eigenvalue −z, impossible there. At \(t>1,\ z=-t+i0,\ \nu=i\tau,\ \tau=\sqrt{t-1}\). The radial equation \(D^2Y=(r^2-\tau^2)Y\) has real coefficients, hence the flux \(\operatorname{Im}(\overline Y D Y)\) is constant; its limit from the Frobenius expansion at 0 equals \(\tau\). Thus \(Y_{i\tau}\) never vanishes and \(F_b\) has smooth finite boundary values locally uniformly on the open cut. At \(t=1\), \(Y_0(b)>0\). No threshold atom: along real \(z\downarrow-1\) from above F remains finite, whereas any atom at 1 would make the defining integral diverge negatively (all terms have the same sign).

Against \(d\mu_b(v)\), the imaginary part of the integrand at \(z=-t+i\varepsilon\) is \(\varepsilon v^2/[(v-t)^2+\varepsilon^2]\). The Poisson-kernel approximate identity, tested against arbitrary continuous compactly supported functions on the open cut, gives
\[
 \boxed{\displaystyle
 \frac{d\mu_b}{dt}(t)=\frac{b^2\tau}{\pi t^2 S_b(\tau)},\qquad
 S_b(\tau)=|Y_{i\tau}(b)|^2
   =\sum_{k\ge0}\frac{\binom{2k}k}{4^k}
      \prod_{\ell=1}^k\frac{b^2}{\ell^2+\tau^2}.}                 \tag{1}
\]
The spectral tails outside a fixed larger compact interval contribute O(ε), since \(v^2/(v-t)^2\) is bounded there and \(\mu_b\) is finite. This rules out singular continuous parts as well. Verify the **positive product** without a phase approximation: \(S=Y\bar Y\) has a convergent series in \(r^2\) with constant 1, and \(D^3S=4(r^2-\tau^2)DS+4r^2S\). Comparing coefficients gives \(c_k=(2k-1)c_{k-1}/[2k(k^2+\tau^2)]\), exactly (1). The original vector and its Stieltjes identity are essential, not an estimate on an arbitrary low spectral vector.

## 2. Summing a positive series and the optimal cut

Put \(u=\tau^2/b^2\in[0,1]\), \(x_*=\sqrt{1-u}\), \(g_u(x)=-\log(u+x^2)\). The products \(P_k=\prod_{\ell\le k}1/(u+(\ell/b)^2)\) start at 1, maximize at \(k_*=\lfloor b x_*\rfloor\) (ties allowed), and decay with ratio ≤1/4 after \(k\ge2b\). The binomial coefficient prefactor is between \(1/(2k+1)\) and 1 by the largest binomial entry. Monotone left/right rectangles give, for \(b\ge1\),
\[
 bA(u)-2\log b-2\le\log P_{k_*}\le bA(u),\qquad
 A(u)=\int_0^{x_*}-\log(u+x^2)\,dx.                              \tag{2}
\]
The function g decreases and is nonnegative until \(x_*\). For the lower bound sum cells starting at \(1/b\) up to \(x_*\), including its partial last cell. The missed initial interval costs at most \(b\int_0^{1/b}-2\log x\,dx=2\log b+2\), uniformly even at u=0. For \(x_*<1/b\) only this missed interval is necessary. Consequently
\[
 C^{-1}(1+b)^{-3}e^{bA(u)}
        \le S_b(\tau)\le C(1+b)e^{bA(u)} ,                        \tag{3}
\]
while \(S_b\ge1\) for all u. An antiderivative gives A as stated above, continuous with \(A(0)=2,\ A(1)=0\), and \(A'(u)=-\arccos\sqrt u/\sqrt u<0\) for \(0<u<1\).

The actual slow jump intensity is
\[
 \epsilon_\beta(\delta)=\int_\beta^\infty b^{-3}
          \int_{1}^{\delta b^2} t\,d\mu_b(t)\,db,                 \tag{4}
\]
with empty interval interpreted as zero. Equations (1)–(3) and \(u=(t-1)/b^2\le\delta\) bound (4) above by \(C_\delta(1+\beta)^C e^{-\beta A(\delta)}\), since the prefactors and interval lengths cost only powers and \(A(\delta)>0\). For the reverse bound restrict to \(b\in[\beta,\beta+1]\), \(t\in[\delta b^2-2,\delta b^2-1]\). There \(u=\delta+O(b^{-2})\), hence \(bA(u)=bA(\delta)+O_\delta(b^{-1})\); all prefactors are bounded below by a negative power of b. This gives \(c_\delta(1+\beta)^{-C}e^{-\beta A(\delta)}\). This lower bound applies to intensity, **not to a physical source norm**. In fact \(f_{\beta,\rm lo}(\lambda)\nearrow\epsilon_\beta(\delta)\) as λ→∞, so a uniform all-spin raw log-multiplier price really does see this rate.

Exact intervals (rational square-root brackets, Machin identity and signed alternating arctangent sums in the script):

| δ | lower bound for A | upper bound for A |
|---|---:|---:|
| .35 | .50289 | .50290 |
| .43 | .38782 | .38783 |
| .4399 | .37505 | .37506 |
| .43993 | .375012 | .375013 |
| .43994 | .374999 | .375 |

Thus \(A(\delta_*)=3/8\) has a unique solution \(.43993<\delta_*<.43994\). At .43 the retained floors are **860 times** the R119 value \(b^2/2000\). The raw spin-relative eigenvalues of \(K/K_{\rm hi}\) lie in \([e^{-\epsilon},1]\). On the *same* R118 shape roster \(0.27l+3.9M\le0.60\beta\), let D be the tensor of these factors on m=O(β) touched links. As R119 §6, the finite-band midpoint error is
\[
 (k^{-1}(a-DaD^{-1})k)(k b' k^{-1}),
\]
where \(b'\) is the other bounded coefficient, \(k=K^{1/2}\) still original. The local raw bracket has norm ≤\(2(e^{m\epsilon}-1)\|a\|\) and unchanged spin bandwidth, locality and endpoint parity. R118's combined same-cut Abel argument applies to both orientations with the **original** X. Hence the true per-anchor L² norm is \(O(\operatorname{poly}\beta\,\epsilon)\) with exponential shell summability, and its transverse Parseval square is \(O(\operatorname{poly}\beta\,N^{-8A(\delta)})\). If separately losing a sum over N clocks, use e.g. δ=.35 rather than supposing .43 pays an additional N. This result applies only to the finite retained original midpoint word. No positivity of any inverse.

## 3. Actual boundary-layer rate law and heat-clock fluctuations

There is also a direct operator proof of the bulk scaled weak limit, without imaginary-order asymptotics above the transition. Set \(h=b\log(b/r)\in[0,\infty)\), use the unitary Jacobian, and further normalize the vector by \(b^{-1/2}\). On one fixed Dirichlet half-line this gives
\[
 H_b=B_b/b^2=-\partial_h^2+e^{-2h/b}+b^{-2},\qquad
 \psi_b(h)=(r/b)u_{0,b}(r)=I_1(be^{-h/b})/I_1(b).
\]
The bounded real potentials converge strongly to 1 as multiplication operators by dominated convergence (\(b\ge1\)). The second resolvent identity and uniform non-real resolvent bound give strong resolvent convergence \(H_b\to H=-\partial_h^2+1\), Dirichlet. On each fixed compact h-interval, \(r=b-h+o(1)\); the R119 elementary Bessel asymptotic gives \(\psi_b\to e^{-h}\) locally uniformly. Since \(\|\psi_b\|_2^2=\|v_b\|^2/b\to1/2=\|e^{-h}\|_2^2\), compact test functions give weak, hence strong L² convergence. The finite spectral measures \(\eta_b(dq)=b^{-1}\mu_b(b^2\,dq)\) consequently converge weakly with no escaping mass. By the unitary Dirichlet sine transform of \(e^{-h}\), the limit is the image under \(q=1+p^2\) of \((2/\pi)p^2(1+p^2)^{-2}\,dp\):
\[
          d\eta(q)=\pi^{-1}\sqrt{q-1}\ q^{-2}1_{q>1}\,dq .
\]
For each fixed \(s<\delta\), the scaled **high-only** cumulant generating function is
\[
 \begin{split}
 L(s)&=\lim_{\beta\to\infty}\beta^{-1}\log E \exp(s\beta^2 S_{\rm hi})\\
 &=s\int_1^\infty y^{-2}\int_{[\delta,\infty)}
                   \frac{q}{q-s/y^2}\,d\eta(q)\,dy
   =\int_1^\infty (1-\sqrt{1-s/y^2})\,dy\\
 &=\sqrt{1-s}-1+\sqrt{s}\arcsin\sqrt{s}\qquad (0\le s<\delta).
 \end{split}                                                       \tag{5}
\]
For \(s<0\) the middle real integral is the formula. Use R119's positive Lévy exponential-moment identity, with \(z=s\beta^2,\ b=\beta y\), splitting each individual b-integral. On \(q>\delta\) the multiplier \(q/(q-s/y^2)\) is bounded uniformly for fixed \(s<\delta\); the cutoff discontinuity has zero limiting mass. The bound \(\|v_b\|^2/b=O(1)\) dominates by \(C_s y^{-2}\). Integrating the sine law yields \(1/(1+\sqrt{1-w})\) at \(w=s/y^2\) by partial fractions in \(p^2+1,p^2+1-w\) (w=0 by continuity). Integration by parts gives the final expression. At \(S_{\rm hi}\ge L_0/\beta,\ 0<s<\delta\) Chernoff costs at most \(\exp\{-\beta[sL_0-L(s)+o(1)]\}\). Conversely for \(s>\delta\) the high-law exponential moment diverges for all sufficiently large β: for b just above β some positive-measure interval of **retained** \(t\)'s lies below \(s\beta^2\) by (1), so the exponential jump moment is infinite. Positivity of the Poisson truncation (or its finite single-large-jump component) makes the probability moment infinite too. No endpoint claim at \(s=\delta\); no scaled positive-MGF claim for the uncut law.

For each fixed integer \(n\ge1\), even the **uncut** time S of the original scalar electric heat representation has asymptotically exact cumulants
\[
  \lim_{\beta\to\infty}\beta^{2n-1}\kappa_n(S)
  =\frac{n!}{2n-1}\int q^{-(n-1)}d\eta(q)
  =\frac{n!\,\mathrm{Cat}_{n-1}}{(2n-1)2\cdot4^{n-1}}.         \tag{6}
\]
Indeed the true n-th jump moment is \(n!\int_\beta^\infty b^{-3}\int t^{1-n}\,d\mu_b\,db\). Dropping \(t\le\delta b^2\) changes it by at most \(n!\epsilon_\beta(\delta)\), since \(t\ge1\). Use the bounded-test weak convergence on the rest with the integrable \(y^{-2n}\) weight. The moment of \(\eta\) is the coefficient of \(w^{n-1}\) in \(1/(1+\sqrt{1-w})\), equivalently a beta integral. At every fixed β exponential moments of S with exponent <1 exist because \(t\ge1\) and \(f'_\beta(0)<\infty\), justifying the cumulants. In particular \(\beta^3\operatorname{Var}(S)\to1/12\). And \(\beta^{3/2}(S-E S)\) converges to a centered Gaussian of variance \(1/12\): each centered cumulant of fixed order \(n>2\) is \(O(\beta^{1-n/2})\); all moments converge by the moment-cumulant identities and the Gaussian is moment-determinate. **S is the original scalar kernel's auxiliary subordination time, not a measured physical Wilson gap.**

## 4. Radial–angular trade-off for the actual original log kernel

Write \(G_t\) for the kernel of \((t+4R)^{-1}\), normalized SU(2) Haar, \(\theta\) the S³ angle. The spectral resolvent kernel for \(t=1+\tau^2,\ \tau>0\) at \(0<\theta<\pi\) is
\[
 G_t(\theta)=\frac{\pi}{2}\frac{\sinh(\tau(\pi-\theta))}
                                  {\sin\theta\,\sinh(\pi\tau)} .
\]
Indeed its sine coefficients after multiplication by \(\sin\theta\) are \(n/(n^2+\tau^2)\), by one integration by parts twice; these are exactly the Peter–Weyl coefficients of the resolvent. Extend at π by continuity. Equivalently integrate the central positive S³ heat kernel against \(e^{-ts}\). At every \(\theta\ge\theta_0>0\), \(G_t\le C_{\theta_0}(1+\tau)e^{-\tau\theta}\): use \(\sin q\ge c_{\theta_0}q,\ 0\le q=\pi-\theta\le\pi-\theta_0\), \(\sinh(\tau q)\le\tau q e^{\tau q}\) and \(1-e^{-2\pi\tau}\asymp\min(1,\tau)\).

Thus the original off-identity central angular Lévy density (relative to normalized Haar) of \(f_\beta(4R)\) is positive and explicitly
\[
 j_\beta(\theta)=\frac2\pi\int_\beta^\infty\frac{db}b
        \int_0^\infty\frac{\tau^2\,G_{1+\tau^2}(\theta)}{S_b(\tau)}\,d\tau .
\]
This follows by Tonelli on sets away from the identity, using \(t^2 G_t\) in the R119 Lévy mixture and then (1), including \(dt=2\tau\,d\tau\). The positive time Lévy weight integrated over heat translations yields this *generator*, not a positive representation of an inverse. Near identity the generator is interpreted by symmetric pairing on smooth vectors, or simply as the positive character multipliers; no finite total jump rate is asserted.

In \(0\le v=\tau/b\le1\), (3) supplies \(\exp[-bA(v^2)]\) up to polynomial. Multiplying by the angular factor yields
\[
 \min_{0\le v\le1}\{A(v^2)+v\theta\}=2\sin(\theta/2).
\]
Indeed the derivative of the bracket in v is \(-2\arccos v+\theta\), with the minimum at \(v=\cos(\theta/2)\); equivalently this is the supporting-tangent inequality for the concave sine. For \(\tau\ge b\) use \(S_b\ge1\) and \(\theta\ge2\sin(\theta/2)\). Integrating the polynomial costs (uniform \(\theta\ge\theta_0\)) gives
\[
             j_\beta(\theta)\le C_{\theta_0}(1+\beta)^C
                                  e^{-\beta\,2\sin(\theta/2)} .    \tag{7}
\]
For fixed \(0<\theta<\pi\), this angular exponent is sharp: restrict \(b\in[\beta,\beta+1]\) and \(\tau\in[b\cos(\theta/2),b\cos(\theta/2)+1]\). The reverse side of (3), here its *upper* bound on \(S_b\), and \(G_{1+\tau^2}(\theta)\ge c_\theta e^{-\theta\tau}\) for large τ give a polynomial-times-the-same-exponential lower bound by smoothness at this interior minimizing point. This also explains why replacing the whole radial distribution with its worst retained rate needlessly degrades real-angular tails.

For instance, jumps of chord \(2\sin(\theta/2)>.38\) have finite total rate \(\epsilon'_\beta\le C(1+\beta)^C e^{-.38\beta}\). Excising them from the **logarithm** of the kernel gives a central positive convolution semigroup at time 1 (symmetric character eigenvalues of its log generator are nonnegative; construction by truncation/convolution of symmetric jump probabilities). Each removed generator block lies between 0 and \(2\epsilon'_\beta\), since it integrates \(1-\chi_j(g)/(2j+1)\in[0,2]\). This can also be done after the radial cutoff; positivity only reduces the angular rate, and the two omitted rates add in the raw log-eigenvalue error. Original-X squared midpoint error is again controlled by §2, now with exponent from \(\min(A(\delta),.38)\). This removes large *individual* jumps. Products of many small translations, their true site norm after J conjugation, physical color contractions and nonzero soft angular/Ward components remain unproved. Do not identify a midpoint approximation with a whole-source or continuum estimate.

### Verification scope

Strict Lean 4.36/mathlib and isolated exact Python commands from this workspace:

~~~sh
ROOT="$PWD"
(cd lean-tools/audit && PATH="$ROOT/lean-tools/lean-4.36.0-linux/bin:$PATH" \
 lake env lean -t0 -DwarningAsError=true "$ROOT/r120_research/Rate120.lean")
python3 -I -B r120_research/verify_rate120.py
~~~

Author replay: both exit 0. All 11 Lean declarations printed only propext, Classical.choice and Quot.sound, no sorryAx. Checks cover radial flux and coefficient/resolvent algebra, product inequalities, angular minimization given the standard sine mean-value witness, and rational window margins. Exact Python: 400 imaginary-order Frobenius product/flux coefficients; five rational enclosures for the cut exponents; 156 exact maximum-term controls; 24 sine-law coefficients including the variance. The continuum Stieltjes inversion, scaled operator convergence, Lévy estimates and presupposed thermal estimates are analytic arguments, **not** claimed Lean-formalized. An independently attributed AI proof/scope review is separate; no milestone or scoring change.
