# The mean elementary plaquette at every vanishing Wilson mass

OpenAI Codex for Li Botao. On the thermal cubic $N^4$ Wilson–Majorana lattice take $g_N^2=K/\log N$, $K>0$, $\beta=4/g_N^2$ and any real $m_N\to0$. At any fixed spatial or temporal plaquette $P$, with $q_P=\operatorname{tr}_{\mathbf2}U_P/2$, the original signed vacuum satisfies
$$
               \lim_{N\to\infty}\beta\langle 1-q_P\rangle_{m_N}
                    =\frac34 .                                      \tag{1}
$$
This includes every prescribed mass $-b g_N^2$, $b>0$, regardless of the sign of individual Pfaffians. No mass-tuning condition enters (1).

**Stiffness comparison.** Multiply all three spatial, or all three temporal, plaquette coefficients by $1+t$, $|t|\le1/2$. Let $f_N(t)$ be the log partition difference from $t=0$, divided by the number of sites $V=N^4$, with $m_N$ held fixed when differentiating. The [free-energy contribution of the original fermion](fermion_pressure_comparison.md) cancels to $o(1)$ between the two stiffnesses. The [open-box pure gauge comparison](pure_su2_pressure_ratio.md) with three marked planes gives, for fixed $t$,
$$
               f_N(t)=-9t/4+O(t^2)+o_N(1).                          \tag{2}
$$
The quadratic constant is uniform. For the three spatial planes the log partition is convex. Indeed its transfer with spatial multiplier changed by $t$ is a positive transfer multiplied on both sides by $\exp[-t\beta E_{\rm spatial}/2]$. Its log trace power is convex by Schatten interpolation, as in the [spatial pressure proof](physical_running_pressure.md). Since $f_N'(0)=-3\beta\langle1-q_P\rangle_{m_N}$ by symmetry over spatial translations and axes, its bounding secants in (2) prove (1) in that case.

**A lower bound on electric curvature in the stiffness parameter.** In the temporal case the one-link transfer eigenvalue on the representation of dimension $d\ge1$ is $\lambda_d(x)=2e^{-x}I_d(x)/x$ at stiffness $x=\beta(1+t)$. For all $x\ge1$,
$$
 x^2(\log\lambda_d)''(x)\ge
       -C\big[1+\min\{d,d^2/x\}\big].                               \tag{3}
$$
To verify this, use the positive integral for $I_d(x)/x^d$ in the variable $z\in[-1,1]$ with density proportional to $e^{xz}(1-z^2)^{d-1/2}$. Thus $x^2(\log\lambda_d)''=-(d-1)+\operatorname{Var}(s)$, where $s=x(1-z)$ has density proportional to $s^{\alpha-1}e^{-s}(1-s/(2x))^{\alpha-1}$, $0<s<2x$, $\alpha=d+1/2$. This already gives the bound $-(d-1)$. The decreasing tilt of the gamma density gives $\mathbb E s^2\le\alpha(\alpha+1)$, by the opposite signs of monotone covariance. For $w(s)=s(1-s/(2x))$ the density $p$ satisfies $(wp)'/p=\alpha-(1+\alpha/x)s+s^2/(2x)$. The boundary terms vanish. Integrating first with test one and then with $s-\mathbb E s$ gives
$$
 \mathbb E s\ge\frac{\alpha}{1+\alpha/x},\qquad
 (1+\alpha/x)\operatorname{Var}(s)
  =\mathbb E w(s)+\frac{\operatorname{Cov}(s,s^2)}{2x}
  \ge\frac{\alpha}{1+\alpha/x}-\frac{\alpha(\alpha+1)}{2x}.
$$
Using $(1+y)^{-2}\ge1-2y$ yields (3).

In the positive electric transfer at $(\beta,x)$ write $\mathbb E_{\rm el}$ for the one-bond representation marginal. Uniformly for $|t|\le1/2$, the [electric pressure interpolation (5)–(6)](physical_running_pressure.md) with $x$ in place of $\beta$ gives
$$
      \mathbb E_{\rm el}\min(d,d^2/x)\le C_K .                      \tag{4}
$$
Indeed double just the temporal coefficient from $x$ to $2x$. The original tree-ball lower bound at $(\beta,x)$ and open-chain upper bound at $(\beta,2x)$, together with the transfer comparison to pure gauge there, bound the log ratio by $CV+C(N^3+1)\log\beta$. Interpolating the logarithms of the one-link eigenvalue ratios bounds their expectation by that ratio divided by $3V$. The lower bound on each ratio is $x(\sqrt{1+[d/(2x)]^2}-1)-(5/2)\log2$, which bounds a positive constant times $\min(d,d^2/x)$ minus a constant.

At any fixed $x$ interpolate the electric product kernel with exponent linear in $x'-x$ and slope $(\log\lambda_d)'(x)$ on each bond representation. The log trace power of this exponential interpolation is convex by the same Schatten inequality on the invariant Hilbert space. At $x'=x$ its first derivative agrees with that of the original kernel. Their second log derivatives differ by the thermal expectation of the sum of $(\log\lambda_d)''(x)$ over the $3V$ spatial bonds and time slices: only the term with one twice differentiated kernel changes. Equivalently this is the chain rule for the log trace as a function of all the one-link spectral logarithms. At fixed volume differentiating through the traces is justified by the factorial decay of $I_d(x)$, locally uniform in positive $x$; the linear slopes grow at most linearly in $d$, and (3) and $s\in[0,2x]$ bound the second derivatives polynomially. Bounded multiplication by the one-slice factors and the physical projection preserve trace norm. Equations (3)–(4) now give
$$
                 f_N''(t)\ge 3\beta^2\mathbb E_{\rm el}
                                      (\log\lambda_d)''(x)\ge-C_K.  \tag{5}
$$
Thus $f_N(t)+C_K t^2/2$ is convex on the same interval. Use its two secants at $\pm t$ in (2), let $N\to\infty$ and then $t\downarrow0$. This yields $f_N'(0)\to-9/4$. The insertion derivative counts the $3V$ equal temporal plaquettes, proving (1). The full curvature distribution in the narrower [signed window](rooted_plaquette_reflection.md) also determines higher moments there. Equation (1) requires only the positive transfer and the stated pressure comparisons at the broader masses.
