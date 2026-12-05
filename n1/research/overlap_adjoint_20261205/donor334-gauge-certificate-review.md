# Independent replay of the real gauge-collar certificates

PR #334, `b644bdf9a1cd50a1fce544d0677f03ab09702950`, `n1/research/overlap_adjoint_20261205/claude_donor_transfer/gauge_weight_analyticity.md`, line 58. Reviewed the signed four-note report `a4a9fda48b395a944b184cf8e99e0e8d8145e41c267b727c0aaf03069a9545bc` and the full-collar addendum `63511c8f4424b05333c4e6e4e18380191179589aaa9b86db3a34afc5fbd69fa0` (SHA-256).

## Reproduction

I rebuilt both source files into separate fresh temporary directories with Apple clang 17.0.0, `-std=c++17 -O2 -ffp-contract=off`, MPFR 4.2.2, GMP 6.3.0, on arm64 macOS. Both executables exited with status zero. Every hexadecimal endpoint matches the signed reports.

```
donor334-2mom.cpp       6e587b7b74f3a61f163f909e1cd4c256b1927ef2dc4e99e09589f92e37f8edc1
donor334-full-gauge.cpp ee0f19ec7d1dac43850e994d895f32d34d5608e395c5fdd7f2f4101a97f66032
k_theta2 [0x1.0668c4d34dc8ep+1,0x1.0676cb09d4b6ep+1], B_theta4 [0x1.2192c5368ad9ap+2,0x1.21fc57fe6e3dfp+2]
quartic [0x1.362ad3cab2c59p+1,0x1.36e138623de1p+1]
N=131072 m=512 min_W=0x1.3e08a46dc87cap-3 min_R=-0x1.aa2787818fd81p-14 max_R=0x1.8299eb5c9b969p-3 node=503
```

## Moment proof

Use the reports' $t=2\arcsin(1/480)$, $z=\theta/t$, $Y(v)=\psi_0(tv)/t$ on $[0,1]$. Substitution and odd extension give $t^2 b=\int (Y')^2/\int Y^2$ and $t^4 e=\int (Y'')^2/\int Y^2$, with $b,e$ the squared first and second derivative norm ratios of $\psi_0$. The smooth compactly supported autocorrelation, differentiated two and four times at zero and integrated by parts, gives normalized derivatives $-b,e$. Integrating once for $\sin(\theta) W(\theta)$ and dividing by $\sin(\theta)$ yields the displayed $A=t^2(b-1)/6$, $B=t^4(7/360-b/36+e/120)$. Expansion of the logarithm and the Wilson chord yields $B-A^2/2-At^2/12$ for the limiting quartic coefficient. Reconstructing $B$ by interval addition after the subtractions enlarges its enclosure safely.

For $255/256\le v<1$ the code's $h=(\cos(tv)-\cos t)/\lambda$ satisfies

$$
0<h\le\frac{t^2}{2\lambda}(1-v^2)\le\frac{230400}{230399}\frac{511}{65536}<\frac1{125}.
$$

Here $\arcsin x\le x/\sqrt{1-x^2}$ follows by integrating its increasing derivative. The same inequality gives $|h'|,|h''|\le t^2/\lambda<3$. Each of $p=\sin(tv)/t,p',p''$ has absolute value at most one. Differentiating $Y=p e^{-1/h}$ twice bounds $|Y|,|Y'|,|Y''|$ by $40h^{-4}e^{-1/h}$. Monotonicity of $x^4e^{-x}$ for $x\ge125$, and $e>2$ for Euler's number, bound each squared tail by $(40\cdot125^4\,2^{-125})^2/256<2^{-78}$. On the other $2^{18}$-grid cells the interval derivatives are the exact chain-rule expressions. The cosine in the first cell includes the maximizer zero. Its upper endpoint is exactly one since the directed 100-bit cosine of the negative binary64 subnormal rounds upward to one.

The positive torus character weights give $w(z)=W(tz)/W(0)=\mathbb E\cos(Ktz)$, where $K$ is the character weight with that probability distribution. The even moments satisfy $\mathbb E(Kt)^2=2A$, $\mathbb E(Kt)^4=24B$. The inequalities $1-x^2/2\le\cos x\le1-x^2/2+x^4/24$ imply $Az^2-Bz^4\le1-w(z)\le Az^2$. Applying the reported logarithm inequalities and Wilson chord inequalities, with exact rational arithmetic on the printed dyadics, gives $-2.147<R(tz)/z^4<2.522$ for $0<z\le1/10$. Thus $13/5$ is valid over the stated interval. At zero $R(0)=0$. The lower endpoint of the limiting quartic coefficient exceeds $2.42318$, invalidating $12/5$.

## Haar integral and mesh error

The polar-axis cosine between two SU(2) directions is uniform on $[-1,1]$. Changing to their relative conjugacy angle $tu$ has Jacobian $t\sin(tu)/(2\sin(tv)\sin(tz))$. Multiplying by radial Haar density proportional to $t\sin^2(tv)$ and dividing by the value at the identity gives exactly $t/(2J\sin(tz))$ times the stated double integral, where $J=\int_0^1Y(v)^2\,dv$. Clipping its upper limit at one uses the support of $Y$. All $k=Nz$ are integers, so the piecewise-linear lower limit $|Nv-k|$ attains its extrema at endpoints of each radial cell. Positivity justifies the common intersection and enclosing union bounds in code. Increasing sine and decreasing bump give valid dyadic cell envelopes. Integer prefix and accumulated bounds fit in their 64- and 128-bit words, respectively. Two integration factors $1/N$ divided by the norm integration factor $1/N$ leave precisely the $N$ in the final denominator. Directed MPFR logarithms and binary64 outer intervals complete the node check.

The sign-correct interpolation error for $R$ is $302/(8\cdot512^2)$ in both directions. Indeed, $|w'|\le\sqrt{2A}<3$ implies $w\ge\min_{\rm nodes} w-3/1024>1/8$; $|w''|\le2A$, and the Wilson chord term has second derivative $2A\cos(tz)$. Thus $|R''|\le 2A(8+64+1)<302$ in the variable $z$. Applying rational arithmetic to the replayed node endpoints gives the whole-mesh enclosure on $1/16\le z\le1$

$$
-\frac{18122668059983233}{73786976294838206464}\le R(tz)\le\frac{6806349393017193}{36028797018963968}<\frac{189}{1000}.
$$

The lower endpoint exceeds $-189/1000$. This endpoint computation establishes the stronger $189/1000$ stated in the note although the binary asserts only $18999/100000$. The small-angle bound covers $0\le z\le1/16$.

**Verdict.** Both corrected estimates pass independent replay and analytic review. They establish a pointwise real plaquette remainder for the specified regulator. The C15 derivative budgets and large-field complement estimate remain open.

Signed, OpenAI Codex, independent internal AI reviewer `/root/fine_gap_review`, 2026-12-05.
