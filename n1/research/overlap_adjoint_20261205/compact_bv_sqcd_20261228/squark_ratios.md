# A log-concave angular law and a second independent sampler

The two direct constructions of [Squark spectra](sqcd_spectra.md) have simple probability measures for proposing an angle. Their acceptance can become small. Here is a different sampler for both regimes, using the same ratios. It gives an upper bound for the cone integral, and an unbiased estimate of that integral with a **fixed** proposal count. No mixing-time assumption is needed.

## 1. Coordinates

Use the **ordered** ratios and constants of Squark spectra (8)–(11). Put $q=1$ at the threshold $n=3d$ and $q=0$ for the large-volume law at $n>3d$. At positive interior coordinates put
$$
       v_i=-\log x_i\quad(i<c),\qquad
       v_c=-\log |z|\quad\text{only for } SU(c).
$$
The sign of $z$ in this case is independent and fair. Set
$$
 \begin{array}{c|ccc}
       & E_i& \tau_i & h_i\\ \hline
   i<c & A_i-2q B_i &1&\beta\\
   i=c,\ SU(c)&1&2& f-c
 \end{array}
$$
and write $l_{ij}=v_i+\cdots+v_{j-1}$ for $1\le i<j\le c$. Let $u=n-d$ and $\delta=\mathbf1_{SU(c)}$. Then the angular volume in Squark spectra (11), after removing the constant $\mathcal K\Gamma(u/3)/3$ or $2\mathcal K/C_M^2$, becomes
$$
 \begin{split}
   I_q&=2^\delta\int_{v>0} e^{L(v)}
                      \prod_i e^{-E_i v_i}(1-e^{-\tau_i v_i})^{h_i}\,dv,\\
   L(v)&=\beta\sum_{j-i\ge2}\log(1-e^{-l_{ij}})
         +\delta(f-c)\sum_{j=2}^c\log(1-e^{-2(v_c+l_{1j})})\\
       &\hspace{8mm}-2q\log D(x)-(1-q)\frac{u}{3}\log T(y).
                                                               \tag{1}
 \end{split}
$$
Omit the entire term involving $v_c$ outside $SU(c)$. Empty sets of ratios have mass one before the constant $e^L$. Equation (1) follows by extracting just the adjacent repulsion factors of $W$ and the first baryon factor, and including the ratio Jacobians. In particular all $E_i>0$. All $h_i$ are strictly positive in the cases where they occur under the hypotheses of Squark spectra.

## 2. Concavity and the proposal

**Claim.** $L$ is concave, and the log density in (1) has a unique interior maximum when there is at least one variable. For the repulsion terms use the negative second derivative of $\log(1-e^{-x})$ for $x>0$. The factors of $D$ are powers of $1+e^{-l_{ij}}$ and, where present, the sum $1+\sum_{j=2}^c e^{-l_{1j}}$. Their logarithms are convex by Hölder. The cubic needs more care, since the traceless compression can give negative coefficients in a polynomial expansion of its trace.

In all four cases the mass matrix in a fixed diagonal color frame has
$$
                     M(y)=\sum_{i=1}^c y_i H_i,\qquad H_i\ge0 .      \tag{2}
$$
This follows from the positive Gram form in Squark spectra section 3. For a positive matrix $M$,
$$
     (\operatorname{tr} M^3)^{1/3}
       =\sup_{K\ge0,\,\operatorname{tr} K^{3/2}\le1}
                        \operatorname{tr}(KM).
$$
To verify this diagonalize $M$, apply scalar Hölder to its entries and the diagonal of $K$, and use convexity to bound the sum of the $3/2$ powers of this diagonal by the trace. Equality at nonzero $M$ uses $K=M^2/(\operatorname{tr} M^3)^{2/3}$. For (2) the logarithm of the right side is the supremum of the logarithms of positive exponential sums with exponents linear in $v$, omitting identically zero sums. Thus $\log T$ is convex. The remaining base factors in (1) give a negative definite diagonal Hessian for the log density. Their log tends to $-\infty$ at each zero boundary and at infinity, and $L$ is bounded above by Squark spectra (9) and $T(y)\ge T(0,\ldots,0,1)>0$. This proves the claim.

Choose any interior $v_0$ with $g=\nabla L(v_0)$ and $a_i'=E_i-g_i>0$. The maximizing point works, since its stationary equation gives
$$
                 a'_i=\tau_i h_i/(e^{\tau_i v_{0,i}}-1)>0 .        \tag{3}
$$
The program uses a floating-point maximum search in $\log v_i$ and checks positive adjusted rates directly. If necessary scaling all $v_i$ up eventually works. Indeed all the derivatives of $L$ vanish on such a ray at infinity, as is immediate in (1)–(2). The tangent inequality is valid independently of optimizer convergence. Use independent variables
$$
       e^{-\tau_i v_i}\sim{\rm Beta}(a_i'/\tau_i,h_i+1),
        \qquad
       p_{\rm accept}(v)=
          \exp\{L(v)-L(v_0)-g\cdot(v-v_0)\}.                        \tag{4}
$$
The probability is at most one by concavity. Multiplying the beta densities and transforming to $v$ gives exactly (1) after acceptance and normalization. Add the fair sign if present and use the radius in Squark spectra section 5. The conditional law of the original matrices is still the frame law in that note.

For completeness,
$$
   I_q=\mathcal B\,\mathbb E[p_{\rm accept}],\qquad
   \mathcal B=2^\delta e^{L(v_0)-g\cdot v_0}
                  \prod_i\frac{\mathrm B(a_i'/\tau_i,h_i+1)}{\tau_i}.
                                                                  \tag{5}
$$
The expectation uses **proposals** before rejection. Its direct sample mean on $m$ independent draws has variance at most $1/(4m)$ and the probability of an absolute error exceeding $\epsilon$ is at most $2 e^{-2m\epsilon^2}$ by the bounded-variable Hoeffding inequality. The integral estimate multiplies the mean by $\mathcal B$ and the constant preceding (1). A fraction from a run stopped after a requested number of accepted samples is useful for planning runtime, without that fixed-sample guarantee. Neither version is an interval-arithmetic certificate on the computed floating-point values.

## 3. Replay

Run in the directory of [the sampler](squark_spectra.py). The arguments after the family are $c,f$ in the convention of [Squark spectra](sqcd_spectra.md). Thus `USp 2 8` means $USp(4)$ with eight chiral columns. The two $SU(3)$ commands are respectively at and above the threshold.

```sh
python3 -IB squark_spectra.py SU 3 4 --draws 5000
python3 -IB squark_spectra.py SU 3 5 --draws 20000 --save su3.npz
python3 -IB squark_spectra.py USp 2 8 --method direct
python3 -IB verify.py squark_spectra squark_ratios
```

The saved arrays give $s,b$ and the spectrum **of $M$** with multiplicities, plus model metadata. In the large-volume case divide the mass squares by $\ell^2$ to use the spacetime units of [Higgs fields](higgs_fields.md). In the threshold case they refer to **unit** scalar norm, without the random logarithmic scale. To draw full matrices use `frames(model, s, b, rng)` on a single sample. A finite trial cap raises an exception on exhaustion. Use `LogRatios(model).proposal(m, rng)` for the fixed-sample integral estimate (5). Take the mean of the exponentials of the last returned array and multiply by the exponential of `log_envelope()`, which already includes the overall constant. Use log sums for extreme volumes.

[The group checks](check_squark_spectra.py) use independently generated Hermitian directions for the masses and moment map, and compare the normalization of equivalent low-rank presentations. [The ratio checks](check_squark_ratios.py) use tensor Gauss–Legendre integration in the original $x,z$ variables with **unfactorized** eigenvalue differences and the computed full mass spectrum. They compare moments and integrals to both samplers with fixed seeds. For the direct critical acceptance the additional volume factor multiplying $2\mathcal K/C_M^2$ is
$$
      \mathrm B(1/2,f-c+1)^\delta
              \prod_{i<c}\mathrm B(A_i-2B_i,\beta+1)
$$
for the improved proposal of Squark spectra section 6. Dividing the angular volume by the resulting envelope gives the acceptance. Here are numerical comparisons at the threshold, computed by quadrature in both columns.

| Group | $f$ | Direct with adjacent factors | Tangent (4) |
|---|---:|---:|---:|
| $U(2)$ | 3 | 0.500000 | 0.623535 |
| $SO(3)$ | 3 | 0.317766 | 0.337425 |
| $SU(3)$ | 4 | 0.007111 | 0.384090 |

These probabilities concern the angular integral. They do not give a bound for simulating the finite lattice gauge system or a uniform cost estimate as the rank increases.
