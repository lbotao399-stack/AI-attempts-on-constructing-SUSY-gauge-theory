# Estimate the folded magnetic leakage with native time-clock readings

Keep the full spin and proper coherent reversed adjunction in
[the folded endpoint](FOLDED_SPIN_MAGNETIC_ENDPOINT.md) and
[shared leakage](FOLDED_MAGNETIC_SHARED_LEAKAGE.md).
For any original electric or magnetic mark \(v\), or their real
linear combinations, let \(J_v=(v,\Gamma v)_D\) and
\(d_v=(v,K\Gamma v)_D\). The latter is the original centered
gamma-inserted clock derivative for that mark by the same two-arc
identity as for the complete current. The reverse direction carries
the coherent opposite spin label, as in the pinned source equation
(14), not an unchanged projected-spin selfcorrelator.

For each positive gap \(h\), let \(\alpha_h\) be the common
positive folded power and degeneracy weight before the
\(\sinh h\,\sinh(th/2)\) factors. Then the error in replacing
\(J_v\) by \(d_v\) uses the exact factor
\[
 \alpha_h\,\sinh h\big(\cosh(th/2)-\sinh(th/2)\big)
 =\alpha_h\,\sinh h\,e^{-th/2}.
\]
The squared-gamma-sign response does not enter this estimate.
With \(a=t/2>1\), the sharp scalar maximum on \(h>0\) is
\[
 \kappa_t=\sup_{h>0}\sinh h\,e^{-ah}
 =\frac{e^{-a\operatorname{arctanh}(1/a)}}{\sqrt{a^2-1}}
 <\frac{3}{4t}\qquad(t\ge12).
\]
Indeed the derivative vanishes at \(\coth h=a\);
\(\operatorname{arctanh}(1/a)\ge1/a\) and
\(a/\sqrt{a^2-1}\le6/\sqrt{35}\), and
\(e>65/24>16/\sqrt{35}\). Ordinary midpoint coefficients have
the same common weight times a factor at least one and retain
all equal gaps. Hence
\[
 |J_v-d_v|\le\kappa_t c_{2,v}(\lfloor N/2\rfloor).
\]
In particular the single leakage \(L\) in the shared test is
approximated by \(L_0=(E_0+B_0+d_e-d_b)/2\) with error at
most \(\frac12\kappa_t(c_{2,e}+c_{2,b})(\lfloor N/2\rfloor)\).
This converts a forward-gap spin filtered observable into native
neighboring-lag reads plus their ordinary midpoint norms.

One can avoid independent interval losses when the target is the
contrast \(C\) itself. Put \(z=e-b\),
\(\delta=(E_0-B_0)/G=(u,z)_D/G\), and \(r=z-\delta u\).
Then \(C=-G(u,\Gamma r)_D/2\), and a centered-difference proxy
with exactly the same true normalization is
\[
 C_{\rm clock}=\tfrac G2(\delta d_u-d_e+d_b).
\]
Symmetry of \(K\Gamma\) in the real folded inner product cancels
the two electric–magnetic cross terms in \((u,K\Gamma z)_D\).
Cauchy–Schwarz with the same bounded error weight, not separate
caps for each mark, gives
\[
 |C-C_{\rm clock}|\le \frac{G\kappa_t}{2}
 \sqrt{c_{2,u}(\lfloor N/2\rfloor)c_{2,r}(\lfloor N/2\rfloor)}.
\]
The last coefficient is the actual midpoint Gram of \(r\);
it is computable by ordinary real polarization, retaining
the electric–magnetic cross Gram. This estimate alone does
not sign \(C\), provide the endpoint margin, or certify finite
endpoint samples. It specifies which native scalar clocks and
joint errors to use instead of a spectral spin filter.

## A certificate requiring no separate folded spin totals

If measured true clock inputs give a certified positive lower
\(C_0=C_{\rm clock}-(G\kappa_t/2)\sqrt{c_{2,u}c_{2,r}}>0\)
(using midpoint readouts in the square root), both spin channels
are automatically nonzero. Put \(q=2c_{2,u}(\lfloor N/2\rfloor)/t\)
and \(B_{\rm var}=\|b\|_D^2-(u,b)_D^2/G\).
The ordinary derivative Gram also gives
\((u,b)_D=(G+\|b\|_D^2-\|e\|_D^2)/2\).
Since \(4Gg_+g_-\le G^3\), the projection identity gives
\(\|b_\perp\|^2\le B_{\rm var}-C_0^2/G^3\).
The within-spin variance is at most \(q\) and the leading
coefficient of \(C\) is at least one. Therefore the simple
strict sufficient criterion
\[
 C_0>0,\qquad C_0^2>\frac{G^2 q B_{\rm var}}{1+q/G}
 \quad\Longrightarrow\quad P<0
\]
uses no separately measured \(j\) or folded \(g_\pm\).
Sharper spin data may improve it. This is an exact finite-data
implication, not an assertion that the original input values
satisfy it.

## Direct endpoint test: the clock expression is exactly the numerator

The above clock expression has a second, simpler role. In the
[pinned original Ward identity](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/ec52621d5f3b68c565bc20562091d8332c18b6bb/n1/research/cliff40_20261126/15/b08_bv_current_bridge_20261201/signed/full_spinor_endpoint_margin.md#L24-L63),
\(w=GK\Gamma u-d_u u\), \((w,u)_D=0\), and
\(P/Z_N^2=(w,e)_D\). With \(M=(u,b)_D=(G+B_0-E_0)/2\),
real polarization of the same coherent \(K\Gamma\) gives
\(2(u,K\Gamma b)_D=d_u+d_b-d_e\). Consequently
\[
 \boxed{\quad -P/Z_N^2=C_{\rm clock}
 =\tfrac12\big[(E_0-B_0)d_u+G(d_b-d_e)\big].\quad}
\]
Equivalently this is \((u,K\Gamma(Gb-Mu))_D\), or one quarter of the
difference of the two gamma diagonals for \(u+(Gb-Mu)\) and
\(u-(Gb-Mu)\). This is a sign and orientation cross-check, not a
change of the original physical numerator. The original two-history
means are still combined *after* integration. If each read is
undivided with the same \(Z_N\), the common \(Z_N^2\) cancels.
The first test at \(m=-1/2592\) is therefore a strictly positive
joint enclosure of the boxed bracket on the original measure.
Neither a midpoint approximation nor an independently supplied
spin margin is needed for that direct test. A finite-cutoff
enclosure does not prove uniformity or determinant nonvanishing.

### Optional midpoint difference for the independent spectral contrast

If bounding \(C\) independently is useful, write
\(\ell_0=\lfloor N/2\rfloor\), \(\xi=N/2-\ell_0\), and
\(\Delta_k(v)=c_{2,v}(\ell_0-k)-c_{2,v}(\ell_0)\) for \(k\ge2\)
with both lags admitted. The actual paired scalar error satisfies
\[
 [\sinh h\,e^{-th/2}]^2
 \le \tfrac2{k^2}[\cosh((\xi+k)h)-\cosh(\xi h)] .
\]
Indeed the difference on the right before its prefactor is
\(2\sinh((\xi+k/2)h)\sinh(kh/2)\), and
\(\sinh h\le (2/k)\sinh(kh/2)\). It works on both midpoint
parities and the difference vanishes at zero gap. In the same
paired measure, Cauchy–Schwarz bounds
\[
 |C-C_{\rm clock}|\le \frac{G}{\sqrt2\,k}
 \min\!\left\{
  \sqrt{\Delta_k(u)c_{2,r}(\ell_0)},\,
  \sqrt{c_{2,u}(\ell_0)\Delta_k(r)}
 \right\}.
\]
Take the smaller of this and the previous midpoint-norm estimate.
This compares the spectral contrast to the exact readout, not
an additional uncertainty on the boxed endpoint formula.
