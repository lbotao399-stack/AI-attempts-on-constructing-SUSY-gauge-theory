# A restored-row read test with explicit moving-flag flux

Conditional finite calculus for the original one-Schur/one-score response, not a claim that the actual W5 flags are regular differentiable hypersurfaces or that the restored chart is supplied. See the [pinned same-law normalized noise and ordered derivatives](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/99659dfc3f2bd752fd64dc763bc05c4aa2155a59/n1/research/cliff40_20261126/10/README.md#L413-L495) and [signed restoration at §7](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/99659dfc3f2bd752fd64dc763bc05c4aa2155a59/n1/research/cliff40_20261126/10/README.md#L570-L616). This extends the fixed-flag `hit_read_stability.md` test.

## Signed derivative before normalization

Let \(u\) be the disputed real outside input. Restore at the **unnormalized** level, keeping original signed row coefficients/copy multiplicities \(c_r\):
\[
 Z_u(t,z)=\sum_r c_r\int_{D_r(u)} I_r(u,t,z,x)\,dH(x).
\]
The four-sector choice \(G+A+B-AB\) is an example, not a replacement for the actual signed identity. Keep the same full tag/body/flag/copy reads of each original row; do not split marks into new labels. Here \(H\) is a fixed smooth reference measure (e.g. Haar with a coordinate density). As a sufficient regularity class for this test, take piecewise \(C^1\) moving domains, smooth identifiable faces with well-defined normal velocities and integrand traces, and jumps/corners of zero interface measure. For a local face \(g(u,x)=0\) delimiting \(g<0\), require \(\nabla_x g\ne0\) and use outward velocity \(-g_u/|\nabla_xg|\). Require domination for differentiation and the original common analytic in \(t,z\) collar if using Cauchy.

Reynolds transport gives exactly
\[
 \dot Z = \mathrm{Sm}+\mathrm{Bd},\qquad
 \mathrm{Sm}=\sum_r c_r\int_{D_r} \partial_u I_r\,dH,\quad
 \mathrm{Bd}=\sum_r c_r\int_{\partial D_r} I_r\,v_{n,r}\,dH_\partial .
\]
Signs, tag jumps and overlap traces are retained. A shared interface cancels only when the relevant oriented weighted trace jumps sum to zero, including signs and every mark. A partition/recombination with identical integrands indeed has cancellation; different outgoing tags need not. A region stationary in \(u\) has no flux. Narrow or singular moving flags not satisfying the hypotheses must instead supply a finite-difference or signed measure evidence; a formal smooth derivative is not a substitute.

## Pointwise residual enclosure with original denominator

Set \((m,f,s,h)=(Z_{00},Z_{10},Z_{01},Z_{11})\), \(m>0\), where \(h\) includes the actual direct mixed contact. If \((M,F,S,J)\) are the corresponding entries of any proposed residual \(\dot Z-aZ\) for a common scalar \(a\) at this point, the exact derivative of the mixed normalized response is
\[
  \dot{\cal R}=\frac Jm-\frac{hM+Fs+fS}{m^2}+\frac{2fsM}{m^3}.
\]
Subtracting the common term does not affect the answer. Split residual entries into smooth and boundary terms, using independently certified nonnegative absolute enclosures \(E_{ij}\) on their sums, or first cancel matching signed trace data exactly. A pencil-checkable sufficient error bound, with certified \(m\ge m_{\min}>0\), is
\[
 |\dot{\cal R}|
 \le \frac{E_{11}}{m_{\min}}
    +\frac{|h|E_{00}+|s|E_{10}+|f|E_{01}}{m_{\min}^2}
    +\frac{2|fs|E_{00}}{m_{\min}^3}.
\]
Integrate this bound along a certified variation range to obtain a per-coefficient approximation **error**, not an activity price at smaller support. Boundary enclosures may be formed by explicit matched face jumps or, more crudely, the sum of absolute surface invoices.

For exact source-nullness of the **whole normalized Schur factor** \(Z_u(t,z)/Z_u(0,z)\) on a connected variation path, a sufficient and (differentiably) equivalent test is \(\dot Z_u(t,z)=a_u(z)Z_u(t,z)\) throughout the common chart, using \(a_u(z)=\dot Z_u(0,z)/Z_u(0,z)\) and the **full** derivative above. If a complex collar certificate supplies \(|\dot Z-a_u Z|\le E\) and \(|Z|\ge\alpha>0\) uniformly there, the variation of the mixed **log** coefficient per unit \(u\) is at most \(E/(\alpha r_t r_z)\) by Cauchy on auxiliary radii \(r_t,r_z\). Zeros may not be hidden by a denominator substitution. Neither approximate nor exact source-nullness of this factor alone permits dropping a fixed original W5 read: other coefficients (including gauge-only), actual copy/eligibility and stable support/conflict must also be unaffected before omitting the spectator from the original ledger. Smaller-support approximants require an independent exact replacement or conservative original-support pricing.

## Exact two-tag control

Uniform \(x\in[0,1]\), with \(F=S=+1\) on \(x<u\), \(F=S=-1\) on \(x\ge u\), \(K=0\). Use the same-law signed table \(G+A+B-AB\), where \(A=[0,u)\), \(G=[u,1]\) and \(B=[0,u/2)\subset A\); \(\pm B\) cancel with their own moving traces. The interface at \(u\) does **not** cancel between unlike tags. At \(u=1/4\) the restored rows are \(Z=(1,-1/2,-1/2,1)\), and their derivative is purely boundary \(\dot Z=(0,2,2,0)\). The normalized mixed response is \(3/4\), and its exact derivative is \(2\), despite both the body mass and \(Z_{11}\) being constant. The smooth-only covariance method predicts a false zero; the test also replaces the two trace values by the same tag and verifies exact cancellation. Reproduce `python3 hit_moving_flag.py` (rational arithmetic). Neither a physical surface estimate nor a real marked support deletion is claimed.
