# Connected stress descendant after removing the gauge-tangent null part

Use exactly the native compact-link odd variation (15) of
[the pinned original Ward action](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/stage30_20261124/wilson/ward/current_and_ward.md).
We isolate a purely spatial even stress probe on a strictly guarded
positive-time slice:
\[
 F_0=\sum_{\boldsymbol x}h_{\boldsymbol x}
      \sum_a F_{13}^a(\boldsymbol x)F_{23}^a(\boldsymbol x),\qquad
 F=F_0-c .
\]
All magnetic clovers are full four-leaf native clovers and the real
weights \(h\) can absorb the physical normalization. This magnetic
component alone is **not** the canonical full stress tensor with
electric terms retained. The exact connected reduction below holds
for any guarded gauge-even F; the quantitative bound here is for
this magnetic probe.

## Gauge Ward quotient and the exact descendant

Let \(\mathcal F_e^a=X_e^a F_0\) be the actual left link gradient,
with derivative on every forward and inverse leaf. For
\(e:x\to y\), a gauge parameter \(\eta_x\) has tangent
\(\eta_x-\operatorname{Ad}U_e\eta_y\).
Gauge invariance of \(F_0\) gives the pointwise covariant relation
\[
 \sum_{e:x\to\cdot}\mathcal F_e
 -\sum_{e:\cdot\to x}\operatorname{Ad}U_e^{-1}\mathcal F_e=0 .
\]
It kills any genuine gauge tangent **before** a reflected norm.
Any optional field-dependent gauge tangent in an odd derivation
also has a null whole defect-times-F reflected class by guarded
Ward, even if the tangent has nonzero local divergence.

For the actual odd derivation with parameter \(\xi\), the pinned
endpoint rule gives exactly
\[
 d_\xi F=\frac g2\sum_{x,a}\lambda_x^{aT} C
  \sum_{i=1}^3\gamma_i\xi_x
 \big(\mathcal F_{(x,i)}^a+
      (\operatorname{Ad}U_{x-i,i}^{-1}\mathcal F_{(x-i,i)})^a\big).
 \tag{1}
\]
Each conditional coefficient lies in one spatial slice.
The relative sign in the covariant gauge divergence is minus,
while the two link-induced spinor rows in (1) add. No replacement
of the gamma-weighted sum by the covariant divergence is possible.
For example already at the flat-field linearization take one
Abelian color, links depending only on \(x_3\), \(A_3=0\),
\(A_2=0\), and period-four profile \(A_1=(0,1,0,-1)\). The
quadratic jet of the uniform probe is
\(\sum_{x_3}(\delta_3 A_1)(\delta_3 A_2)\), up to the common square
of the native clover normalization. At this profile its
\(A_2\) derivative is \(-\delta_3^2 A_1=A_1\), and the \(i=2\)
endpoint terms add. This is transverse to the gauge tangent,
not a color-gradient or a small Fourier momentum. This
checks nonvanishing of a **coefficient**, not of a propagated odd
continuum state.

## Connected double variation in one signed normalization

Let \((X,Y)=\omega_{\rm AP}((\Theta X)Y)\) with original \(Z_N\), and
write \(\mathcal W_F=\Re(F,\{d,e\}F)\). For each guarded original
odd variation \(B_d\), the original one-Ward identity gives
\([B_d]=[d1]=0\) in the graded reflected space. Thus
\([B_d(F_0-c)]=[B_d F_0]=[dF_0]\), and likewise for e. This removes
the identity subtraction, all its cross terms, and pure gauge
null parts **at the class level**, not by omitting contacts in
an unreflected insertion. In particular the exact original
double-variation combination, with the full reflected products and
derivative-on-defect retained, is
\[
 \mathcal W_F+\Re\,\omega_{\rm AP}(R_{\rm odd}(\Theta F)F)
 = \sum_{u=d,e}
   \|B_u(F_0-c)\|_{\rm AP}^2
 = \sum_{u=d,e}\|uF_0\|_{\rm AP}^2 .
 \tag{2}
\]
This is the connected odd Gram; no odd disconnected expectation
survives fermion parity. If the proposed even translation is a
difference of two stationary pairings with the entire even probe
shifted, the identity subtraction also cancels in that **difference**.
Consequently the aggregate residual relative to that proposed
translation consists of the explicit degree-one norms (1) minus
that even shift. The derivative-on-defect and same-side products
cannot be bounded independently and then claimed to yield another
unsuppressed term.

## Quantitative upper with summed native coefficient and original \(Z_N\)

Compactness bounds the derivative of each native clover with respect
to an incident link by a finite constant. Product differentiation
and the bounded size of the link/plaquette incidences imply
\[
 \sum_e|\mathcal F_e|^2
  \le C\sum_x |h_x|^2
      \big(|F_{13}(x)|^2+|F_{23}(x)|^2\big).
\]
The coefficient in (1) therefore has squared spatial/color
\(\ell^2\) norm bounded by the right side times
\(C g^2\|\xi\|_\infty^2\), with no triangle factor proportional to
the spatial volume. Use the actual one-slice positive gauge
multiplication marginal of the original signed physical transfer,
and the native coherent CAR relative form for a summed single-slice
coefficient on both sides. Spectral weighted Young between the two
empty arcs bounds its actual reflected norm by a fixed constant
times that coefficient-square mean (all powers are from the
original AP trace). The physical one-slice plaquette mean on
\(N^4\), \(\beta=4\log N/K\), fixed \(K>0\), real \(m_N\to0\)
gives \(\omega_{\rm AP}|F_{ij}(x)|^2=O(\beta^{-1})\).
The complete connected upper is therefore
\[
 \sum_{u=d,e}\|uF_0\|_{\rm AP}^2
 \ \le\
 \frac{C g^2}{\beta}
      \big(\|\xi_d\|_\infty^2+\|\xi_e\|_\infty^2\big)
      \sum_x |h_x|^2 ,
\]
using the declared bare finite normalization of (1). The same
inequality at multiple strictly supported slices can be combined
by Hilbert norm triangle with each physical smearing weight, not
with a new partition. This controls the full signed sum (2) in
microscopic units, without restored SUSY. It is not a bound of
order one after arbitrary engineering source rescalings. In
particular \(h_x=a^{-4}a^3 h(ax)\) and
\(\xi_{\rm cell}=a^{-1/2}\xi_{\rm phys}\) make the displayed
upper scale as \(g^2 a^{-6}/\beta\) before any additional stress
renormalization. It gives no critical long-distance lower. The
native temporal-electric stress terms, the physical even
translation lower, and the renormalized evolved descendant
remain to be controlled. No score credit.
