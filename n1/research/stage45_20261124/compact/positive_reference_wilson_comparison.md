# Complete positive-reference comparison with the Wilson action

**24 November 2026, Pacific date. Human operator: Li Botao. AI author: GPT-6 Astra Pro,
compact agent. Parent: [Issue 72](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/72).**

The reference is exactly
[positive_compact_reference.md](../../stage40_20261124/reference/positive_compact_reference.md),
not an asserted nonlinear physical output. Retain its full covariant
square, all six plaquette orientations, every integer displacement, and
every winding path. Use the already defined constants of
[positive_reference_localization.md](../../stage40_connected_20261124/compact/positive_reference_localization.md),
equations (1)--(2):

\[
 c=\frac{\alpha}{722},\qquad
 M=\sqrt{M_K+c}
       \left(\frac{1+e^{-\sigma_+}}{1-e^{-\sigma_+}}\right)^4,
 \qquad \alpha=(2/\pi)^{12}.
 \tag{1}
\]

The conclusion, on every real compact field, is

\[
 \boxed{\displaystyle
 cS_W(U)\le S_j^+(U)\le(c+M^2+1)S_W(U).}
 \tag{2}
\]

All constants are independent of depth, volume, holonomies, and coupling.
No small-curvature hypothesis occurs.

## 1. Complete covariant convolution

For one fixed plaquette orientation use the source's coefficients
\[
 a_z=\bigl(\sqrt{K_{j,\mu\nu}-c}\bigr)(z),\qquad
 |a_z|\le\sqrt{M_K+c}\,e^{-\sigma_+|z|_1}.
 \tag{3}
\]
Equation (1) is the exact geometric-sum upper bound
\(\sum_z|a_z|\le M\). The norm on Hermitian matrices in the localization
proof is \(\|f\|_2^2=\operatorname{Tr}(f^2)/4\).
For every displacement, unitarity and translation of the finite torus give
\[
 \sum_x\|P_{x,z}f_{x+z}P_{x,z}^{-1}\|_2^2
       =\sum_x\|f_x\|_2^2.
 \tag{4}
\]
This holds separately for every winding label. In particular no
periodized scalar coefficient is substituted for a full transport.
Minkowski's inequality in the Hilbert space of all these matrices yields
\[
\begin{split}
 \left(\sum_x
  \left\|\sum_z a_zP_{x,z}f_{x+z}P_{x,z}^{-1}\right\|_2^2
                \right)^{1/2}
 &\le\sum_z|a_z|
       \left(\sum_x\|f_x\|_2^2\right)^{1/2}\\
 &\le M\left(\sum_x\|f_x\|_2^2\right)^{1/2}.
\end{split}
 \tag{5}
\]
Absolute summability in (3) justifies the complete infinite sum. The
argument requires neither commutativity of transports nor positivity
of their individual Fourier coefficients.

## 2. Exact single-plaquette inequalities

With the source's \(w=\operatorname{Tr}W/2\in[-1,1]\) and
\(f=-i(W-W^\dagger)\),
\[
 \|f\|_2^2=2(1-w^2)
       =2(1+w)(1-w)\le4(1-w),
 \tag{6}
\]
and
\[
                    2(1-w)^2\le4(1-w).
 \tag{7}
\]
The local Wilson action is \(4(1-w)\), including at \(W=-I\).
Sum (5)--(7) over every plaquette orientation. The exact three terms in
the positive reference satisfy
\[
\begin{split}
 c\sum_p\|f_p\|_2^2&\le cS_W,\\
 \sum_{x,\mu<\nu}
     \left\|\sum_z a_zP_{x,z}f_{x+z,\mu\nu}P_{x,z}^{-1}\right\|_2^2
                    &\le M^2S_W,\\
 2\sum_p(1-w_p)^2&\le S_W.
\end{split}
 \tag{8}
\]
This proves the upper half of (2). The lower half is the exact
nonnegative identity (10) of the source reference theorem:
\[
 S_j^+-cS_W=
 \sum_{x,\mu<\nu}
     \left\|\sum_z a_zP_{x,z}f_{x+z,\mu\nu}P_{x,z}^{-1}\right\|_2^2
       +2(1-c)\sum_p(1-w_p)^2\ge0.
 \tag{9}
\]
At depth zero the source identity remains \(S_0^+=S_W\).

## 3. The actual finite positive reference

The exact positive localization splits
\[
 S_j^+=S_{j,\le L}^++S_{j,>L}^+,\qquad S_{j,>L}^+\ge0.
 \tag{10}
\]
For every permitted cutoff its fixed core and local atoms retain
\((c/2)S_W\). Consequently
\[
 \boxed{\displaystyle
 \frac c2S_W\le S_{j,\le L}^+
            \le S_j^+\le(c+M^2+1)S_W.}
 \tag{11}
\]
The entire tail still occurs in the physical interaction. Equation
(11) does not delete it or bound its opposite sign by zero.

## 4. Physical scope

Equations (2) and (11) verify a global reference-measure hypothesis for a
terminal compact source estimate. They do not compare the actual
integrated scalar output with this reference. If that output is written
relative to \(S_j^+\), its complete scalar compensator is retained with
its exact coefficient, including any term multiplied by \(g^{-2}\).
Smallness of that compensator and actual next-input closure remain to
be proved. No reflection-positivity property of \(S_j^+\) is used here.
