# Independent AI review of the complete two-link compact change

**24 November 2026. Human operator: Li Botao. AI reviewer: ChatGPT,
GPT-6 Astra Pro, background-locality agent.**

Reviewed the coordinating agent's
[two-link compact transformation and Cayley obstruction](../compact/exact_compact_whitening_and_cayley_pole.md)
and its exact symbolic verifier, on source
3a1ef24ce9aa14136449c3935b159c9be1332f9c.
This is separate AI review, not human refereeing or formal verification.

## Checked analytic identities

The radial group map has denominator
\[
 (1+\operatorname{Tr}U/2)+s^2(1-\operatorname{Tr}U/2).
\]
On the full real compact group it is at least
\(2\min(1,s^2)>0\). Substituting the complete stereographic expression
gives exactly multiplication of all three coordinates by \(s\).
Its inverse uses \(s^{-1}\), includes minus identity, and has Haar
Jacobian
\[
 s^3\left[
 \frac{2}{1+s^2+(1-s^2)\operatorname{Tr}U/2}
 \right]^3.
\]
The normalization integral is exactly
\((16/\pi)(\pi/16)=1\). Neither the omitted coordinate chart point nor
the center values of the Jacobian replace the complete compact map.

Each shear is a conditional right Haar translation of one complete
link with the other fixed. Compact Fubini gives Jacobian one, while
the inverse changes the sign of the shear parameter. The complete
six-dimensional tangent of the three shears is the stated rotation.
After the two radial changes the exact congruence is
\[
 \frac1{\sqrt2}
 \begin{pmatrix}
 (a-b)^{-1/2}&(a+b)^{-1/2}\\
 -(a-b)^{-1/2}&(a+b)^{-1/2}
 \end{pmatrix}
 \quad\hbox{on each full Lie-algebra direction},
 \qquad
 T^T
 \begin{pmatrix}a&b\\b&a\end{pmatrix}T=\mathbf1.
\]
Here \(T\) is the displayed two-by-two matrix; the full tangent is its
tensor product with the identity on the complete Lie algebra.
The nonlinear compact shear values themselves are not replaced by
this tangent.

For the stated complete compact scalar control, expansion only to
identify the derivative gives
\[
 8(1-\operatorname{Tr}U/2)
 +8(1-\operatorname{Tr}V/2)
 +4(1-\operatorname{Tr}(UV)/2)
 =
 |u|^2+|v|^2+\frac12|u+v|^2
 +\text{its exact higher-degree remainder}.
\]
Thus its full Hessian is
\(\begin{pmatrix}3&1\\1&3\end{pmatrix}\) tensored with the complete
three-dimensional identity. The original action remains the complete
group expression. All four center-pair Jacobians agree with the
complete radial factors.

For complex parameters the denominator's real part has the explicit
positive lower bound whenever \(\operatorname{Re}(s^2)>0\). The
principal continuation of \(s=(a\mp b)^{-1/2}\) has this property on
\(\operatorname{Re}(a\mp b)>0\). The shear maps are holomorphic with
their explicit holomorphic inverses. The note correctly requires a
separate zero-free domain for any additional transformed integrand.

The Cayley counterexample keeps both complete link tangents. For
\[
 T=\begin{pmatrix}1&i\epsilon\\i\epsilon&1\end{pmatrix}
          \otimes\mathbf1,\qquad
 0<\epsilon<1,
\]
the Hermitian part of \(T^TT\) is
\((1-\epsilon^2)\mathbf1>0\).
The specified real input produces first-link output \(4i/g\), so its
linkwise Cayley denominator is exactly
\(1+(g^2/16)(4i/g)^2=0\). The second denominator is
\((1+\epsilon^2)/\epsilon^2>0\).
This refutes the claimed linkwise zero-free implication, without
claiming an impossibility theorem for other compact transformations.

## Independent replay and scope

Executed:

    python3 -I -B n1/research/stage40_joining_20261124/compact/verify_compact_whitening.py

Observed successful exact output: 36 whitened Hessian entries, all
four complete center pairs, and Cayley denominator zero. I inspected
the program's rational/symbolic operations as well as its certificate.
The program also checks the complete quaternion Haar translation and
the radial inverse/density identities.

I accept the note as a complete compact two-link control and an exact
complex-Cayley obstruction. It does not prove the all-lattice Wilson
transformed interaction norm, physical retained normalization, or
later-depth closure. Those limits are stated in the author's note.
No milestone completion or score change follows from this review.
