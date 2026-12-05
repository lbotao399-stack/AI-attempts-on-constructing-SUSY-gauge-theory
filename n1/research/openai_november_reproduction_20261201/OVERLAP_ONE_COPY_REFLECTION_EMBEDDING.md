# One-copy Majorana reflection embedding and the missing gauge-weight comparison

The following finite algebra distinguishes a legitimate free overlap positivity statement from a gauge-coupled one-copy claim. The [direct free Dirac overlap proof](https://arxiv.org/abs/1005.3751) (including their direct Majorana calculation in §IV on the free cubic AP torus, at the actual donor mass) is the external free input; the [November chiral assessment, reflection appendix](https://github.com/yang-mills-group/chiral/blob/main/docs/assessment-1.tex) uses a different auxiliary-versus-physical comparison, not finite positivity for every original Weyl word.

## Exact free two-copy embedding, including odd reflection

Use the project convention \(C^\top=-C,\ C^\dagger C=1,\ \gamma_0^\top C=-C\gamma_0\), so \(\bar C^{-1}=-C\). In a real adjoint link frame the overlap Dirac block obeys \(D^\top C=CD\), hence \(A=CD\) is skew. For independent odd Majorana fields \(\chi_1,\chi_2\) set
\[
 \psi=(\chi_1+i\chi_2)/\sqrt2,\qquad
 \bar\psi=(\chi_1^\top C-i\chi_2^\top C)/\sqrt2.
\]
Then \(\bar\psi D\psi=\tfrac12\chi_1^\top A\chi_1+\tfrac12\chi_2^\top A\chi_2\) since the cross terms cancel by skewness and Grassmann ordering. The constant Berezin determinant and orientation cancel in normalized expectation. For the ordinary antilinear link-reflection order reversal, \(\Theta\psi(x)=\gamma_0^\top\bar\psi(\theta x)^\top\) and \(\Theta\bar\psi(x)^\top=\gamma_0\psi(\theta x)\). The inverse transform is
\[
 \chi_1=(\psi-C^{-1}\bar\psi^\top)/\sqrt2,\quad
 \chi_2=-i(\psi+C^{-1}\bar\psi^\top)/\sqrt2 .
\]
The above identities give \(\Theta\chi_i(x)=C\gamma_0\chi_i(\theta x)\) for **both** \(i\). For the second, the conjugation of \(-i\) is essential. This maps the entire one-copy Grassmann algebra, including its odd order signs, into a reflection-stable subalgebra of the Dirac algebra. Match this displayed convention to the donor spin basis by a fixed constant change; do not infer a Pfaffian sign from a generic square root formula.

Consequently at the free AP background for which the actual Dirac theorem applies and the original normalization is nonzero, the normalized Dirac reflection quadratic form for any polynomial in \(\chi_1\) is exactly the original normalized single-copy Majorana quadratic form. This gives a free one-copy statement, not positivity on random gauge histories or twisted temporal holonomies outside that free theorem's hypotheses.

## The exact obstruction to simply carrying the argument through gauge integration

For a fixed gauge field, integrating the other copy multiplies the one-copy *unnormalized* correlator by the other oriented \(\operatorname{Pf} A_U\). Thus even a hypothetical interacting Dirac proof with gauge factor \(W\) would yield positivity of one-copy words only under additional \(W\operatorname{Pf} A_U\) weighting, not the original \(W\). It is not legitimate to divide inside a sector's vacuum or cancel a Pfaffian on its zeros. Even in a strictly positive-mass domain, multiplying by an arbitrary positive scalar function does not preserve reflection positivity. Reweighting preserves the positive cone if one has a genuinely reflected product \(r_+(U_+)\overline{r_+(\theta U_-)}\), or more generally a positive kernel with its own exact reflected rank-one decomposition on the relevant boundary (with all original seams and measures). If \(R=A^{-1}\) entrywise is suggested because a positive reflected kernel \(A\) represents the other-copy vacuum, positivity of \(A\) is not enough: \(\left(\begin{smallmatrix}1&x\\x&1\end{smallmatrix}\right)\succ0\) for \(0<x<1\) but its entrywise inverse has a negative eigenvalue. This is an algebraic counterexample to the inference, not a computed violation for this regulator.

A useful B02 target is therefore a *source-relative comparison* on exactly the finite physical test family: construct a truly positive one-copy auxiliary reflected form and prove that, with the actual common renormalized sources, physical normalization and both original AP arcs, their Gram matrices differ by a vanishing bound in the declared test norm. The difference must include the part of the second-copy vacuum weight that does not split across the reflection cut. Exponential locality of the one-body overlap donor does not imply the required relative normalized inverse-Pf or cut comparison. No B02/continuum reflected positivity or point is asserted here.

Independent review and 898 exact spin/Grassmann entries checked the identical second-copy antilinear sign, the original free-domain restriction, and the extra-copy gauge reweight obstruction.