# A strictly negative scalar mass root in the fixed-depth October conditional law

Fix the depth \(k\ge2\), \(L=3^k\mid N\), and identity terminal gauge links. Use the actual joint tagged October gauge and normalized W5 Majorana history of [PR 189][history], with its original thermal fine fermion seam and all earlier compact histories. Let \(\mathscr D_k\) be the matrix of the degree-two terminal retained exponent \(-\chi^T C\mathscr D_k\chi/2\) in the exact normalized output, at zero original sources. At a terminal site \(x\), define the scalar projection
\[
 F_{k,N}(m,g)=\frac1{12}\operatorname{Re}\operatorname{tr}
      \sum_y \mathscr D_k(x,y)\,\mathcal T(y,x).
\]
Use the identity terminal gauge transport and the original spin seam sign along the shortest coordinate path \(\mathcal T\), with ties chosen translation invariantly. This is the identity value of the gauge-invariant transported terminal scalar.

There is a constant \(\alpha_k>0\) depending on the fixed kernel coefficients and depth, with
\[
 \alpha_k\ \ge\ \frac{61}{81\Lambda_k},
\]
where \(\Lambda_k\) is a uniform upper spectral bound on the gauge-only Hessian in the nonforest principal Pauli angle coordinates. For \(g\) small and \(N\) with negligible thermal winding error, the actual same-sea scalar has a unique simple root in a fixed small signed interval, and
\[
 m_{k,N}(g)=-\alpha_k g^2+O_k(g^3+e^{-c_kN}).
 \tag{1}
\]
Thus on the specified logarithmic coupling scale the root is strictly negative and of order \(g^2\). This is an actual fixed-terminal conditional scalar, with no replacement of the compact gauge probability by a Gaussian for the root. The constant arises from the proved first weak-coupling coefficient in [PR 193][correction].

## Schur energy of the constant terminal field

First use periodic spin as a reference for the local coefficient. The common gauge stationary history at identity terminal links is the identity at every level. Use W5's literal unrescaled centered average \(Q_j\) and the positive penalty \(a_j\) at each level. For real fields in a small neighborhood, the internal matrix \(M(U)\) has the fixed-depth gap. Write \(B(U)\chi\) for the terminal-to-internal source map \(a_{k-1}Q_{k-1}^T\chi\) in the last internal slot, and \(x(U)=M(U)^{-1}B(U)\chi\). The quadratic at that fixed history is the exact Schur operator
\[
 D_{\rm ret}(U)=a_{k-1}I-B(U)^\dagger M(U)^{-1}B(U).
\]
The joint full operator applied to \((x,\chi)\) has first component zero and last component \(D_{\rm ret}\chi\). Taking the Hermitian part of its quadratic form at bare \(m=0\) gives
\[
 \operatorname{Re}\langle\chi,D_{\rm ret}(U)\chi\rangle
  = \tfrac12\sum_{e\ {\rm fine}}\|\nabla_{U,e}x_0\|^2
    +\sum_{j<k}a_j\|x_{j+1}-Q_j(U_j)x_j\|^2,\qquad x_k=\chi .
 \tag{2}
\]
This calculation uses the charge conventions only to identify the Berezin coefficient with the same Schur matrix. The Hermitian part is the literal nonnegative Wilson energy plus the positive pin errors.

For a constant terminal numerical spin-color vector \(q\) at each terminal site, the identity solution is a constant vector \(x_j=9^{j-k}q\) at each level \(j\): each \(Q_j\) sends a constant to nine times it on the next lattice. All the residuals in (2) vanish there. In particular \(x_0=L^{-2}q\).

## Positive lower bound from the fine plaquette curl

For a nonforest Pauli direction \(b\), set all its fine forest angles to zero and take the curve \(u=\tau b\). The derivative of the fine residual in (2) is \(R_e=\nabla_e x_0'(I;b)+L^{-2}J(b_e)q\), with a common orientation convention. Here \(J\) is the derivative of the adjoint color rotation. The gradient cancels when summing around a plaquette, leaving \(L^{-2}J((db)_p)q\) for the ordinary directed curl \(db\). Cauchy–Schwarz on the four bonds and sixfold plaquette incidence give
\[
 \tfrac12\sum_e\|R_e\|^2\ge
       \frac{L^{-4}}{48}\sum_p\|J((db)_p)q\|^2 .
 \tag{3}
\]
Every pin residual adds a nonnegative second-order square.

Let \(b\) be the centered Gaussian with covariance \(K=H^{-1}\) representing the leading coefficient in [PR 193][correction]. Then \(K\succeq\Lambda_k^{-1}I\) on all nonforest coordinates. Every fine plaquette has a nonforest edge because its four distinct bonds form a cycle. On Pauli coordinates the three derivatives \(J(e_a)\) are the coordinate cross products on adjoint color, with \(\sum_a\|J(e_a)q\|^2=2\|q\|^2\). Thus each expected squared curl action is at least \(2\|q\|^2/\Lambda_k\). Summing \(6N^4\) plaquettes in (3) gives
\[
 \mathbb E_K [\tau^2]\operatorname{Re}
      \langle\chi,D_{\rm ret}(U(\tau b))\chi\rangle
    \ \ge\ \frac{V_k\|q\|^2}{4\Lambda_k}.
 \tag{4}
\]
Here \(V_k=N^4/L^4\). This tests the original retained matrix at the same normalization.

In fact the fine forest removes exactly \(80N^4/81\) links. Counting each remaining link in its six plaquettes replaces (4)'s lower constant by \(61/(81\Lambda_k)\).

At identity the angle mean is exactly zero by common color conjugation. The first variation of the scalar stationary Pfaffian vanishes under the same symmetry. In the quotient of the order-\(g^2\) Taylor coefficients for the quadratic numerator and the body, the second scalar variation cancels and the cross term with the first scalar variation is zero. Thus the leading degree-two coefficient in [PR 193][correction] is precisely the covariance contraction in (4). This argument takes the Taylor coefficients in the gapped stationary chart. The numerator in the full compact integral remains the original Berezin polynomial, including singular histories. The rooted \(O(g^3)\) error in that PR applies to the full integral. In the periodic reference, translations by terminal cells preserve the Gaussian coefficient. Testing all twelve constant basis vectors and dividing by \(12V_k\) therefore gives the projected mass coefficient \(\alpha_{k,N}\) with the displayed positive lower bound.

## Thermal seam, infinite coefficient and simple root

In the periodic flat reference a normalized constant spin-color mode at each level maps by \(Q_j\) to the normalized constant at the next level. Its free scalar mass is transformed by \(d\mapsto a_j d/(a_j+d)\), directly by the Schur formula. Thus after \(k\) blocks it is exactly
\[
 f_k(m)=\frac{m}{1+m\sum_{j<k}a_j^{-1}} .
\]
The fixed signed mass interval can be shrunk so that its slope has a fixed positive lower bound. The \(g^2\) coefficient and the \(O_k(g^3)\) remainder have uniform first mass derivatives by [PR 193][correction].

The thermal seam can be moved to a plane at fine distance at least \(N/2-O_k(1)\) from the chosen terminal anchor, through the exact site spin signs at each level. The transport in the definition of \(F_{k,N}\) carries those same signs. Both \(f_k\) and the quadratic \(g^2\) coefficient can be compared through their connected rooted representations. Hopping, block paths and transport factors inside a support avoiding the seam agree with the periodic expression. Every affected support reaches the seam, so its sum at the anchor costs \(O(e^{-c_kN})\) by exponential support weights. This comparison also applies after one mass derivative. For the periodic coefficient, the finite-range reference expansions for \(K\), \(M_*^{-1}\) and all local vertices have the same atoms on the infinite cover up to wrapping supports. Their tail yields a limit \(\alpha_k\) with \(|\alpha_{k,N}-\alpha_k|\le C_ke^{-c_kN}\). In particular \(\alpha_k\ge61/(81\Lambda_k)\).

On the common signed interval, we have \(F_{k,N}(0,g)=\alpha_k g^2+O_k(g^3+e^{-c_kN})\) and the derivative \(f_k'(m)+O_k(g^2+e^{-c_kN})\). Fixed endpoint signs and the positive slope give a unique simple real root for sufficiently small \(g\) and sufficiently large \(N\). Its magnitude is \(O_k(g^2+e^{-c_kN})\). Expand \(f_k(m)=m+O_k(m^2)\) and the leading \(g^2\) coefficient about zero to obtain (1). When \(g^2=K_0/\log N\) with \(K_0>0\), the winding term and the \(g^3\) error are \(o(g^2)\), so the sign is strictly negative.

The same root lies in the signed mass rectangle of [the fixed-depth source comparison][clipped]. For \(g^2=K_0/\log N\) with \(K_0<c_k^{\rm clip}/4\), its absolute-to-signed conditional ratio tends to one and the weighted ordered coefficients retain the bounds of that comparison. The all-degree connected source and scalar pressure estimates apply on the root for every fixed \(K_0>0\). These conclusions concern the same fixed-depth pinned conditional law.

## Scope and replay

The estimate uses the exact fixed-depth conditional output at identity terminal links. It gives no unconditioned thermal Ward root or fixed-physical-resolution normalization. The canonical score is 40/100.

Human operator liukn-thp. OpenAI Codex derived the positivity and root estimates. A separate OpenAI Codex research agent reviewed the energy, sharp incidence constant, thermal transport and winding scope. Work under [Issue 119][issue] and [Stage 45][stage]. Main base 1393f147044ca7e3357b55e805cbdd4beca172c6 with PRs 189 and 193 pinned.

Run the exact combinatorial replay with Python.

~~~sh
python3 -I -B verify_history_positive_mass_shift.py
~~~

It checks all 39,366 plaquettes on the actual centered \(9^4\) fine lattice, the sixfold edge incidence, curl cancellation and the adjoint color factor. The finite toy covariance verifies the energy lower-bound arithmetic. The actual inverse-Hessian lower estimate is proved in (3)–(4).

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/119
[stage]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/72
[history]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/189
[correction]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/193

[clipped]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/192
