# Exact first-page lift of every nonconstant undifferentiated pure-b invariant in SU(2) holomorphic BF

This is a separate formal twisted-algebra result, not an extension to the nonperturbative physical higher-dimensional overlap composite hierarchy. Work in the exact LLC v2 graph and relative local holomorphic jet prescription with pure \(\mathcal N=1\) SU(2), no matter.

## 1. General unshifted one-loop b-polynomial result

The three-edge rooted Laman graph of LLC v2 Eq. (2.3) with \(n=1\) is the triangle with two cubic pure gauge interactions and one insertion. Use the same precise source and contractions as the reviewed LLC benchmark: user source commit f927e3492c1c8b730026041478fcc8ab62741a4a, main.tex blob 03cf6561b8a6c42e03b77ed6a5c686c1da0d7363, Eq. 2.3 (lines 4058–4075), Eqs. A.20, W-fibre, 1.25 and D-lambda, and benchmark PR946 head 2d9a93b82e8fe94a80917591c10a662a6266500f, blob 37c14858fe822be588ceb002fb2cffb6d21a86d5 §§1–4. The independently verified quadratic coefficient there is
\[
 Q_1\sum_a b_a^2=-\frac{C_A g^2}{32\pi^2}\partial^{\dot\alpha}(b_a\partial_{\dot\alpha}c^a)
\]
where the dotted raise is the stated LLC one, and holomorphic \(+\) is suppressed in the remainder of this note.

For any polynomial \(P(b)\) of undifferentiated even b letters, both triangle edges incident on the marked insertion must differentiate b there and c at their other endpoints. Thus the insertion dependence is exactly its symmetric Hessian \(P_{AB}=\partial_{b_A}\partial_{b_B}P\). The remaining physical edge contracts one pair between the two bcc interaction vertices, giving the same two ordered surviving outputs and color tensor as in the quadratic benchmark. The zero-displacement triangle kernel is \((\lambda_1\lambda_2)/2\) on the two interaction vertices; their remaining output b and c are differentiated, and the uncontracted root polynomial Hessian carries no independent input derivative. No extra derivative of the spectator insertion polynomial is supplied by this rooted triangle. The two odd-ordered outputs have their relative minus from the left exterior derivative as before. Therefore set
\[
 X^{DE}:=
 \partial_{\dot\alpha}c^D\,\partial^{\dot\alpha}b^E
 -\partial_{\dot\alpha}b^D\,\partial^{\dot\alpha}c^E .
\]
The exact one-loop formula in the same LLC normalization is
\[
 \boxed{\quad Q_1P=
 -\frac{g^2}{128\pi^2}\,
 P_{AB}\, f_{ACD} f_{BCE}\,X^{DE}. \quad}
\]
For \(P=\sum b_a^2\), \(P_{AB}=2\delta_{AB}\), and \(\delta_{DE}X^{DE}=2\,\partial^{\dot\alpha}b_a\,\partial_{\dot\alpha}c^a=2\,\partial^{\dot\alpha}(b_a\partial_{\dot\alpha}c^a)\); hence this reproduces the reviewed coefficient including its sign and factor. At fixed unshifted \(P\), the formula follows from the same ordered triangle fibre computation, not by treating the quantum differential as a derivation of the naive polynomial product. In BK v3 Eq. (3.36) the corresponding Hessian expression has its own overall BF coefficient, with the same color and alternating derivative tensor. No identification of unmatched BK and LLC loop constants is required.

## 2. Exact restriction and injectivity on invariant polynomials

In SU2 with \(f_{abc}=\epsilon_{abc}\),
\[
 \sum_C f_{ACD}f_{BCE}=\delta_{AB}\delta_{DE}-\delta_{AE}\delta_{BD}.
\]
A complex polynomial of b invariant under the adjoint compact SU2 action is \(P=f(u)\), \(u=\sum_a b_a^2\). To see this without an invariant-theory theorem, on real \(b\) the compact adjoint action is the rotation group, transitive on each sphere. Restrict \(P\) to \(b=(t,0,0)\): a rotation maps \(t\) to \(-t\), so that polynomial is even, hence a polynomial in \(t^2\). Thus \(P=f(|b|^2)\) on the real vector space, and equality of complex polynomials follows. In particular, such a polynomial is \(Q_0\)-closed by the tree gauge derivation.

For this P its Hessian is \(2 f'(u)\delta_{AB}+4 f''(u)b_A b_B\), with
\[
  \delta_{DE}\operatorname{tr}P''-P_{DE}
  =4\bigl[(f'+u f'')\delta_{DE}-f'' b_D b_E\bigr].
\]
Take a **formal Cartan restriction** of the full holomorphic jet algebra, all b and c jets along one unit adjoint \(H\). This is not a restriction of the physical measure or a claim that interacting gauge fields are Cartan-valued. On this restriction \(u=b_H^2\), the \(u f''\) and \(f''b_H^2\) terms cancel. Consequently
\[
 \boxed{\quad
 (Q_1 f(u))\big|_{H}
 =-\frac{g^2}{16\pi^2} f'(b_H^2)\,
       \partial^{\dot\alpha}(b_H\partial_{\dot\alpha}c_H).
 \quad}
\]
The free polynomial times the displayed odd derivative monomial is nonzero for every nonconstant \(f\) in characteristic zero. This is literal algebra in the holomorphic jet exterior-polynomial ring: the b and its two first derivative even jets are independent, and the two corresponding first derivative odd c jets are independent. Multiplication by the nonzero even polynomial \(f'(b_H^2)\) cannot annihilate this exterior monomial combination.

Under this same formal Cartan restriction every classical \(Q_0\)-image in the relative b,c holomorphic jet complex vanishes. Indeed \(Q_0 c\) and \(Q_0 b\) are Lie brackets of the retained letters (and their jet derivatives), so evaluating each jet on the same Cartan subalgebra kills every bracket; its graded polynomial derivation has the same property. Thus the displayed nonzero \(Q_1 f(u)\) is not a \(Q_0\)-boundary. This also shows that every nonzero \(f(u)\) is itself a nonzero classical class when compared with a boundary (its Cartan restriction is nonzero).

If \(f(u)+\hbar P_1+\cdots\) were a quantum cocycle with this leading class, the first lift equation would require \(Q_1 f(u)=-Q_0 P_1\). The Cartan read shows no such \(P_1\) exists for any nonconstant \(f\); arbitrary allowed mixed b,c derivative corrections do not evade the Cartan test. Hence within this exact relative formal twisted prescription **only constants from the derivative-free pure invariant b-polynomial sector survive the first differential** (or, equivalently, the restriction of the first differential to this sector has kernel precisely the constants).

This result is not the statement that all twisted BPS operators vanish, and it does not classify derivative-containing or mixed-gauge-sector operators. It also does not infer the physical image of any independent higher-weight renormalized curvature composite. The earlier same-physical signed overlap proof checked only the degree-two curvature-square lift. Extending this formal Cartan first-page result to higher fixed physical operators would still require the actual complete normalized weak-order Ward/source-mixing comparison for those operators, including the contact prescription, and cannot decide flat effects.

Independent review (944math, December 28): Narrow conditional-on-exact-root-kernel ACCEPT Hessian formula and Cartan obstruction: two root legs necessarily differentiate P twice, remaining b-c edge supplies same X^{DE}; coefficient −g²/128π² ×2δ×CA×2 gives −CAg²/32π². For SU2 Hessian trace δ−P_DE=4[(f′+uf″)δ−f″bb], Cartan cancellation leaves 4f′ X_HH=8f′ derivative, −g²/(16π²). Crucial exact rooted kernel must be λ1λ2/2 on two interaction surviving fields only, root at zero so no λ_root derivative on spectator Hessian; the pinned unshifted triangle specifies that. Formal Q0 Cartan annihilation and nonzero polynomial/exterior monomial obstruction valid relative b,c jet algebra, not physical higher products. Signed 944math.
