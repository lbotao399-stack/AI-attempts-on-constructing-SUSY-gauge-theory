# Filtered native source span: a sharp original midpoint-mask certificate

Use the original AP physical transfer \(T\ge0\), the full source map \(V:c\mapsto T^b O_c T^a/\sqrt{Z_N}\) into Hilbert–Schmidt amplitudes, and a fixed positive midpoint omission effect \(0\preceq E\preceq I\) acting there. For example, use multiplication by a positive effect at a resolved physical slice on the chosen leg; a sharp temporal convolution with signed Fourier coefficients is **not** necessarily such an effect. For two arc effects, the left and right multiplications commute, and the omission union is \(I-(I-P_L)(I-P_R)\).

Choose \(L\ge\|T\|\), integer \(d>0\), and \(W:c\mapsto (Vc)(T/L)^d\) for a right filter. Other leg choices work with the corresponding filters. Record
\[
   G=V^\dagger V,\quad C=W^\dagger V,\quad B=W^\dagger W,\quad D=W^\dagger EW.
\]
The unmasked \(C,B\) are the raw absolute-leg moment Grams with \(d,2d\) added transfers, respectively, at the **same spatial lattice, bare parameters, complete source and opposite leg**. Measure \(D\) on the padded amplitude at the corresponding doubled-leg midpoint, using the same operator \(E\) at the cut, not a fixed-circumference shifted source. All four use the original \(Z_N\); restore partition ratios to readings normalized by their own circumference. The aim is to bound \(J=V^\dagger EV\) without estimating a uniform compression on an entire energy band.

The exact abstract feasible set for \(J\) consists of those matrices for which one can find \(M\) with
\[
   0\preceq
   \begin{pmatrix}J&M^\dagger\\ M&D\end{pmatrix}
   \preceq
   \begin{pmatrix}G&C^\dagger\\ C&B\end{pmatrix}.
\]
Necessity uses \(E\) and \(I-E\). Conversely sandwich on the right by the pseudoinverse of the joint amplitude map \([V,W]\) on its range. The dominated form descends to that range even if either Gram is singular and represents a positive contraction there. Extend the contraction by zero. This proves sharpness for the abstract effect problem, not necessity of physical realizability by the selected slice observable.

For an inexpensive uniform test, the exact reference tail is \(G-C^\dagger B^+C\) since the orthogonal projection onto \(\operatorname{ran}W\) is \(WB^+W^\dagger\). Let \(\eta\) be the top relative eigenvalue of this tail against \(G\), and \(\epsilon\) the top relative eigenvalue of \(D\) against \(B\). Use the angular bound in WARD_NATIVE_ARC_MIDPOINT_RELATIVE_TAIL.md; both eigenvalues act on the respective Gram supports. One can evaluate the refit tail using unmasked data only, before paying for \(D\).

For a single nonzero source direction, normalize both \(v=Vc/\|Vc\|\) and \(w=Wc/\|Wc\|\), and put \(u=|\langle w,v\rangle|\), \(s=\sqrt{1-u^2}\), \(e=\langle w,Ew\rangle\). The exact directional interval with only this scalar data is
\[
 \big[(u\sqrt e-s\sqrt{1-e})_+^2,\ U(e,u)\big],\qquad
 U(e,u)=
 \begin{cases}
 1,& e\ge u^2,\\
 (u\sqrt e+s\sqrt{1-e})^2,& e<u^2 .
 \end{cases}
\]
In the nonsaturated upper case the rank-one effect along \(\sqrt e\,w+\sqrt{1-e}\,w_\perp\) attains the optimum, where \(v=u w+s w_\perp\) after fixing phase. In the saturated case an effect that is one on \(v\) and has complement eigenvalue chosen to achieve \(e\) works. The lower endpoint follows by replacing \(E\) with \(I-E\). Use zero and one if \(Wc=0\) and \(Vc\ne0\). The corresponding scalar lower endpoint can reject a proposed small-loss cutoff as well as the upper endpoint certifying it.

The included exact tests reproduce the nontrivial rational fixture \(\eta=2/9,\epsilon=5/294,\|J\|_G=1/7\), plus extremal two-dimensional effects and their complements. No original physical \(D\) or all-volume Ward sign is available.
