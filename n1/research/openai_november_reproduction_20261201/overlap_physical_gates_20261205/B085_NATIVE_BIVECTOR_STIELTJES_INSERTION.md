# Native bivector dressing: one true bivector or two true odd curvature insertions

Keep the admitted Wilson operator \(M\), AP shifts, \(T=M^\dagger M\), \(D\) and \(\Omega=\Pi_gF\Pi_g\) as in the native signed Ky Fan gate. In particular the reader can depend on the links and the full original sources; \(\Pi_g\) may be the actual shifted/deflated spectral projector. Set \(Q=(1-D^\dagger)\Omega(1-D)\ge0\), \(K=f(T)Qf(T)\), \(f(x)=(1+\sqrt x)^{-1/2}\). In the exact canonical decomposition \(T=I+G_++C_0+C_1+C_2\), \(C_1\) is odd and \(C_2\) is grade two in spin, and all are actual spin-ordered AP Wilson operators. Put \(A=\frac14\operatorname{Tr}_{\rm spin}(T)\otimes I_{\rm spin}\), \(E=(T+\Gamma T\Gamma)/2=A+C_2\), \(O=C_1\), where \(\Gamma=\gamma_5\) and the tensor order in \(A\) means restoring the spin identity in its original slot. Complete positivity of the two conditionings implies the same uniform admitted lower and upper bounds for \(A,E,T_\pm=E\pm O\), since \(T_+=T\) and \(T_-=\Gamma T\Gamma\). These are algebraic comparison operators on the same field, not substitute measures or source readers.

Let \(Q_\pm=(Q\pm\Gamma Q\Gamma)/2\). For spin grade-two projection \(\mathcal P_2\), the exact decomposition has:
1. \(f(A)\mathcal P_2Q\,f(A)\);
2. on \(Q_+\) a correction with one inserted actual \(C_2\);
3. on \(Q_+\) a correction with two inserted actual \(C_1\)'s (in an individual sandwich possibly on different sides of the reader);
4. on \(Q_-\) a correction with one inserted actual \(C_1\).
No Haar or lattice symmetry for the marked \(Q\) is assumed. The one-insertion vs two-insertion distinction precedes any physical integral or norm.

## Exact ordered expansion

The positive Stieltjes representation
\[
 \frac{1}{a+\sqrt x}=\frac1\pi\int_0^\infty\frac{\sqrt t\,dt}{(a^2+t)(x+t)},\qquad
 f(x)=\frac1\pi\int_0^\infty \frac{s^{-1/2}}{1+s+\sqrt x}\,ds
\]
follows first by \(t=u^2\) and scalar partial fractions, then from the ordinary square-root integral. Thus \(f(X)=\int R_X(t)\,d\mu(t)\), \(R_X(t)=(X+t)^{-1}\), for a fixed positive measure with \(\int (\ell+t)^{-1}\,d\mu(t)=f(\ell)<\infty\) at the actual admitted \(\ell>0\). Resolvent products all remain in their native left/right order.

Write unprimed and primed resolvents at independent parameters \(t,u\), and use index \(0\) for \(E\), not for the scalar \(A\). Let \(\Delta_\pm=R_\pm-R_0=\mp R_\pm O R_0\). The exact unsigned even combination of two sandwiches is
\[
 \begin{aligned}
 \frac12\sum_{\pm} R_\pm Q_+ R'_\pm -R_0Q_+R'_0
  &=\overline\Delta Q_+R'_0+R_0Q_+\overline\Delta'
   +\tfrac12\!\sum_{\pm}\Delta_\pm Q_+\Delta'_\pm,\\
 \overline\Delta&=\tfrac12 R_0 O(R_++R_-)O R_0.
 \end{aligned}
\]
The displayed average follows by one two-sided resolvent expansion; all three summands exhibit two actual odd curvature insertions. For the odd reader,
\[
 \tfrac12(R_+Q_-R'_+-R_-Q_-R'_-)
  =\tfrac12[(R_+-R_-)Q_-R'_+ + R_- Q_-(R'_+-R'_-)]
\]
with \(R_+-R_-=-2R_+OR_-\). Since \(\mathcal P_2\Gamma X\Gamma=\mathcal P_2 X\), these are the respective parity combinations of the actual \(K\) under the two Stieltjes integrals. Finally \(R_0-R_A=-R_0 C_2R_A\), so subtracting \(R_AQ_+R'_A\) from \(R_0Q_+R'_0\) gives exactly two ordered terms, each with one true bivector insertion. The scalar \(R_A\) commutes with the spin projection and \(Q_-\) has zero \(\mathcal P_2\).

## Original signed pressure and optional intrinsic source reduction

Taking trace norm is optional; in the original signed average retain all the above contractions with \(C_2^{\rm ctr}\) and original \(Ww/Z_A\) (with \(w=p_A\) or literal \(D_2\)), to preserve signs and use localized pins. As a uniform fallback, \(\|\mathcal P_2\|_{1\to1}\le6\) by the six normalized Clifford partial traces, and each extra resolvent costs at most \(\ell^{-1}\) under the positive integrals. One obtains
\[
 |\operatorname{Tr} C_2^{\rm ctr} K|
 \le C\,d_*
 [\|\mathcal P_2 Q\|_1+
 \|C_2\|\operatorname{Tr}Q+\|C_1\|\|Q_-\|_1+\|C_1\|^2\operatorname{Tr}Q].
\]
This can be parametrically sharper than treating the dressing's entire spin anisotropy as first order in \(C_1\). It does **not** suppress a genuinely bivector-polarized \(Q\), the explicit \(C_2\) insertion, or the signed outer average. There is no \(1/q\) or unmarked Pfaffian prefactor.

The native identity
\[
 Q=(I-D^\dagger D)\Omega+(D^\dagger-I)[\Omega,D]
\]
is valid using overlap normality and \(D+D^\dagger=2D^\dagger D\); it allows signed intrinsic-source terms in the proof rather than postulating a spin-isotropic source. In the exact commuting bare case, \(\|Q-\Omega\|_1=\operatorname{Tr}(\Omega D^\dagger D)\); if the bare soft cutoff is \(g/b\), this costs \(O((g/b)^2\operatorname{Tr}\Omega)\), and if \(\Omega\) is even the odd \(Q_-\) drops exactly. Bare chirality alone imposes neither commutation of a true marked source nor absence of intrinsic bivector. In general \(\|Q-\Omega\|_1\le 2\sqrt{\operatorname{Tr}\Omega}\sqrt{\operatorname{Tr}(\Omega D^\dagger D)}+\operatorname{Tr}(\Omega D^\dagger D)\) by the two directional terms and the positive \(D^\dagger\Omega D\), without assuming a bare reader.

All scale claims here refer to original conditional matrices or commuting bare special cases as indicated; no actual integrated bivector, inverse moment, or B08.5 completion is obtained.

Exact finite-field replay exercises noncommuting independently parameterized resolvents and decomposition in 297 Clifford fixtures (109,905 checks). It does not replace the operator proof or evaluate a gauge integral.

## Pin-sensitive bound without a spatial supremum on both odd insertions

The even branch admits a zero-safe norm split directly at the true dressed source. With \(B=Q_+^{1/2}\), the cross contribution of either parity sign satisfies
\[
 \|\Delta_\pm Q_+\Delta'_\pm\|_1
 \le \|R_\pm(t) C_1 R_0(t)B\|_2\,
      \|R_\pm(u) C_1 R_0(u)B\|_2 .
\]
The signs remain available if contracting instead of taking this bound. The two same-side terms use
\[
 \|\bar\Delta(t)Q_+ R_0(u)\|_1\le
 \tfrac12\|R_0(t)C_1(R_+(t)+R_-(t))C_1R_0(t)B\|_2\,
        \|R_0(u)B\|_2 ,
\]
and its adjoint counterpart. For the linear C2 and odd-reader sectors use the same rule with \(Q_+^{1/2}\) or \(|Q_-|^{1/2}\), respectively; in the latter factorization the sign has norm at most one. Every norm is on the same \(U\), and Cauchy across the original positive weight \(Ww/Z_A\) applies only after selecting the literal branch. For single insertions \(C_i\), expanding the finite midpoint paths gives \(\|C_i\psi\|^2\le C\sum_x W_{\rm geo}(x)^2\|\psi(x)\|^2\), with \(W_{\rm geo}(x)\) a fixed-radius largest true collar plaquette chord along those paths. This follows by Cauchy over a bounded number of terms per site, unitary AP shifts, and summing over the finitely shifted inputs. It applies columnwise to the pinned Hilbert-Schmidt norms above. Thus the cross branch needs actual marked curvature-square overlaps with propagated reader columns, not the square of the ambient maximum curvature. The same-side ordered sandwich still requires a corresponding two-insertion estimate; uniform Wilson-gap bounds by themselves do not prove either needed gauge-weighted average.
