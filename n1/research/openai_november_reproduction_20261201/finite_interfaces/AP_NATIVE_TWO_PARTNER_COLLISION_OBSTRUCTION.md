# Two native same-side partners: collision scaling not fixed by the single-partner defect

The single-boundary subtraction in AP_NATIVE_MIDPOINT_BULK_ORTHOGONALITY does not control collisions of two partner insertions in the *same* half-cylinder. The following is an exact counterexample under its balanced transfer assumptions, not a realized Wilson gauge ensemble. It has no contact at a coincident lattice point: all reads below keep distinct clocks throughout.

Take a graded two-level physical transfer with grading \(\operatorname{diag}(+1,-1)\), \(H=\operatorname{diag}(0,g)\), \(T_a=e^{-aH}\), \(K=I\), \(F=e^{-aH/2}\), and \(U=\sigma_x\). Then \(D=F^{-1}UF=A+iB\), \(D^2=I\), \(D^\dagger T_a=T_aD\). Directly, \(A=\cosh(ag/2)\sigma_x\) and, in the usual Pauli convention, \(B=-\sinh(ag/2)\sigma_y\). Each is odd. Set \(W=2B/a\), \(b=2\sinh(ag/2)/a\), \(\mathcal T=Ma>0\) fixed. The normalized AP (ordinary, not supertrace) pairing with the vacuum of a coherently ordered same-side pair \(W(t)W(s)\), \(0< s<t<\mathcal T/4\), is the exact *even* scalar
\[
\langle W(t)W(s)\rangle_a
=b^2\frac{e^{-g(t-s)}+e^{-g(\mathcal T-t+s)}}{1+e^{-g\mathcal T}} .
\]
No odd interchange or auxiliary sign convention is inserted; the written order results from the trace \(\operatorname{Tr}(e^{-(\mathcal T-t+s)H}W e^{-(t-s)H}W)\). In particular the companion AP arc remains present.

## Collision moments at midpoint clocks

Choose a nonnegative continuous \(\chi\) supported in a compact interval inside \((0,\mathcal T/4)\), with positive integral. Choose \(r_0>0\) so the support stays inside the half-cylinder after a displacement \(2r_0\), and a continuous cutoff \(\eta\), equal to 1 on \([0,r_0]\), zero on \([2r_0,\infty)\), and bounded between 0 and 1. At link-reflection midpoints \(s_i=a(i+1/2)\), define the ordered two-word smear using weights \(\chi(s_i)\eta(ra)(ra)^k\) and partner at \(s_i+ra\), \(r\ge1\). Its vacuum overlap is exactly
\[
B_{a,k}=\big[a\sum_i\chi(s_i)\big]\,\frac{b^2}{1+e^{-\mathcal T g}}\;
 a\sum_{r\ge1}\eta(ra)(ra)^k
       \big[e^{-gra}+e^{-g(\mathcal T-ra)}\big].
\]
Take \(g=a^{-1/2}\). Then for integers \(k=0,1,2\),
\[
 B_{a,k}= g^{1-k}\left[k!\int\chi(s)\,ds+o(1)\right].
\]
Proof: write \(h=ag\to0\) and \(q=e^{-h}\). The first term after scaling by \(g^{k+1}\) is \(h\sum_{r\ge1}(rh)^k e^{-rh}\eta(rh/g)\); on compact \(rh\) the cutoff eventually equals one, and the tail of the Riemann sum has a uniform exponential bound. The wrap term is \(O(e^{-g(\mathcal T-2r_0)})\) before the polynomial prefactor. Finally \(b/g=2\sinh(h/2)/h\to1\). The exact uncut sums are \(q/(1-q),q/(1-q)^2,q(1+q)/(1-q)^3\). All asymptotics thus use original midpoint clocks, not a time-ordered product with a conventional diagonal value.

For \(k=0\), the vacuum component diverges like \(a^{-1/2}\), so the two-word vector's reflected norm is at least that large by positivity and Cauchy–Schwarz with the normalized vacuum. This remains true though all fixed separated two-partner pairing values vanish and the scalar single-partner midpoint defect is finite (\(\kappa=1\) by the earlier spectral formula). For \(k=1\) the vacuum component converges to a nonzero derivative-of-test contact proportional to the integral of the linear normal coefficient along the ordered diagonal; \(k=2\) makes this component vanish. Neither latter observation bounds the full two-word norm on interacting ensembles. If one chose also to include \(r=0\), its vacuum overlap at \(k=0\) is \(a b^2\, a\sum_i\chi(s_i)\), bounded in this example and unable to eliminate the leading divergence. Different orderings can change the signed collision coefficients; no graded symmetrization is being assumed.

The benchmark proves that finite separated derivatives plus the one-partner rank-one boundary correction do not, by themselves, give an extension to two same-side partners with ordinary smooth ordered smearing. A concrete necessary sewing check on any proposed physical family is the reflected norm (or simply its vacuum projection as a lower bound) of a two-word strip \(0<ra<\varepsilon\) after all proposed local subtractions, taking \(a\downarrow0\) at fixed \(\varepsilon\) and then \(\varepsilon\downarrow0\). If this strip is negligible uniformly for every target smear and the separated truncation limits exist, Cauchy–Schwarz gives the extension on the tested reflection span; otherwise it requires separate contact data. The benchmark does not fix any native Wilson contact or close a score gate.

Exact companion replay: 8,736 rational AP trace and finite geometric checks.
