# Native AP band-pass certificate for a dynamical smeared odd state

Keep the original Gauss-projected positive transfer, the actual AP signed vacuum, and the coherent source/contact completion. Take one real compactly supported spatial profile \(f\) and form the same source at each time: for example \(B_{N}(f)=r_Na_N^3\sum_x f(x)A_{N,x}\) from translates of the [balanced odd source](AP_NATIVE_BALANCED_ODD_SHORT_FLOOR.md), with any deterministic normalization \(r_N\). Source weights can instead be cell integrals. Grading and original Pfaffian convention are unchanged. Work with a fixed sequence of genuine masses, couplings and lattice spacings where the physical transfer exists and \(\mathcal T_N=Na_N\longrightarrow\mathcal T>0\). What follows applies to each finite real set of spatial profiles by polarization. It uses disjoint clocks only and does not require a renormalized contact bound.

Let \(C(j)\) be the native vacuum-normalized Gram of these Hermitian marked sources at an interior separation \(j\). In the [original two-arc gap representation](AP_NATIVE_ODD_SEPARATED_CLOCK_CONTRAST.md), \(C(j)=\int K_j(g)dM(g)\), \(K_j(g)=\cosh((N/2-j)g)/\cosh(Ng/2)\), where \(g\ge0\) is in lattice units and \(M\) is a positive matrix measure. Set \(d=\lfloor N/2\rfloor\), choose \(h>0\) with \(d-2h\) and \(d+2h\) disjoint interior clocks, and put
\[
 B_0=C(d),\qquad B_i=(C(d-ih)+C(d+ih))/2\quad(i=1,2).
\]
Even at odd \(N\), averaging the two arcs at these displaced clocks multiplies \(K_d\) by \(\cosh(ihg)\), exactly. At even \(N\) only three distinct reads remain by reflection. Put \(x=\cosh(hg)-1\). The first two positive moments under the **midpoint-weighted** measure \(M_d=K_dM\) are \(B_1-B_0\) and \((B_2-4B_1+3B_0)/2\). Infinity atoms have zero weight in all the actual reads, so the polynomial expressions refer to the finite-gap part.

For rational \(0<l<u<\infty\) define the measured contrast
\[
 Q=-\tfrac12 B_2+(2+l+u)B_1-(\tfrac32+l+u+lu)B_0.
\]
Its exact insertion is \(Q=\int (x-l)(u-x)dM_d\). This polynomial is nonpositive off \([l,u]\), is zero at its endpoints, and is at most \(c=(u-l)^2/4\) everywhere. In particular the stationary zero-gap contribution is adverse rather than supporting a certificate, and the extreme UV contribution is also adverse. Hence
\[
 M_d(l<x<u)\succeq Q/c,\qquad M(l<x<u)\succeq Q/c.
\]
This is a sufficient, not necessary, witness. It can reject a legitimate band if enough competing weight is present elsewhere. For \(a_Nh\to H\in(0,\mathcal T/4)\), the certified physical transition band stays strictly inside a fixed interval \([g_-,g_+]\subset(0,\infty)\): use \(\operatorname{arcosh}(1+l)/H\) and \(\operatorname{arcosh}(1+u)/H\), with outward allowance for finite \(a_Nh\). Thus the test distinguishes a dynamical finite physical transition from a stationary or UV artifact, which a one-sided slow-window test does not. It is about transition rather than absolute vacuum energies.

Everything in \(Q\) is one linear combination of the complete original **undivided** cofactor insertions, integrated under the same original gauge action and then divided by the true common oriented vacuum. One can test \(Q\succeq\eta I\) on a fixed real profile subspace, requiring positivity of the integrated quadratic forms with raw vacuum subtraction. If the given marks were not yet renormalized, a polynomial lower bound \(Q\succeq\eta N^{-p} I\) supplies a candidate \(r_N=N^{p/2}\), but a consistent upper bound at that same normalization is still necessary. No fixed-field quotient is used.

## Smearing to a nonzero reflected vector while removing static gap

Pick a nonnegative smooth time test of integral one, in a fixed positive-time support inside \((0,\mathcal T/4)\), with native nonnegative cell weights \(b_s\) summing to one. For a fixed small physical shift \(\Delta>0\), let \(m_Na_N\to\Delta\) and take \(w_s=b_s-b_{s-m_N}\); keep both supports inside the same positive chart. This has exactly zero sum, so zero-gap weight drops out of the reflected form, even at finite cutoff. Let \(s_{\max}\) be the latest unshifted clock. On the usual native reflected two-point reading, the scalar spectral multiplier of this real smeared direction is
\[
 {\cal W}(g)=
 \frac{\big(\sum_sw_se^{-sg}\big)^2+e^{-Ng}\big(\sum_sw_se^{sg}\big)^2}{1+e^{-Ng}}.
\]
This is obtained by summing the original two arcs in \(C(s+t)\); the physical coherent reflection and grading convention is the same as in the native reflected Gram. In the certified band, the *first* square gives a uniform positive lower bound \(\frac12 e^{-2s_{\max}a_Ng_+}(1-e^{-m_N a_Ng_-})^2\). The second arc is not removed; it also contributes nonnegatively. Therefore \(Q\succeq\eta I\) at a fixed physical normalization gives a nonzero reflected time-smeared norm in each certified profile direction, with the lower bound equal to this last constant times \(\eta/c\). The source is genuinely smear-local (spatial test supported in the specified chart, and exponential cutoff locality for the balanced source), not a measurement at an isolated time and not a literal contact term.

## Positive-time anchor, not equal-time normalization

For this finite family, an upper bound on the actual \(C(j_0)\) at one fixed physical separation \(a_Nj_0\to s_0>0\), earlier than every reflected sum in the chart, suffices for uniform norm and clock control at later separations up to the midpoint, independent of divergent contact. Reweight the matrix measure by \(K_{j_0}\). Its total matrix is \(C(j_0)\). For \(j\le N/2\) the kernel ratio \(K_j/K_{j_0}\le 2e^{-(j-j_0)g}\) follows from the two original cosh factors. Thus on compact later separated clock ranges, the read or any fixed number of its physical-time derivatives has uniformly tiny tail as the physical gap cutoff increases; derivatives just multiply by powers of \(g/a_N\). The remaining compact gap kernels are continuous with uniform clock bounds. Matrix weak-* compactness of the weighted measures on the compactified gap axis therefore supplies convergent two-point subsequences and uniform later interpolants (any escape at infinity is annihilated). Equivalently, with specified dense later common limits, this controls convergence on the whole compact clock chart. This step is for the stated finite profile family; a full spatial test space and all higher words still require common control. For instance if one already has a physical limit hierarchy and native graded Gram convergence on this history, the bounds exhibit a nonzero dynamical odd vector in its reflected reconstruction. They do not independently construct the hierarchy, an infinite-circumference vacuum, or the desired supercharges.

The test is designed for an actual candidate beyond the strict strip. On a fixed strict strip with polynomial field normalization, all these macroscopic two-separated clocks are screened by the original cofactor matching, so no uniform positive \(Q\) occurs. In the intended mass history, the missing finite-cutoff work is a positive signed band contrast and a common earlier anchor bound in the same normalization. No such positivity, tuned path or score increase is asserted.

[Exact rational midpoint, band and reflected-smear replay](check_ap_native_odd_dynamic_band.mjs).
