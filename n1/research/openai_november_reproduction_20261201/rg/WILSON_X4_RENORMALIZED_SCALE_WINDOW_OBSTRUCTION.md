# Wilson X4 scale upper: energy-window criterion, strict-strip diagnostic, and sharp local obstruction

## Exact AP comparison on the original transfer

Use the fixed spatial-profile gauge-singlet odd dictionary of WILSON_X4_GENUINE_ODD_DICTIONARY_CONTACT_FREE_EXTRAPOLATION, or any genuine bounded single-slice Hermitian odd dictionary. Keep the original physical Gauss transfer, both AP arcs and the true \(\mathcal Z\). Write \(\mathcal T_N=N_t a_N\), and \(C_N(t)=\Gamma_N(t/2)\) for actual time **separation** \(t\), \(0<t\le\mathcal T_N/2\). The statement uses genuinely interior clocks and their comparison by real spectral interpolation only. For inter-cutoff bounds assume \(\mathcal T_N\) bounded below by a fixed positive constant and work inside its left half.

Pair the two thermal orientations and define the positive matrix measure \(\mu_N\) on physical gaps \(E=a_N^{-1}|\log(t_i/t_j)|\) with weight \((t_i^{N_t}+t_j^{N_t})/(2Z)\) times the real outer product of the original marked matrix entries; here \(t_i,t_j\) are transfer eigenvalues. Include null-transfer crossing mass at \(E=\infty\). The exact identities and inequalities are
\[
C_N(t)=\int K_{\mathcal T_N}(t,E)\,d\mu_N(E),\qquad
K_L(t,E)=\frac{e^{-tE}+e^{-(L-t)E}}{1+e^{-LE}},
\qquad e^{-tE}\le K_L(t,E)\le2e^{-tE}.
\tag{1}
\]
There is no contribution from infinity at interior \(t\). For the explicit normalized gauge-singlet blade profiles \(\mu_N([0,\infty])=Q_N\) algebraically, because the full thermal expectation of the square is exactly its Clifford scalar. The statement does **not** require measuring any contact or identifying a literal reflection-plane product: the total-mass bound could also be obtained from the original bounded operator norm. The measure and all its normalizations depend on the actual \((\beta_N,m_N)\) through the true interacting \(T\), with no fixed-field Pfaffian quotient.

For two strictly positive positions \(t_0<t_1\le\mathcal T_N/2\), define \(d\nu_0=K_{\mathcal T_N}(t_0,E)\,d\mu_N\). Then
\[
e^{-(t_1-t_0)E}
\ \le\
\frac{K_{\mathcal T_N}(t_1,E)}{K_{\mathcal T_N}(t_0,E)}
\ \le\ 2e^{-(t_1-t_0)E}.
\tag{2}
\]
Indeed the denominator \(1+e^{-\mathcal T_N E}\) cancels, and the quotient of factors \(1+e^{-(\mathcal T_N-2t)E}\) lies between 1 and 2. If \(d=\Delta E_0\), \(\Delta=t_1-t_0\) and \(E_0>0\), the exact positive shell statistic
\[
\mathcal S_\Delta=\sum_{k\ge0} e^{-kd}\,\nu_0([kE_0,(k+1)E_0))
\]
therefore obeys
\[
e^{-d}\mathcal S_\Delta\preceq C_N(t_1)\preceq2\mathcal S_\Delta.
\tag{3}
\]
This isolates the upper problem as a small positive **actual thermal gap count relative to the prescribed scale**, not a sign argument and not a plain low-energy density of states. Both members of a small-gap pair can be at high absolute energies. Any usable direct spectral count must keep the original thermal weight and completed source matrix elements.

At a single fixed interior \(t\), one sufficient bound using only a finite part of the gap spectrum is
\[
C_N(t)\preceq2\mu_N([0,E_*])+2e^{-tE_*}Q_N.
\tag{4}
\]
For a bare Gram target \(a_N^pQ_N\), the bare-norm tail is therefore controlled by taking \(E_*=(p/t)\log(1/a_N)+O(1)\) and estimating the low window in those units. This logarithmic cutoff is worst-case sharp with only \(Q_N\): a normalized single gap just above any proposed smaller cutoff saturates the exponential power. A fixed gap band lower certificate gives no such growing-window upper.

A scale-resolved version avoids requiring a sharp bound on the entire growing logarithmic window. For \(p>0\), an \(a_N\)-uniform bound
\[
C_N(t)\preceq C a_N^p t^{-p}Q_N,\qquad a_N\le t\le t_* \le \mathcal T_N/2,
\tag{5}
\]
on the spectral interpolants is equivalent up to fixed \(p,t_*\) constants to the actual gap-count estimate
\[
\mu_N([0,E])\preceq C' a_N^p(1+E)^pQ_N\quad(0\le E<\infty).
\tag{6}
\]
For the upper from (6), Stieltjes integration gives \(\int e^{-tE}d\mu_N=t\int_0^\infty e^{-tE}\mu_N([0,E])\,dE\); the Gamma-function moment and (1) give (5), with a \(t_*\)-dependent constant. Conversely, \(\mu_N([0,E])\preceq e^{tE} C_N(t)\) by the lower kernel. Choose \(t=\min(t_*,(1+E)^{-1})\) when it exceeds \(a_N\); otherwise use total \(\mu_N\preceq Q_N\). If (5) is measured only on original clocks, rounding the selected \(t\) upward to a clock no more than \(a_N\) away and using the total bound in the extreme window gives the same estimate on any smaller fixed \(t_*\)-collar. No literal contact bridge is used. A physical nonzero seed can coexist with (6) only if some actual bounded physical energy window carries matching mass, not merely because the fixed-cutoff algebra is nondegenerate.

## What is actually known in the Wilson mass variables

Read PR #268 ODD_NATIVE_RADIAL_TIMELIKE_SCREENING and the underlying native all-period clipped normalization. In the actual compatible strip \(\beta_N=4\log N,\ -b/\beta_N\le m_N\le1/2592\), fixed \(b<77/100\), the original normalization and complete slice source chart give for each localized degree-three canonical blade the diagonal separated estimate
\[
C_{xx}(j a_N)\le C_b\beta_N^3\left[e^{-c_b\min(j,N-j)/\beta_N}+e^{-c'_b\beta_N^2}\right].
\tag{7}
\]
Its proof retains degree-one normal-ordering terms and raw signed exceptional cofactor bounds. The row proof applies to the bounded canonical source at each site; \(b^{1/2}\) dressing is uniformly admitted. For the finite spatial profile dictionary, the physical Gram is PSD, so \(|C_{xy}|\le\sqrt{C_{xx}C_{yy}}\) with exact physical normalization. Cauchy–Schwarz on the spatial profile gives \(v^\mathsf T C_N v\le(\sum_x|f_{v,N}(x)|)^2 \sup_x C_{xx}\le O(a_N^{-3})v^\mathsf TQ_Nv\ \sup_x C_{xx}\) on a compact spatial support. Thus (7) implies an actual upper stronger than (5) for every fixed strictly positive time and every fixed polynomial source rescaling, when \(a_N\asymp N^{-1}\). But the same estimate makes a positive renormalized seed impossible there. A putative common physical trajectory needs to leave all such strict strips. No extension of the strip constants to the actual critical branch is made, and no true-mass upper there is asserted.

## Sharp obstruction to inferring the upper from localization, degree, norm and one seed

Consider a genuine local three-color CAR model with colors in the real adjoint of \(SU(2)\), one spatial site, full three-mode Fock space, gauge projection onto \(\wedge^0\oplus\wedge^3\), and even local quadratic Hamiltonian \(H=(E/3)\sum_{c=1}^3 n_c\). The normalized physical odd Hermitian blade \(B=i\prod_{c=1}^3(c_c+c_c^\dagger)\) has degree three, sits entirely on a single positive-time slice, is \(SU(2)\)-invariant and has norm one. It swaps the two physical singlets, which have energies 0 and \(E\). The one-step transfer is positive and the ordinary AP trace is nonzero; reflection and grading go through exactly. Its complete native two-point read is
\[
C(t)=K_L(t,E).
\]
One may tensor any positive independent gauge/vacuum spectator with it without changing the normalized reading. This is a sharp general obstruction, **not** a claim that this toy is the interacting running Wilson path.

Fix \(0<t_0<t_1<t_2<L/2\) and \(p>0\); take \(E=(p/t_1)\log(1/a_N)\). On the actual discrete clocks when these are compatible (or with ordinary rounding), one has
\[
C(t_1)\sim a_N^p,\qquad
C(t_0)\sim a_N^{p t_0/t_1}\gg a_N^p,\qquad
C(t_2)\sim a_N^{p t_2/t_1}\ll a_N^p .
\tag{8}
\]
Thus an exact matching-scale absolute seed at one genuinely separated clock, gauge invariance, bounded support, exact microscopic degree, norm-one CAR, and positive transfer do not provide a matching-scale upper at an earlier chart or a matching-scale lower at a later chart. The sharp extrapolation loses powers as stated in the earlier note. With \(L=1,\ a_N=1/N,\ N\) a multiple of 8, \(t_i=(1,2,3)/8\) and \(p=6\), the three rational reads are exactly
\[
\frac{N^{21}+N^3}{N^{24}+1},\quad
\frac{N^{18}+N^6}{N^{24}+1},\quad
\frac{N^{15}+N^9}{N^{24}+1}.
\]
The true Wilson target remains an upper such as (6) on the actual compatible \(m_N,\beta_N\), *together with* a lower positive-time seed on that same branch. No score change.

### Matching upper plus seed forces a bounded physical window

If (6) holds and \(C_N(t_1)\succeq c a_N^p Q_N\) at one fixed physical \(t_1>0\), then some cutoff-independent \(E_*\) satisfies \(\mu_N([0,E_*])\succeq(c/2)a_N^p Q_N\). Indeed the tail of (1) is at most \(2t_1\int_{E_*}^{\infty} e^{-t_1E}\mu_N([0,E])\,dE\) by dropping its negative boundary term, hence falls below \((c/2)a_N^p Q_N\) for large fixed \(E_*\). The residual kernel is bounded by 1. Conversely a matching absolute lower in any bounded physical window immediately gives a positive-time seed by the lower kernel of (1). Neither argument excludes stationary opposite-parity transitions at \(E=0\); isolating a dynamical annulus still needs a separate small-near-zero bound or an actual band-pass source.

