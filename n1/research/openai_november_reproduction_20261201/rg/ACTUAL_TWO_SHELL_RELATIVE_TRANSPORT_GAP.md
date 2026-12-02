# A relative transport condition for two actual shells

Compare two actual successive ratio-three kernels at fixed fine and intermediate gauge history. Let \(Q_1(U)\) and \(Q_2(V_1)\) be their unscaled centered averages, which are contractions, not generally coisometries. Define
\[
Q=Q_2(V_1)Q_1(U),\quad c_9=\tfrac13 I+\tfrac19Q_2(V_1)Q_2(V_1)^T,\qquad
L_2=D_W(m)+\tfrac19Q^Tc_9^{-1}Q .
\]
These are the exact Gaussian composition formulas in the [original convention](../../cliff40_20261126/01/composed_kernel_and_gap.md), using the actual realized intermediate gauge links in the second average, before any gauge integration. In particular \(c_9\preceq(4/9)I\). No inverse of an independently integrated effective second-shell action is used. All retained source contacts come from the same composed kernel.

Define the reference \(\check V_1(U)\) by expanding each intermediate direction into its actual three fine center-to-center links. Equations (15)–(16) of the cited calculation give, with \(\check Q=Q_2(\check V_1)Q_1(U)\),
\[
 \|\psi\|^2\le A\mathcal E_U(\psi)+\|\check Q\psi\|^2,\qquad A=32\cdot9^4,
\]
where \(\mathcal E_U=\sum_\mu\|(T_\mu-1)\psi\|^2\) includes the original seam. The constant includes the two possible visits to an edge. If each intermediate adjoint link differs from its reference in operator norm by at most \(\epsilon\), a path in the second block has at most four coarse steps and replacing its factors costs at most \(4\epsilon\). Cell supports are disjoint and averaging weights have the original normalization; the coefficientwise path bound and Cauchy–Schwarz on a cell give \(\|Q-\check Q\|\le4\epsilon\). Thus
\[
(1-32\epsilon^2)\|\psi\|^2\le A\mathcal E_U(\psi)+2\|Q\psi\|^2 .
\]
For \(\epsilon\le1/8\) this yields \(\Re L_2\succeq(m+1/(4A))I\), using the exact Wilson contribution \(\mathcal E_U/2\) and \(Q^Tc_9^{-1}Q/9\succeq Q^TQ/4\). This certifies an invertible two-shell fluctuation on that matching sector and a small signed mass interval, not the complete fixed negative cap. Bounds on the normalized weight of the matching sector and on remaining sectors are separate.

There is a concrete obstruction to making this a deterministic full-history bound using only curvature. Use \(U=I\) and \(N\) divisible by nine. On intermediate sites \(c\) let \(g_c=\exp[i\pi(c_1\bmod3)\sigma_3/3]\) and choose \(V_1\) pure gauge with these trivializers. Use a spinor with spatially constant adjoint color in the \(xy\)-plane and lowest fine antiperiodic temporal wave. The first average preserves the spatially constant color profile at fixed coarse time. In each second-scale cell the three adjacent intermediate \(c_1\) positions are transported by three adjoint rotations spaced by \(2\pi/3\), whose sum annihilates this color plane; the temporal weights separate. Hence \(Q\psi=0\) and
\[
\frac{\Re\langle\psi,L_2\psi\rangle}{\|\psi\|^2}=m+1-\cos(\pi/N).
\]
Both fields are separately flat, and the actual predictor noise has full support at finite strength. At zero mass the Rayleigh value tends to zero; at a fixed negative mass or negative mass of order \(1/\log N\) it becomes negative. This obstructs deterministic uniform real accretivity even in a separately flat sector. It does not determine the sign or size of the integrated physical Pfaffian, or obstruct sequential RG itself. Relative alignment, not separate curvature masks, is the relevant missing history estimate.
