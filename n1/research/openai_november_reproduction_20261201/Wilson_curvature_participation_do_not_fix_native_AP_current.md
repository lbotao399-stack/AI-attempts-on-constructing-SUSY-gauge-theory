# Exact original-Wilson limitations of scalar curvature and participation data for the AP current

This pointwise limitation uses real genuine \(SU(2)\) Wilson links, the exact bare mass \(m=-b/\beta_N\), \(\beta_N=4\log N\), and fixed original antiperiodic time direction. It does not infer equilibrium typicality or compare different theories. The examples show that bare scalar curvature, mode-weighted curvature size, and perfect delocalization do not by themselves determine either the AP gap or the overlap of the original literal supercurrent. The missing statistical comparison on the full real Wilson–Pfaffian law must therefore see orientation, mode/color alignment, and the common spectral/current normalization, not only these upper/lower scalar budgets.

## Same scalar plaquette data, different AP spectral scale

Take even \(3\mid N\), \(a=1-\cos\theta=b/\beta_N\) with fixed \(b>0\), and \(m=-a\). Compare the two genuine constant fundamental fields
\[
 \mathcal U:\quad U_1=e^{\theta T_1},\ U_2=e^{\theta T_2},\ U_3=U_4=I;
 \qquad
 \mathcal V:\quad U_1=e^{\theta T_1},\ U_4=e^{\theta T_2},\ U_2=U_3=I.
\]
Here \(T_i\) are the actual normalized \(su(2)\) generators, so adjoint rotation angle is \(\theta\), and the fundamental angle follows the usual half-angle convention. The isotropic **fundamental Wilson gauge action** on the two fields is exactly equal. The complete scalar elementary plaquette conjugacy data correspond under permuting directions 2 and 4: four orientations of the same commutator in the active plane, identity in all other planes. Thus the size distribution at every site and the actual adjoint defect maximum agree exactly; the latter is \(O(\theta^2)=O(a)\). Both fields are allowed on the original torus and the original fermion time is kept at direction 4 in both; only the gauge field is changed. The fermion spin structure is deliberately not permuted by the gauge comparison.

On \(\mathcal U\), spatial Fourier diagonalization leaves the exact AP temporal dependence
\[
 D_{\mathcal U}(p,t)=A(p,t)+iB(p)+i\gamma_4\sin t
\]
with Hermitian \(A=m+W_{\rm sp}(p)+(1-\cos t)\), commuting with \(\gamma_4\), and Hermitian spatial kinetic \(B\) anticommuting with \(\gamma_4\). Hence for the possibly nonnormal spatial matrix \(M=A+iB\),
\[
 D_{\mathcal U}^\dagger D_{\mathcal U}=M^\dagger M+\sin^2 t\,I
\]
because \(M^\dagger\gamma_4=\gamma_4M\). At every original AP frequency on even \(N\), \(|\sin t|\ge\sin(\pi/N)\). On spatial \(p=0\) the actual two-axis spin-color kinetic \(K_0=\gamma_1J_1+\gamma_2J_2\) has kernel \(P\) with \(J_3=\pm1,\ i\gamma_1\gamma_2=\mp1\), and its complement satisfies \(K_0^2=2\). The spatial Wilson coefficient on that kernel equals \(a\) and cancels the chosen true bare mass. Thus \(\sigma_{\min}(D_{\mathcal U})\) lies between \(\sin(\pi/N)\) and \(2\sin(\pi/(2N))\) by using \(P,t=\pi/N\). Its actual physical gap multiplied by \(N\) tends to \(\pi\). Extremal momentum states are unit Bloch vectors with site probability exactly \(N^{-4}\).

On \(\mathcal V\) at \(p=0\), use the same spin-color extremal construction with \(\gamma_4\) replacing \(\gamma_2\); denote the projections by \(P_\mathcal V,Q_\mathcal V\). At the reference angle \(t=0\) (only an algebraic comparison point, not an admitted AP mode), the \(P_\mathcal V\) block and cross blocks vanish exactly. On \(Q_\mathcal V\) the exact \(\sqrt2\sin\theta\) kinetic singular scale dominates its real \(O(a)\) Wilson term; hence the complement inverse is \(O(1/\theta)\), uniformly still for actual \(t=\pi/N\). The explicit directional Wilson and kinetic changes coming from \(U_4=e^{\theta T_2}\) are
\[
 \Delta W=(1-\cos t)(I-aJ_2^2)+\sin t\,\sin\theta J_2,\qquad
 \Delta K_{\rm imag}
 =i\gamma_4\{\sin t(I-aJ_2^2)+(\cos t-1)\sin\theta J_2\},
\]
up to a common reversal of the sign conventions. Direct \(P_\mathcal V\) sandwich kills \(J_2,\gamma_4,\gamma_4J_2\), by color extremality and transverse spin. Consequently \(\|P_\mathcal V\Delta D P_\mathcal V\|\le C(a|t|+t^2)\) while true cross blocks are \(O(|t|)\). Construct the exact trial Bloch vector in the original physical Hilbert space with \(Q_\mathcal V\) component \(-(Q_\mathcal V D Q_\mathcal V)^{-1}Q_\mathcal V DP_\mathcal V\) times a unit retained vector. Its \(Q_\mathcal V\) output vanishes; the Schur remainder proves
\[
 \sigma_{\min}(D_{\mathcal V})
 \le C\left(a/N+1/(N^2\theta)\right).
\]
In particular its physical gap multiplied by \(N\) goes to zero. An actual \(p=0,t=\pi/N\) minimizing eigenvector of \(H=\gamma_5D\) in that finite spin-color block is also an exactly delocalized Bloch vector. The canonical mode-weighted plaquette curvature \(R_{\rm plaq}\) is \(\Theta(a)\) on these normalized low vectors of **both** fields: upper bound follows from the actual local defect \(O(a)\), and the earlier exact \(D^\dagger D\) criterion gives the lower bound since both actual eigenvalues are \(o(a)\). The order of true curvature and its participation do not distinguish the two very different AP spectral regimes.

For each fixed large \(N\), one may thicken the first field to an open neighborhood, and pair it with its image under the same coordinate permutation. Exact scalar curvature permutation and equality of fundamental Wilson action persist for every paired configuration. The strict gap separation persists by continuity with a sufficiently small open radius; no assertion about useful \(N\)-uniform neighborhood weight is made. The complete absolute Wilson–Pfaffian law sees nonzero weight on each open region: the Pfaffian is real analytic on the connected compact product gauge manifold and not identically zero (e.g. the free configuration at the same mass with AP time is invertible). This does **not** assert equal true Pfaffian weights under the permutation. On the contrary, the missing information is precisely the actual spectral/Pfaffian and spin-structure bias, which gauge curvature statistics cannot replace.

## Actual original clover current can miss the matched delocalized band

On the same \(\mathcal U\), the **literal fundamental clover** at every site has only the \(12\)-plane component and that color component is exactly neutral \(J_3=0\). To see the last part at finite angle, transform the oriented \(12\) clover by lattice reflection of direction 1 and by global color rotation by \(\pi\) about \(T_2\). These implement the same background change \(U_1\mapsto U_1^{-1}\), \(U_2\mapsto U_2\); clover orientation gives a minus sign, so its vector lies in the span of \(T_1,T_3\). Direction-2 reflection / color \(\pi\) rotation about \(T_1\) impose the other span \(T_2,T_3\). Intersection is \(T_3\). Fundamental clover expansion begins with \(\theta^2[T_1,T_2]\ne0\), so this neutral curvature is genuinely nonzero for small \(\theta\), not flat. No other plane has a nontrivial leaf since other links are identity.

The native literal clover–gluino \(S_\mu\) acts at this background on the neutral color only (spin matrices or fixed charge conjugation do not change color). For the genuine zero spatial Fourier mode, this color row has no overlap with any \(P\)-extremal mode through which the physical \(\pi/N\) temporal pole occurs. Since \(P,Q\) reduce the full original static AP symbol, the original same-mark contraction uses only the \(Q\) inverse. On \(Q\) at \(p=0\) the exact temporal symbol is
\[
 (1-\cos t)I+i\big(\gamma_4\sin t+\sin\theta K_0\big)+W_Q,\quad
 \|W_Q\|\le a,\quad K_0^2=2Q.
\]
The reference scalar plus imaginary Hermitian block has singular lower bound \(\sqrt{(1-\cos t)^2+\sin^2 t+2\sin^2\theta}\) since \(\gamma_4\) anticommutes with \(K_0\). Perturb by \(W_Q\), then complexify \(t\) only into a strip \(|\operatorname{Im}t|\le c\theta\) with actual temporal sine/cosine norm change \(O(c\theta)\). This gives analytic inverse throughout that strip with \(\|D_Q(t)^{-1}\|\le C/\theta\). Its Fourier coefficients decay as \(C\theta^{-1}e^{-c\theta|k|}\). Original AP summation, or aliasing with the exact sign for every thermal image, thus bounds the physical separation-\(r\) block by
\[
 C\theta^{-1}e^{-c\theta\min(r,N-r)} .
\]
At original clocks \(r=N/3,N/2,2N/3\), the literal native same-current row is smaller than every inverse polynomial even under any stipulated polynomial normalization, although its matched eigenmode is perfectly delocalized and has the required \(\Theta(|m|)\) local curvature. This is a concrete failure of a **curvature + participation \(\Rightarrow\) visible current** implication on the original regulator. It does not negate the earlier source-frame sufficient condition: this particular field has only rank-one color curvature in both Hodge projections, precisely the overlap failure that a true annealed joint orbital/chiral frame bound would need to rule out quantitatively. It also makes no claim that its zero-spatial-momentum restriction describes every current component or every true ambient mode.

## Same original literal channel: polynomially visible versus exponentially dark

One can keep even the clock orientation fixed and vary only a spatial toron. Let \(\phi=2\pi/N\); compare \(\mathcal U\) above with \(\mathcal U_\phi\) which additionally has \(U_3=e^{\phi T_3}\), \(U_4=I\). Keep the original bare mass, actual literal polarized \(S_1-iS_2\) with the original extremal spin polarization, and **the same fixed Fourier label** \(p_3=\phi,\ p_1=p_2=0\) on both fields. The old literal clover identity for this current gives on \(\mathcal U_\phi\) a charge-selected extremal mark of exact squared amplitude \(A_N^2=8\sin^2\theta\,\sin^2\phi\) in the previously fixed common current convention. The covariant \(3\)-label on that selected color exactly cancels, and the unnormalized real original AP midpoint contraction from the genuine two-spin branch is \(A_N^2/2\). This is a polynomially visible signal, of order \(a/N^2\). No background-dependent division is required to tell the difference.

On \(\mathcal U\) the literal color still lies entirely in \(Q\) at the same chosen Fourier label: \(p_3=\phi\) with \(U_3=I\) only adds a scalar Wilson term \(O(N^{-2})\) and an ordinary \(\gamma_3\) kinetic term \(O(N^{-1})\), preserving \(P,Q\), and harmlessly perturbs the \(Q\) strip of width \(c\theta\). Thus the same original current is still exponentially dark. Main plaquette \(12\) data are identical on these two fields, and the only additional nonzero local gauge conjugacy deviations (in planes \(13,23\)) are \(O(\theta/N)\); the difference of Wilson gauge density per site is \(O(a/N^2)\), not a claim that the extensive actions or Pfaffian probabilities are comparable. Both actual low modes remain perfectly Bloch-delocalized and sample curvature \(\Theta(a)\). This comparison explains concretely why even extremely similar scalar curvature summaries do not replace a true same-history **mark-specific spectral overlap** comparison.

The exact bright normalization is the unchanged original mark identity in `Wilson_holonomy_elimination_and_fixed_isotropy_compatibility.md`, specialized to zero offset and isotropy. The new independent `check_Wilson_curvature_participation_do_not_fix_native_AP_current.mjs` passed 50,646 modular assertions, zero singular skips: both true spin-color planes, exact AP spatial-gap identity, exact cancellation of the unsuppressed time-mixed direct term, and literal four-leaf fundamental clover pure neutral color.