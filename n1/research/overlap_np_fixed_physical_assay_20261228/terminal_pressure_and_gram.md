# Exact original homogeneous terminal response and the remaining volume/dynamical obstruction
OpenAI Codex, research note, 28 December 2026 UTC. Continues the fixed physical zero-mode assay; no change of source or unmarked fit, no condensate value. Exact one-point pressure identity and a concrete numerical/dynamical certification condition.

## 1. Literal terminal response in original units
Use Common c07cdcd69795530093b3566ba10ce8640ca61923, Products 6e9b4c707fe61b3e652d119cd70eb058fc749b41 §§1–4, Local 4eaabd8fabdb19f3d377fe7701b94e11e091efe7 §2, Limits 6cb1cb6755310124994ad9b99596bf95b2c66336 §2(1). Fix one of the actual physical neutral dim6 field representatives v, with its own fixed reference \(r_w\), complete numerical ordered inverse, lower reads, scalar conventions and original coupling units. The previous note zero_mode_retained_assay.md proved exact one-point reduction to constant profile \(d^{-4}\) using a fixed compact grid partition-unity f; no final Translations scalar for this f. Use the constant profile only as a finite-period algebraic identity.

At fixed N,d, let \(\Delta E^v_{0,N,d}\) and \(\Delta K^v_{0,N,d}\) be the complete terminal one-label regular and exceptional array coefficients for the homogeneous profile 1, after the ORIGINAL Products scalar subtractions. They are gauge-covariant full arrays, not individual divided Pf insertions. All fixed numerical identity residuals of that very prescription, if any, are included as \(c^v_{0,N,d}\); for Products singleton full scalar extraction and final D=0 the previously extracted scalar terms cancel. Unmarked terminal data \(E_0,K_0,u_0,\beta_0,z_0\) are held fixed. Define an ordinary complex parameter z in the following **auxiliary analytic extension of exactly the one-label coefficient**:
\[
 \mathcal P_{d,N}^v(z)=
 e^{u_0+z c^v_{0,N,d}}\int
 \mathscr B_0\,
 e^{E_0+z\Delta E^v_{0,N,d}}\,
 {\rm pack}(K_0+z\Delta K^v_{0,N,d}) .
\]
Here \(\mathscr B_0\) includes the actual unmarked terminal gauge/occupied spin kernel, normalization factors and final pairing; use the original exterior signs and all original packing flags. No division by packing scalar, no differentiation of a fitted number. This is only the analytic extension of the one-source coefficient at terminal; for z≠0 it is NOT asserted to be the full renormalized exponential of arbitrary many physical fields (those have further coincident counterterms). Its derivative at z=0 is EXACTLY the original homogeneous one-label integrated numerator: differentiation of the actual exponential/packing selects one occurrence, which is precisely the nilpotent source coefficient. This statement remains true on singular rank strata by the original undivided algebra. In particular \(\mathcal P_{d,N}^v(0)=\mathcal Z_{d,N}>0\).

Write \(V_0=(d/a_0)^4\), and define the per-site pressure near zero on its actual branch by
\[
 p_{d,N}^v(z)= V_0^{-1}\log
     \frac{\mathcal P_{d,N}^v(z)}{\mathcal P_{d,N}^v(0)},\qquad p_{d,N}^v(0)=0 .
\]
By the exact one-point profile scaling,
\[
 \boxed{\quad\omega_{d,N}(O(v;f))=
        d^{-4}\frac{(\mathcal P_{d,N}^v)'(0)}{\mathcal P_{d,N}^v(0)}
        =a_0^{-4}(p_{d,N}^v)'(0).\quad}
\]
The physical factor is site volume \(a_0^4\), not an extra \(a_N^{-6}\) or field normalization: Products(1),(3) already converted v and every lower read to the fixed original physical units before transport. This replaces a divergent bare subtraction computation by one exact finite terminal scalar response to a fixed source. It also works with retained birth t on the SAME history, for which the previously proved fixed-period error is \(C_{v,f,d}M_{0,t-1}^{-1/20}\). Again only the derivative at zero is the original requested source, and none of the analytical extension's higher derivatives is used as a physical contact observable.

## 2. A rigorous pressure finite-difference certificate, if its additional supplier is proved
Suppose on the selected original cutoffs/periods a common fixed disk \(|z|\le R\) has nonzero \(\mathcal P_{d,N}^v\), the normalized pressure branch above has \(\sup |p_{d,N}^v|\le B\), and there is an actual same-family evaluated pressure interval at z=±h, \(0<h<R\). No reality of the full source at nonzero z is required for the analytic inequality. Cauchy coefficients give the exact derivative bound
\[
 \left| (p_{d,N}^v)'(0)
      -\frac{p_{d,N}^v(h)-p_{d,N}^v(-h)}{2h} \right|
     \le \frac{B h^2}{R^3(1-h^2/R^2)} .
\]
Indeed the q=0,2,4,... coefficients cancel, q=1 gives the derivative, and sum the q=3,5,... coefficient magnitudes \(BR^{-q}\). Thus rigorously measured same-family pressure intervals at ±h, scaled by \(a_0^{-4}\), and this explicit error enclose the actual primitive. The uniform source-start error may be added at fixed d if the pressure uses retained birth t; no uniform-in-volume t estimate is assumed from Limits(1). A uniform positive or negative resulting endpoint on selected d→∞ would prove a nonzero physical mean. Pointwise pressure convergence on a real interval plus a common holomorphic normal-family bound also identifies the derivative via the identity theorem and compactness. These are genuine sufficient dynamical suppliers, not current theorems.

If instead one finds an exact positive real source pressure extension with convexity on [-h,h], the one-sided finite differences bound the derivative directly. But positivity/convexity of this actual dimension-six compensated spin source at nonzero z is NOT supplied by the original positive gauge vacuum. The exceptional polynomial and lower scalar counterterms must be kept. No substitution by a mass or gauge-only source is authorized.

## 3. The original estimates do not deliver either a uniform analytic disk or local pressure derivative
At fixed N,d the above terminal extension is analytic near zero: finite-dimensional spin algebra, finite packing, compact gauge integral with actual admitted collar, finite-array norm. \(\mathcal P(0)>0\) gives an N,d-dependent zero-free disk. The actual terminal integrated lower bound Common(3) is \(e^{-u_0}\mathcal Z\ge e^{-C V_0}\), NOT a nonvanishing volume-independent normalized local partition. Standard existing terminal absolute bounds at fixed source/volume, and the fixed-reference bounded local marked array norm, give exponential volume estimates on the entire one-mark integral and its local analytic extension on a fixed bounded z-range; after division by this lower bound a direct Cauchy difference estimate yields at most \(e^{C'V_0}|z|\) as a guaranteed small perturbation. For instance on |\(\mathcal P(z)/\mathcal P(0)\)|≤e^{C'V_0} for |z|≤1, Cauchy on radius1 and \(|z|\le1/2\) give \(2e^{C'V_0}|z|\). Rouché then guarantees a zero-free radius of order \(e^{-C'V_0}\), not a positive R as volume grows. This illustrates the precise limitation even if the full terminal extension has a volume-exponential bound; no claim that its actual zeros must approach zero. Original Limits §1 explicitly gives fixed finite-list estimates **without analytic radius uniform in degree**. Filling many cells with separate square-zero marks is not an all-orders homogeneous real-source pressure estimate for this fixed dim6 field. Reflection positivity/chessboard provides uniform absolute local expectation bounds in the limit, not a sign, nonzero moment or common zero-free pressure disk.

Common §2(5)–(7) does establish an exponentially small smaller/larger-side comparison for the fitted β and local RG arrays lifted to common short patches, plus an upper bound on the scalar density difference. This is an actual powerful source-free local-kernel theorem. But it stops at the terminal state: a comparison of action/ket coefficients on common support is not a comparison of the normalized Gibbs functionals on different tori. The volume lower bound remains exponential; different winding/long modes and normalization alter the environment. No local mixing/conditional-coherence estimate for the actual neutral scalar follows. Limits §2 obtains strong fixed-volume compactness by further subsequences; §4 gives volume compactness, not an effective all-cutoff or volume comparison modulus for that marked expectation. Thus neither theorem evaluates \(p'_{d,N}(0)\), nor licenses replacing the terminal law by an independent weak gauge Gaussian state.

This is exactly where a full same-source calculation or independent estimate is needed. A finite numerical source-pressure interval for one N,d alone does not certify the selected limiting local expectation; the original cutoff and period order must still be justified. The weak bare \(K_*\) datum already accounts for the leading initial scalar, but its local cutoff-first Gaussian result has no control of the retained terminal law or the original complete homogeneous marked response at fixed physical scale.

## 4. Correspondence with the U1/ξ lane, but no imported alternate observable
The independent D01/U1 review confirms there is no actual unconditional volume-transfer supplier for a local neutral dim6 expectation from the D01/U1 work. The charged fixed-terminal trace-current paired norm and conditional mass tangent remain different positive observables. The merged conditional ξ route identifies a charged separated saturated source, not this zero-index neutral homogeneous response with its original compensations. Neither one supplies a sign for \(p'(0)\). The actual missing dynamical data above is analogous to, but not interchangeable with, the normalized exterior/terminal state problem in U1.

In particular selecting a different terminal level, reblocking the already chosen Common history or changing \(x_*\) to make a local perturbative estimate small changes the reference of the requested physical field unless exact same-source inversion is performed. Common §1 allows a sufficiently large original level s1 in its construction; once the user's actual common trajectory and fixed reference are selected, this is not a permission to retune the observable until a sign appears. The fixed physical scheme and exact pressure response remain mandatory. No unconditional VEV, genuinely flat effect, or rubric completion.


## 5. Pressure-free reflected measurement alternative (also conditional, no inference from gap alone)
In the SAME selected physical theory choose the very same fixed neutral primitive \(O(v;f)\), translated into a strict half-space with the prescribed smooth compact f. In its positive-energy Hilbert representation let \(\zeta=O(v;f)\Omega\) (or the exact ordered reflected vector in the common OS realization) and
\[
 C(T)=\langle\zeta,e^{-TH}\zeta\rangle,\qquad C(0)=\|\zeta\|².
\]
These are physical reflected Gram entries at separated support, not bare local quartic means. If additionally that chosen scalar vacuum sector has rank-one zero-energy projection \(P_0=|\Omega\rangle\langle\Omega|\) and a strictly positive established gap m on its orthogonal complement, spectral positivity yields
\[
 C(T)=|\mu(v)|²+R(T),\qquad
 0\le R(T)\le e^{-mT}(C(0)-|\mu(v)|²).
\]
Thus one actual measured positive lower bound on \(C(T)-e^{-mT}C(0)\), with the very same field and rigorously controlled physical/volume errors, gives
\[
 |\mu(v)|²\ge \frac{C(T)-e^{-mT}C(0)}{1-e^{-mT}}>0.
\]
This is an exact finite-separation numerical criterion requiring neither a real homogeneous source pressure nor uniform holomorphic disk. It determines nonzero magnitude, not sign. In a mixed sector with a larger zero-energy space the identical inequality bounds \(\|P_0\zeta\|²\) only; it need not bound the chosen expectation unless the relevant scalar sector means are independently identified (e.g. known rank-one restricted sector, not merely a charged chiral atom). The actual conditional ξ/gap route does not by itself supply these neutral reflected matrix data or rank-one condition for a mixed expectation. No nonzero conclusion is made.

## Independent narrow receipt
Independent reviewer (944scope), narrow ACCEPT (Dec28 06:55): exact a0-grid partition-unity equality using separate scalar/nonscalar original covariance, profile derivative elimination and fixed-d retained-start bound, with constant profile finite-period only and fixed compact norm for volume. Exact homogeneous one-label terminal response and a0^-4 factor; Cauchy central error and exponential-volume guaranteed Rouché radius checked, no assertion actual zeros nearby. Common local kernel bounds do not compare normalized Gibbs states; fixed-degree bounds do not supply pressure analyticity. Reflected rank-one gap criterion valid only on actual same-sector measured field; mixed sector only P0 norm. No VEV, sign or broader source theorem.
