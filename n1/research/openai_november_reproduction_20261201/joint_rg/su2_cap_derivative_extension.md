# Full #157 initial periodic/AP cap: normalized derivatives at both endpoints

This is a narrow extension of the actual one-mark conditional proof, with detailed rational axial symbol and derivative invoices in Section 4 of su2_thermal_wave_anchor.md. The real interval is only \(|m_0|\le\gamma=(8dL^4(L-1))^{-1}\), not B08's larger signed cap. There is one actual October gauge block and one normalized composed #157 fermion contact.

For each real \(m_0\) in the closed interval, **including both endpoints**, the complex cylinder \(|m-m_0|\le\gamma/8\) has room on the outward side. Indeed real #157 accretivity at \(m_0\) is \(\Re M(m_0)\succeq\gamma I\). Keep the same original-link tube \(\|\Delta_U M\|\le\gamma/4\) and perturb by \(|\Delta_m M|\le\gamma/8\), leaving the contraction \(\|1-\gamma M/100\|\le1-\gamma^2/800\), with unchanged contact. Thus the actual normalized marked expansion extends to every such cylinder; its denominator is nonzero there by the total connected logarithm, not by dividing individual complex rough tag sums. All tube and grouping constants here depend on one fixed physical geometry \(L,J,\lambda\), and can be picked uniformly for \(m_0\) in the cap from the displayed margins.

For a fixed finite real thermal \(q\), continue the free wave symbol as
\[
 W_q^{(0)}(m)=
 \frac{A+a^LB}{(C_0+C_1e^{-iq})(C_0+C_1e^{iq})},
 \qquad a=1+m.
\]
This polynomial ratio, not an absolute-value formula when \(m\) is complex, is the proper continuation. The elementary power estimates in the anchor apply with absolute values on the complex disk \(|Lm|\le.01\). In the union of the specified cap cylinders one has \(L|m|\le(9/8)/432=1/384\), and hence
\[
 |W_q^{(0)}(m)-1|\le16L|m|\le1/24 .
\]
Each denominator factor is bounded away from zero; the free scalar \(A_q^{(0)}(m)\) is uniformly bounded there too by the same finite symbol (constant/coefficient bounds suffice). At a fixed stage, the actual one-mark estimate with its true normalization gives simultaneously \(|A_q^{\rm int}-A_q^{(0)}|+|W_q^{\rm int}-W_q^{(0)}|\le C_L g(1+|\log g|)^{30}\), \(g=\beta^{-1/2}\), uniformly over the same cylinders and remaining coarse periods. For sufficiently small \(g\) this is less than \(1/8\). The true normalized interacting wave is therefore also nonzero throughout the complex cylinder and real \(>1/2\) on the entire original cap.

One can now apply Cauchy to the **fully wave-normalized relevant coordinate difference** \(A_q^{\rm int}/W_q^{\rm int}-A_q^{(0)}/W_q^{(0)}\) on this same cylinder. Its sup is bounded by another \(C_Lg(1+|\log g|)^{30}\) from the uniform factorwise denominator margins. This gives
\[
 \big|\partial_m(\widetilde M_q^{\rm int}-\widetilde M_q^{(0)})(m_0)\big|
 \le (8/\gamma)C_Lg(1+|\log g|)^{30}.
\]
At any fixed geometry take \(\beta\) large enough to make this error ≤\(0.1L\). The elementary free bound \(\partial_m\widetilde M_q^{(0)}\ge0.9L\) on \(|q|\le1/2\), \(|m_0|\le\gamma\) gives \(\partial_m\widetilde M_q^{\rm int}\ge0.8L\) there. It is a local conditional **retained-coordinate** derivative, not the derivative of the physical signed Ward quotient or evidence that the B08 critical region is in this cap. Its audit may be done separately from any Ward/trajectory claim.

Exact nonzero-mass Fourier replay: python lattice-chiral-rg/replay_su2_wave_cap.py. It compares the original finite alias Schur sum with the rational symbol at the two actual cap endpoints, including \(L=3^{11}\), and checks all interval invoice constants independently.
