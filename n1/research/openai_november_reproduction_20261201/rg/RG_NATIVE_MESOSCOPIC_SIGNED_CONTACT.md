# Mesoscopic finite differences at the microscopic scalar contact normalization

Use the same Wilson \(SU(2)\) fine links, antiperiodic adjoint kinetic semigroup, prescribed strict-strip mass domain, and original native absolute mark \(\nu\) of RG_NATIVE_SIGNED_DIPOLE_CONTACT. Set \(J=\int_T^{2T}e^{-ht}\,dt\) and write \(E_T=B_\beta T^2\log^2(3+T)+T^2e^{-cT}+T^2e^{-cN^2/(N+T)}\) for the established marked annulus error. Put \(F_U=\int_T^{2T}e^{-ht}e^{-tL_U}\,dt\), and let \(f\) denote its scalar comparator. Fix direction \(e_1\), a fixed integer difference order \(r\ge1\), and integer stride \(L\ge1\) with \(rL\le\min(\epsilon\sqrt T,N/4)\). Define the real signed *divided-difference* local multiplication source \(A_L\) by values \(L^{-r}(-1)^j\binom rj I_3\) on sites \(x+jLe_1\) and zero elsewhere. The existing same-history shell theorem applies literally, including if the support crosses an AP seam. Its scalar normalized quadratic form is
\[
 D_L=N^{-4}\sum_{p\in\Lambda_N}\widehat g(p)
             \left(\frac{2\sin(L p_1/2)}L\right)^{2r},\qquad
 g=f^2.
\]
Here \(\Lambda_N\) denotes the centered torus momentum grid. In particular \(D_1\) is the microscopic comparator from the original signed-contact result. The following matching uses no altered gauge measure, rejects no histories, and changes only the auxiliary kinetic scalar source's geometry; it is not a replacement of a physical Ward source.

## Uniform scalar normalization across strides

Let \(\widehat f(p)=\int_T^{2T}e^{-ht}e^{-t\lambda(p)}dt\) with \(\lambda(p)\asymp|p|^2\) on the centered grid. For a representative \(p\), \(|p|\le |q|+|[p-q]|\) since the Euclidean norm of a centered representative is the minimum over lifts. In the positive torus convolution for \(\widehat g(p)\), bound each \(\widehat f(q)\le J e^{-cT|q|^2}\). Extract \(e^{-cT|p|^2/4}\) using half the product exponential and bound the remaining sum by \(C T^{-2}\) when \(N\ge C_0\sqrt T\). Thus
\[
 0\le\widehat g(p)\le C J^2 T^{-2}e^{-c'T|p|^2}.
\]
For fixed \(r\) this bounds the \(2r+2\) coordinate moment by \(C_r J^2T^{-r-5}\). To see the weighted lattice estimates, rescale \(p\) by \(\sqrt T\); the rescaled mesh has bounded spacing. The number of grid sites in each radial shell of unit width is at most a constant times its bounded-volume cube-packing estimate, with the reciprocal mesh-volume factor; Gaussian summation of any fixed polynomial is finite. The signed dipole result gives \(D_1\ge c_r J^2T^{-r-4}\) for the same allowed shell. Set
\(\mathcal D=N^{-4}\sum_p\widehat g(p)|p_1|^{2r}\).
Using \(|\sin t|\le |t|\), the bound \(|1-(\sin t/t)^{2r}|\le C_r\min(1,t^2)\) follows from cubic Taylor with integral remainder near zero and boundedness away from zero. Therefore
\[
 0\le\mathcal D-D_L\le C_r (L^2/T)D_1,\quad
 |D_L-D_1|\le C_r(L^2/T)D_1,
\]
where \(L=1\) in the second bound can be read exactly as zero. No sign from off-diagonal gauge integrals was used here.

## The result on the original marked gauge law

For any signed original measure \(\mu\) with \(|\mu|\le\nu\), the actual invariant kinetic annulus response satisfies
\[
 \left|\int\operatorname{Tr}(F_U A_L F_U A_L)\,d\mu
       - 3\mu(1)D_1\right|
 \le C_r C_M D_1
       \left[\mathbf1_{L>1}\frac{L^2}{T}
              +\left(\frac{T}{L^2}\right)^r E_T\right].
\tag{1}
\]
Indeed the native same-history estimate bounds its difference from \(3\mu(1)D_L\) by \(C_r C_M f(0)^2 E_T/L^{2r}\), and \(f(0)^2/D_1\le C_rT^r\). Then use the scalar result. The cutoff scales follow entirely before any Wilson Pfaffian source conversion.

If \(E_T\to0\), take \(L=\max(1,\lfloor\sqrt{T E_T^{1/(r+1)}}\rfloor)\). For \(L>1\) its square is comparable to \(T E_T^{1/(r+1)}\) and satisfies the allowed shell radius eventually; both errors in (1) are \(O(E_T^{1/(r+1)})\). If \(L=1\), \(T E_T^{1/(r+1)}<4\) and the remaining term \(T^r E_T\) is also \(O_r(E_T^{1/(r+1)})\). In particular \(T=\beta^\gamma\), any \(0<\gamma<1/2\) with \(\beta=4\log N\), gives \(E_T\to0\) and a physically vanishing stencil radius \(rL/N\). This reaches all scalar-comparison shell scales below the previous marked heat bound; the microscopic \(L=1\) estimate alone required \(\gamma<1/(r+2)\). If \(\nu(1)/C_M\) is bounded below, (1) gives a one-sided lower bound with the microscopic scalar normalization for the **full scalar** Hessian at \(A_L\), by positive-semidefinite annulus decomposition integrated against \(\nu\). For signed \(\mu\), (1) only controls the annulus and does not assert a one-sided full Hessian inequality.

No assertion here compares the true native \(A_L\) response to the true native \(A_1\) response in the extra range. The comparator is scalar, not the actual Pfaffian log derivative or aligned Ward weight. Nor does shrinking physical support prove a previously unestablished contact counterterm or uniform raw-mark lower bound. The exact replay tests the divided-difference multiplier polynomials, the scalar Taylor coefficient, and the integer stride balancing without floating rounding.
