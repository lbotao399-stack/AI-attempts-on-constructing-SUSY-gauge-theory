# Actual overlap opposite-chirality cofactor domination and a sharp higher-source obstruction

The existing massless pressure theorem controls plaquette deviations under the **true normalized Majorana gauge law** on the running trajectory. The result here bridges that estimate to a precisely identified physical source moment for an opposite-\(\mathrm{chir}\) two-row insertion, without replacing the Pfaffian law, dividing by a zero, inserting a second Majorana field, or taking a positive auxiliary mass in the final inequality. It also gives an exact Gaussian-algebra obstruction to extending the same argument to all bounded-degree sources without additional information. This is partial B02 input, not a proof of a normalized reflected sign for all physical words or a score change.

## Pointwise physical four-row majorant, also at actual Pfaffian zeros

Use literal donor normalization \(D_m=mI+(1-m)D_0\), \(m\in[0,1]\), \(A_m=C D_m\), \(P_m=\operatorname{Pf}A_m\) in its single physical orientation, \(J=\mathrm{spinJ}\) real skew unitary and \(\Gamma=\mathrm{chir}\). In particular \(\Gamma\) here is the donor's chirality grading, **not** the temporal \(\gamma_4\). For any actual half-supported or full source rows \(v,w\) of opposite chirality \(\Gamma v=v,\Gamma w=-w\), set \(j(v)=J\bar v\) and define the original ordered raw source coefficients
\[
 I_2=\int(v^T\psi)(w^T\psi)e^{\psi^TA_m\psi/2}\,d\psi,
 \qquad
 I_4=\int(v^T\psi)(w^T\psi)(jv)^T\psi\,(jw)^T\psi\,
       e^{\psi^TA_m\psi/2}\,d\psi .
\]
Rows may depend on the actual gauge field. \(j\) commutes with real adjoint gauge rotations, so existing covariance requirements on rows are preserved. Then
\[
 I_4\ge0,\qquad |I_2|^2\le P_m I_4
\]
pointwise, including \(m=0\) and actual Pfaffian zeros. This uses the displayed literal row order; an arbitrary permutation of the four rows need not give a nonnegative coefficient.

For invertible \(A_m\), write \(Q=A_m^{-1}\), \(q(v,w)=v^TQw\) and \(B(v,w)=v^TQJ\bar w\). The donor's quaternionic relation yields \(QJ=J\bar Q\), so \(q(jv,jw)=\overline{q(v,w)}\) and \(QJ\) is Hermitian. The conventions \(C=-J\Gamma\), \(J^2=-1\) give
\[
 QJ=-D_m^{-1}\Gamma .
\]
Since the eigenvalues of \(D_m\) are \(z=\frac{1+m}2+\frac{1-m}2e^{i\theta}\), their inverses have real part at least 1 whenever \(z\ne0\): \(\operatorname{Re}z-|z|^2=\frac{1-m}{2}m(1-\cos\theta)\ge0\). The same-chirality block of \(D_m^{-1}\) is Hermitian by \(\Gamma\)-hermiticity. Hence \(B(v,v)\le-\|v\|^2\) and \(B(w,w)\ge\|w\|^2\). The actual four-row ordered Pfaffian in this gauge is therefore
\[
 I_4/P_m=
 |q(v,w)|^2-B(v,v)B(w,w)+|B(v,w)|^2
 \ge |q(v,w)|^2+\|v\|^2\|w\|^2 .
\]
The two-row convention may give \(I_2/P_m=-q(v,w)\) for the positive quadratic exponential; its absolute square is as displayed. Four rows have the even pair sign. For all \(m>0\) both inequalities follow, and each raw coefficient is an original finite polynomial in \(A_m\) at fixed rows. By continuity at \(m=0\) and pointwise positivity of the physical positive-mass Pfaffian, both extend across every actual zero without taking a source ratio there. In particular any opposite-chirality two-row raw measure vanishes on \(P_0=0\) even if some other saturating source does not.

## Relative result in the original normalized real source law

Let \(d\mu_g\) be the full actual original \(W_\beta\) gauge Haar weight (including all support factors), \(Z=\int P_0\,d\mu_g>0\) and let \(\delta(U)\) be a bounded measurable scalar defect factor. Then
\[
 \frac{\int |\delta(U)I_2(U)|\,d\mu_g}{Z}
 \le \left(\frac{\int |\delta|^2 P_0\,d\mu_g}{Z}\right)^{1/2}
      \left(\frac{\int I_4\,d\mu_g}{Z}\right)^{1/2}.
\]
It is simply Cauchy–Schwarz after the genuine one-field polynomial domination, so the first expectation is the actual physical normalized Pfaffian law, and the second is the actual ordered **one-field** source function with four rows, not a doubled vacuum. Apply the established massless pressure concentration at \(\beta=4\log N\) to a local plaquette displacement \(\delta=\|I-U_p\|\) or a fixed finite sum of such displacements. The [matched native massless pressure bound](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/main/n1/research/overlap_adjoint_20261205/running_massless_pressure.md) gives mean energy \(O(V/\beta)\); translation invariance of the AP gauge law makes the mean in each fixed plane constant over sites, and the sum of all plane means is bounded by the total. Thus for a fixed bounded-size set of tagged plaquettes the square-root factor is \(O(\beta^{-1/2})\). Consequently a physical normalized four-row moment of size \(o(\beta)\), with rows and any prescribed renormalization held as in the actual target, would make this opposite-chirality insertion defect vanish. For an event indicator the first factor is exactly the square root of the actual event probability; this gives the corresponding real-law transfer without an intensive uniform-in-gauge inverse bound. The estimate does not itself bound the four-row moment; neither vacuum pressure nor a spectral gap for the different Hermitian Wilson kernel is such a bound. It also does not prove that a full reflected defect decomposes into these particular factorized two-row terms.

## Exact warning: the domination does not bootstrap to general balanced four-row sources

There is a finite Gaussian countermodel **with the exact same normalized GW and quaternionic algebra**, though not claimed realized by an actual gauge field. Use two chirality blocks of dimension four with \(J_4=\left(\begin{smallmatrix}0&I_2\\-I_2&0\end{smallmatrix}\right)\), repeated. Let
\[
 L=\begin{pmatrix}0&1\\-1&0\end{pmatrix},\qquad
 M=\tfrac12\begin{pmatrix}I_2&L\\-L&I_2\end{pmatrix}.
\]
This real symmetric projection has complex rank two, commutes with \(J_4\), and is one quaternionic rank. For \(\lambda>0\) set
\[
 K=\begin{pmatrix}0&\lambda M\\-\lambda M&0\end{pmatrix},\qquad
 D=(I+K)^{-1}.
\]
It is \(\Gamma\)-Hermitian, normal, quaternionic-real, with \(D^{-1}+D^{-\dagger}=2I\); equivalently \(D=(I+U)/2\) with real unitary Cayley \(U\). Its physical positive orientation has \(P=\operatorname{Pf}(CD)=(1+\lambda^2)^{-1}\): four singular values are \((1+\lambda^2)^{-1/2}\), four equal one. Take the first two (J-isotropic) coordinate rows in each chirality. Since \(Q=(I+K)\Gamma J\), the restricted same-chirality skew is zero while the \(2\times2\) cross block is \(\lambda L/2\). The actual raw four-row coefficient has absolute value \(P\lambda^2/4\) and tends to \(1/4\) as \(P\to0\). Its Kramers-completed literal eight-row coefficient is the top-volume sign \(+1\), as the four \(j\)-rows are exactly the omitted coordinate partners with net even signs. Thus \(|I_4|^2\le P I_8\) already fails for \(\lambda\ge5\). In particular a pressure theorem and the GW/quaternionic identities alone cannot give pointwise opposite-chirality two-row-style control of all higher cofactor measures, even without any chirality imbalance. Extra geometric/spectral control of the native gauge family or a different full reflected positivity argument remains required.

Exact replay verifies 578 integer algebra identities for the ordered four-row positivity, quaternionic projection, and the balanced four-row failure. No score change.

## Local four-row cost bounded by physical mass-response density

Suppose both row supports lie in a fixed finite set \(S\) of lattice sites, with arbitrary gauge-dependent coefficients and uniform norm bounds \(L_v,L_w\). For \(0<m<1\), put \(K_m=D_m^{-\dagger}D_m^{-1}\succeq0\), and \(P_S\) the corresponding site projector including all local spin and color. Each term of the ordered expression for \(I_4/P_m\) is bounded in absolute value by \(L_v^2L_w^2\operatorname{tr}(P_S K_m)\). For the squared off-diagonal terms, use Hilbert Cauchy–Schwarz and note that \(C^{-1},J,\Gamma\) preserve the support and norm of a source row. For the product of diagonal terms, bound each by its squared row norm times \((\operatorname{tr}P_S K_m)^{1/2}\) and multiply. Thus the sum is bounded by three times this quantity. The true normalized gauge law with any fixed \(m>0\) is translation invariant, also in time: moving the AP seam back to its chosen coordinate location is a sign change of the even-dimensional site spin-color variables, preserving the ordered Pfaffian and conjugating \(K_m\). Hence the averaged site trace is \(|S|/V\) of the global trace, \(V=|\Lambda|\).

For \(\lambda=m^2\) the original mass variation at fixed \(\beta\) gives the exact identity
\[
 \partial_\lambda\log P_{\sqrt\lambda}
    =\frac{\operatorname{tr}K_{\sqrt\lambda}-12V}{4(1-\lambda)} .
\]
Indeed each \(D_m\) singular value squared is \(\lambda+(1-\lambda)\sigma_0^2\), and the Pfaffian is the product of their fourth roots. Since the true gauge density is not changed with mass, integrating the derivative yields the derivative of the actual \(Z_{\sqrt\lambda}\). Consequently
\[
 \frac{\int I_4(m)\,d\mu_g}{Z_m}
 \le 3L_v^2L_w^2 |S|
  \left[12+\frac{4(1-\lambda)}{V}\partial_\lambda\log Z_{\sqrt\lambda}\right].
\]
At fixed cutoff the left side converges to the actual massless normalized four-row coefficient by finite-polynomial continuity and positivity of \(Z_0\). The liminf of the right side therefore bounds the massless moment in the extended sense. In particular, an actual low-mass susceptibility **density** bound \(V^{-1}\partial_\lambda\log Z_{\sqrt\lambda}=o(\beta)\) near zero on the prescribed running family would make the previous local two-row defect vanish for uniformly bounded local rows. Extensive known pressure bounds do not imply this mass derivative bound, and topological or very soft sectors may drive this quantity. This is an exact reformulation of a sufficient physical cofactor control, not a mass susceptibility estimate.

## A controlled positive-mass window, not the target critical window

The actual positive-mass Pfaffian satisfies \(p_D\le p_m\le 1\) from its exact circle eigenvalues, so the same matched pressure argument gives \(\mathbb E_m{\cal E}/V=O(\beta^{-1})\) uniformly in \(m\in(0,1/2]\). The native low count \(F(x)\) for the original \(D^\dagger D\) is bounded by \(CV[x^2+N^{-4}+{\cal E}/V]\) on every admitted field. With \(D_m^\dagger D_m=m^2+(1-m^2)D^\dagger D\), integration by parts against this counting function gives
\[
 \frac1V\mathbb E_m\operatorname{Tr}(D_m^\dagger D_m)^{-1}
 \le C\{1+(\beta^{-1}+N^{-4})/m^2\}.
\]
The boundary at \(x=1\) contributes a constant and the remaining integral is bounded using \(-[1/(m^2+(1-m^2)x)]'\lesssim (m^2+x)^{-2}\). Accordingly the genuine fixed-support opposite-chirality tagged-plaquette defect at positive mass is at most
\[
 C\left(\beta^{-1/2}+\frac{1}{\beta m}+\frac{N^{-2}}{\sqrt\beta\,m}\right).
\]
For \(\beta\asymp\log N\) this vanishes for \(m\gg\beta^{-1}\), but **not** at the prescribed physical \(m\asymp N^{-2}\) or at the massless target. This is a bound in the actual mass-\(m\) measure, not an auxiliary regulator used to assert a massless sign.
