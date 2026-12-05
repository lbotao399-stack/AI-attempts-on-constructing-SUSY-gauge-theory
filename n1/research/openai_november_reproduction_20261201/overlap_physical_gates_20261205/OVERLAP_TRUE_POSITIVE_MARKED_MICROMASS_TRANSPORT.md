# True local positive marked norm across a varying physical micro-mass

This is an actual same-field **positive marked** transport lemma for the original canonical terminal and physical Ward mass \(m>0\). It does not assume the physical low pair count is small or that fixed-rank \(Q\) captures them. It separates the original signed two-arc numerator/absolute-mark law from the positive diagonal/propagated-row norms introduced here. Useful for B02/N-local soft mass variation if an actual source-weighted anchor is known. No score or regulator change.

## Exact contraction form of the original Gaussian contact with physical mass

On any actual admitted gauge field use its true half-normalized overlap \(D\), \(V=2D-I\) unitary, physical \(D_m=(1-m)D+mI\), and genuine \(A_m=D_m+\tau P\), \(P=Q^\dagger Q\) from its unchanged literal terminal assembly. Fix \(\tau\ge0\) and \(Q\) when differentiating \(m\). \(B=I+\tau P\) is positive. The exact identity is
\[
\widehat A_m=B^{-1/2}A_mB^{-1/2}=\frac{1+m}{2}I+\frac{1-m}{2}C,\qquad
C=B^{-1/2}(V+\tau P)B^{-1/2}.
\]
Here \(C\) is a contraction, not necessarily normal: write \(L=B^{-1/2}\), \(R=(I-L^2)^{1/2}\), then \(C=LVL+R^2\) is a coisometric compression of \(V\oplus I\) through \([L,R]\). Thus \(\operatorname{Re}\widehat A_m\ge mI\) with genuine \(\widehat G_m=\widehat A_m^{-1}=B^{1/2}A_m^{-1}B^{1/2}\). No low detector rank or Wilson donor gap other than the original overlap definition is used. Given an actual covariant mark row \(f\), use its true normalized coordinate \(\widehat f=B^{-1/2}f\), so
\[
\langle f,A_m^{-1}f\rangle=\langle\widehat f,\widehat G_m\widehat f\rangle.
\]

For every \(0<m\le m'<1\), exact resolvent identity and accretivity give
\[
\frac m{m'}\|\widehat G_m\widehat f\|\le\|\widehat G_{m'}\widehat f\|
\le\frac{1-m}{1-m'}\|\widehat G_m\widehat f\|.
\]
Indeed \(\widehat G_{m'}=\frac{1-m}{1-m'}(I+s\widehat G_m)^{-1}\widehat G_m\), \(s=(m'-m)/(1-m')\), and \(1/(1+s/m)\) bounds the least singular value of \((I+s\widehat G_m)^{-1}\) from below, while its norm is at most \(1\) by accretivity. Same holds for the adjoint. Undoing \(B\) only costs its true uniform bounded condition number (original \(\tau\) small and \(\|Q\|\le1\)), or keep the actual \(B\) metric to retain the sharp constants. This transports the true propagated positive row norm across comparable micro-masses even if fixed-rank terminal missed many bad modes.

## Sharper positive diagonal marked comparison by an exact spectral harmonic law

Define the actual positive diagonal mark
\[
R_m(f)=\operatorname{Re}\langle f,A_m^{-1}f\rangle
=\operatorname{Re}\langle\widehat f,\widehat G_m\widehat f\rangle.
\]
For the nonnormal \(C\) this has an exact positive spectral/harmonic representation: for fixed \(\widehat f\) the scalar analytic function \(\langle\widehat f,(I-zC)^{-1}\widehat f\rangle\) on \(|z|<1\) satisfies \(\operatorname{Re}\langle\widehat f,[2(I-zC)^{-1}-I]\widehat f\rangle\ge0\). Proof: use \(R_z=(I-zC)^{-1}\) and exact \(\operatorname{Re}[2R_z-I]=R_z^\dagger(I-|z|^2 C^\dagger C)R_z\ge0\). Therefore its real harmonic part is the Poisson integral of a positive finite measure of mass \(\|\widehat f\|^2\): construct weak limits of the positive boundary values on radii increasing to one (circle compact, fixed total mass by mean-value), and recover interior harmonic values by standard Poisson formula on each radius. Equivalently this is the self-contained scalar unitary-dilation law for the true contraction, not an assertion that \(C\) is normal. Evaluating at \(z=-(1-m)/(1+m)\) gives
\[
R_m(f)=\frac{\|\widehat f\|^2+\int P_m(\theta)\,d\nu_f(\theta)}{1+m},\qquad
P_m(\theta)=\frac{m}{m^2+(1-m^2)|(1+e^{i\theta})/2|^2}.
\]
The same true \(\nu_f\) for the two masses carries nonnormality; it is not identified with the bare physical spectrum or any independent probability over gauges. Since \(m/m'\le P_{m'}(\theta)/P_m(\theta)\le m'/m\) exactly, get the sharp positive comparison
\[
\frac{1+m}{1+m'}\frac m{m'}\,R_m(f)\le R_{m'}(f)
\le \frac{1+m}{1+m'}\frac{m'}m\,R_m(f).
\]
Also \(m\|\widehat G_m\widehat f\|^2\le R_m(f)\), and the same for the adjoint, by the ordinary accretive inverse identity. These bounds are gauge-covariant for every actual row \(f\). No rank term appears; a missed low mode can make a row's anchor large, but a fixed positive reference cannot be invalidated purely by changing \(m\) within a comparable micro-mass window.

## True cross-mark residual and what is/not transported

For original two literal covariant rows \(f,g\) (both AP arcs remain in \(A_m\)), fixed on the same field as physical mass changes, exact identity
\[
\widehat G_{m'}-\widehat G_m=-(m'-m)\widehat G_{m'}\left(I-\tfrac12(I+C)\right)\widehat G_m
\]
and contraction \(\|I-\frac12(I+C)\|\le1\) imply the signed marked cross-error bound
\[
|\langle f,(A_{m'}^{-1}-A_m^{-1})g\rangle|
\le |m'-m|\sqrt{R_{m'}(f)R_m(g)/(m'm)}.
\]
The transpose/\(C\)-converted real Majorana source form is the same estimate on its actual converted rows. This is not the sign of that cross form. It permits a true local positive same-field anchor in any interval \([c_-N^{-2},c_+N^{-2}]\) to control all other masses there (or a shorter step for \(o(1)\) relative residual); it removes reliance on bulk rank and an absolute global inverse. The positive diagonal \(|T_m|R_m(f)\) is a genuine shifted diagonal source numerator, **not** \(|n_m|\) for the original separated signed pair. \(\|\widehat G_m\widehat f\|^2\) is a true propagated-row square and not an assertion of a probability proportional to a second Pf replica.

For any fixed original gauge-weighted measure \(d\mu\) (e.g. the exact actual absolute raw-source measure at an explicitly chosen base mass or the corresponding true shifted-\(T\) measure at that mass), the pointwise positive comparisons immediately integrate using that **same** measure. They do not automatically compare expectations under two different moving \(|n_m|\) or \(T_m\) normalized laws: that requires the actual same-history likelihood or pressure covariance, and the known rank pressure obstruction gives a reason not to drop it. If the literal rows themselves depend on physical mass, their true derivatives/changes appear as separate marked terms by adding and subtracting fixed rows; no spurious contact was canceled. This scope is useful for B02/N-local soft mass errors while preserving original source units. No ambient anchor, signed lower, or score.

## Actual terminal cofactor consequence, finite marked matrix rather than a pressure derivative

Let \(f_A\) be the actual \(C\)-converted ordered mark ends (left/right) and the normalized terminal rows \(\sqrt\tau Q_j^\dagger\) at one fixed retained resolution (fixed finite number). In same literal Gaussian terminal units, \(J_m=n_m/T_m\) is the exact finite polynomial in the ordered Wick contractions of these \(f_A\) with \(G_m=A_m^{-1}\): the contact-minus expansion stops at the fixed copied-terminal rank. Hold literal rows fixed in \(m\) (or pay their separate exact contacts). At anchor \(m_0\) in a comparable micro-mass interval let \(R_A=R_{m_0}(f_A)\), \(K_0=\max_{A,B}|\langle f_A,G_{m_0}f_B\rangle|\), all marked contractions in the same \(C\) order (include the conjugate-converted endpoint where needed), and \(R=\max_A R_A\). For \(m,m'\) in the interval with lower endpoint \(m_-\) and ratio upper/lower bounded, the exact marked polynomial telescoping gives
\[
|J_m-J_{m'}|\le C_r\,(|m-m'|/m_-)\,R\,[1+K_0+C R |I|/m_-]^{d-1},
\]
where \(d\) is the finite maximum number of Wick pairings in that true fixed-rank mark and \(|I|\) is the interval width. Proof: each contraction changes by at most \(C|m-m'|R/m_-\) from the positive diagonal law and exact cross response; uniform port matrix bound follows by comparison to \(m_0\); each monomial telescopes retaining the two original rows and all terminal contacts. This gives a conditional same-top cofactor transfer across masses with no *total* Pf pressure derivative or count assumption. It is not claimed that diagonal real \(R_A\) alone controls the anchor \(K_0\): the true imaginary/off-diagonal phase may be large even when the real positive norms are modest. Nor does an absolute residual imply a signed or relative lower without the actual original absolute mark scale. No move between different \(\mu_{|n|}\) or shifted normalizations is hidden in this fixed-field inequality.

Positive-mass scope is essential. These estimates do not cross \(m=0\) or continue to a negative Ward-mass bracket without a separate actual gap: an unlifted physical zero produces \(1/m\) in its true marked response, while a captured exact zero of the original \(D\) yields \((m+\tau)^{-1}\) on that detector channel and therefore a genuine pole at \(m=-\tau\). This is why positive marked transport does not directly settle a negative-endpoint Majorana comparison.
