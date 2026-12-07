# Exact normal tube of the color-entangled native X3 residue

Fix a sufficiently fine cutoff and the strict-collar color-entangled neutral quartet constructed in the preceding note. Use the original source and the original positive massless Pfaffian measure \(d\nu\). On a compact sufficiently small product chart about the constructed witness, let \(b\in\mathbb H\simeq\mathbb R^4\) denote the four derivative-transverse opening coordinates and \(w\in W\) the other gauge coordinates. The source \(R\) below is the **raw** original Grassmann polynomial (in the native matrix), or its fixed real sign projection with nonzero residue. Neither \(\nu\) nor the raw source is redefined. All asymptotics are at this fixed cutoff.

## True Pfaffian factor

In the exact Feshbach reduction with hard block invertible, each soft chirality is one quaternion line. The inherited \(\gamma_5\) relation makes the diagonal blocks Hermitian real quaternion scalars \(a,d\), with off-diagonal \(b,-b^\dagger\). The diagonal parts of the inherited exact GW relation give
\[
 a=a^2+|b|^2,\qquad d=d^2+|b|^2 .
\]
Since we start at the zero branch, \(a=d=s=(1-\sqrt{1-4|b|^2})/2=|b|^2+O(|b|^4)\). In particular \(S^\dagger S=sI\) and \(\det S=s^2\). The exact determinant reduction and the physical oriented positive Pfaffian give \(p=sK(b,w)\), where \(K>0\) is the smooth square root of the hard determinant magnitude (charge-conjugation determinant convention fixed). The nonzero derivative of the four control directions allows \(b,w\) to be taken as genuine coordinate variables in the full original Haar space: augment those linearly independent tangents to an ordinary chart and apply the real inverse function theorem. Its actual Jacobian appears in \(J(b,w)>0\) along with the original Wilson and smooth collar factors. Thus \(d\nu=pJ\,db\,dw\). The exact raw residue is \(R(0,w)\); shrink \(W\) with positive volume so this smooth real function is bounded away from zero with constant sign, including on its closure.

## Exact fixed-cutoff tube and moment thresholds

Let \({\cal U}_\delta=\{|b|<\delta,\ w\in W\}\). Angular odd terms vanish on the complete four-ball, so
\[
 \begin{aligned}
 \int_{{\cal U}_\delta}R J\,db\,dw
    &=\frac{\pi^2}{2}\delta^4\int_W R(0,w)J(0,w)\,dw+O_N(\delta^6),\\
 \nu({\cal U}_\delta)
    &=\frac{\pi^2}{3}\delta^6\int_W K(0,w)J(0,w)\,dw+O_N(\delta^8).
 \end{aligned}
\]
The constants are the unit four-ball volume and its integral of \(|b|^2\), respectively. Hence the true conditional signed expectation of \(R/p\) on this tube has leading \(\delta^{-2}\) with coefficient \(3/2\) times the ratio of the above two \(w\)-integrals, with bounded remainder. This directly uses the original denominator, not bare Haar probability.

There is also a sharp distribution tail within a fixed sufficiently small chart \({\cal U}_{\delta_0}\). Put \(F(w)=|R(0,w)|/K(0,w)>0\). In polar coordinates \(r=|b|\), the magnitude of the physical normalized reader is \(F(w)r^{-2}(1+O_N(r))\), while \(pJ=r^2(K(0,w)J(0,w)+O_N(r))\). Setting \(r=v/\sqrt{L}\) and applying bounded dominated convergence in \(v,\omega,w\) yields
\[
 \nu\big({\cal U}_{\delta_0}\cap\{|R/p|>L\}\big)
 \sim \frac{\pi^2}{3}L^{-3}
           \int_W F(w)^3 K(0,w)J(0,w)\,dw .
\]
The \(v\) integration is over a bounded interval because the level set requires \(r\le C_N/\sqrt L\). This proves exactly the local moment threshold \(0<q<3\) under the true Pf measure; \(q=3\) diverges logarithmically. Since the chart has positive weight, this also rules out a global same-polarization \(L^3\) bound at every sufficiently fine fixed cutoff; no global conclusion for \(q<3\) follows. Separately the original full inverse scales as \(r^{-1}\) up to positive fixed-chart factors, by the exact two-sided block triangular reduction and \(S^\dagger S=sI\). Its local moment threshold is \(0<q<6\).

The exact stratum is Haar-null in these charts but the weighted conditional reader is unbounded as the tube shrinks. Its unnormalized numerator still vanishes like \(\delta^4\) and its contribution to any ambient sign requires a separate measure estimate. No uniform chart weights/radii or score claim.
