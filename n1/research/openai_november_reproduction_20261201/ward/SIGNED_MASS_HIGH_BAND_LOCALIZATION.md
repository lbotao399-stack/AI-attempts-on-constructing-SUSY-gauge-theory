# Where the high-transfer-gap part of the original Ward mass slope can remain

Use the same physical signed AP transfer \(X>0\), \(Z=\operatorname{Tr}X^N\), \(t=N/3\), original complete source marks, and original one-slot connected scalar insertion \(H=\widehat H-h_0I\), with \(\|H\|\le CV_s\). Keep both thermal arcs and only split the exact unmarked-slot derivative at the fixed base mass. No projection is differentiated. This complements CURRENT_CONDITIONAL_MASS_SLOPE; it does not certify a positive slope.

## A. Actual high-source tails at interior slots

Rotate a disjoint unmarked scalar insertion to read
\[
 {\cal I}_{A,B}(a,b,c)=Z^{-1}\operatorname{Tr}[H X^a A X^b B^\dagger X^c],
 \quad a+b+c=N .
\]
The exact original grouped width corrections contribute bounded shifts to the exponents. Define
\[
 {\cal G}_A(v)=Z^{-1}\|X^{v/2} A X^{(N-v)/2}\|_2^2,\qquad
 \xi_{ij}=\log(\lambda_i/\lambda_j).
\]
At points where \(2a,2c\in[0,N]\), cyclicity and physical Hilbert--Schmidt Cauchy--Schwarz give
\[
 |{\cal I}_{A,B}(a,b,c)|\le \|H\|\,\sqrt{{\cal G}_A(2a){\cal G}_B(2c)}.
 \tag{1}
\]
In fact take factors \(X^a A X^{N/2-a}\) and \(X^c B X^{N/2-c}\); their join preserves the exact power \(b\). For \(2a,2c\in[2s,N-2s]\), a mark on \(|\xi|>\Lambda\) gains \(e^{-s\Lambda/2}\) in (1) compared with the square root of the sum of its true source squares at the earlier and later lags \(2a\pm s\), respectively \(2c\pm s\). The squared-weight ratio is \(e^{(v-v')\xi}\); set \(v'=v+s\) for \(\xi>0\) and \(v'=v-s\) otherwise. For the centered clock factor \(\sinh \xi\), consume at most two units of \(s\) in the squared exponential; for the low part the multiplying factor is bounded by \(\sinh\Lambda\). This is valid for complete unbounded relative electric forms by positive finite spectral approximation and the established full-mark thermal squares at the comparison lags. The actual source width must be smaller than \(s\).

Set \(s=\eta N\), with \(\eta>0\) fixed and sufficiently small, and \(\Lambda=M\log N/N\). At these slots, terms with a high external source are smaller than any prescribed inverse power by choosing \(M\) large enough; the total number of slots, \(\|H\|\), and the true reflected norms at comparison lags have polynomial upper bounds. On the short scalar arc this removes all but an \(O(\eta N)\) neighborhood of each of its ends. On the long scalar arc it pays the central interval \(a,c\in[s,N/2-s]\), but not the boundary interval of order \(N\). Both arcs use the same original \(Z\).

## B. Original normalization if only the scalar's transfer gap is filtered

Let \(H_\ell=f(N\operatorname{ad}_{\log X}/L)H\) at the fixed base, where \(f\) is smooth, equal to one on \([-1,1]\), and vanishes outside \([-2,2]\). The original \(H\) is recovered by adding \(H-H_\ell\). Without reweighting any gauge history, move the clock using the scalar instead of the sources. Set \(r=(a+c)/2\). Then
\[
 {\cal I}_{A,B}(a,b,c;H_\ell)
 =Z^{-1}\operatorname{Tr}[\widetilde H_\ell X^r A X^b B^\dagger X^r],
 \qquad
 \widetilde H_\ell=X^{(c-a)/2}H_\ell X^{(a-c)/2}.
 \tag{2}
\]
The shifted scalar operator is defined by Fourier functional calculus of the relative transfer gap. Its norm is at most \(\|H\|\,\|\widehat {e^{v y}f(y)}\|_1\) with \(|v|\le L/2\) (normalized Fourier convention). Integration by parts yields \(C_f(1+L)^2e^L\|H\|\); no individual transfer inverse acts on a general vector. In (2), both current factors have the original reflected norm at the single physical lag \(a+c\), irrespective of the position of the scalar insertion. The earlier/later true-lag estimates now apply to a high mark at **every** disjoint unmarked slot on either arc, including near its ends. The centered difference costs fixed integer offsets as above. If \(L=K\log N\) for fixed \(K\), the modular norm loses only a polynomial, and choosing \(M\) after \(K\) makes the original full-mark high-source tail within this scalar component smaller than any desired inverse power.

There is an exact support constraint. In a trace around the spectral triangle, write scalar gap \(\xi_H=\log(\lambda_i/\lambda_j)\) and the two marked same-orientation gaps \(\xi_A=\log(\lambda_j/\lambda_k)\), \(\xi_B=\log(\lambda_i/\lambda_k)\). Then \(\xi_B-\xi_A=\xi_H\). A marked gap greater than \(\Lambda\) in magnitude thus forces the other marked gap to have magnitude greater than \(\Lambda-2L/N\) in the filtered scalar component. Conversely scalar entries with \(|\xi_H|>2\Lambda\) have zero pairing against two marks both supported on \(|\xi|\le\Lambda\). This uses relative gaps, not a restriction of individual energies or a modified partition.

Together (1) and (2) isolate the not-yet-controlled high-source derivative to the high scalar-transfer-gap component on the late/early clock-boundary slots, separately from genuinely overlapping/contact slots. At a true numerator root apply the split in the exact frozen zero-mean residual and then contract against the independent (unmodified) \(d\)-history. Nothing here bounds the sign of the remaining term, divides the superpolynomial bounds by an unknown Wronskian, finds an actual current floor, or changes the score. All roots and endpoints still refer to the original unsplit numerator and determinant.

The already proved complete-source upper via the arithmetic/geometric thermal inequality is uniform in all admitted disjoint lags, not only a fixed macroscopic strip. Consequently one can take \(s=\lfloor N/(\log N)^r\rfloor\) and \(\Lambda=M(\log N)^{1+r}/N\) for any fixed \(r>0\). With \(M\) chosen for the desired inverse power, all but \(o(N)\) short-arc slots are paid. Approximately one third of a whole period on the long arc is still exceptional. This shrinking buffer concerns an absolute high-band derivative estimate; it does not claim the current-conditioned multiplicative bound at this wider source cutoff without paying its modular constants separately.

## C. Both arcs, all except a sublinear endpoint buffer: adaptable Schatten clocks

The order-\(N\) long-arc loss in the elementary Hilbert--Schmidt split (1) is avoidable **without** filtering \(H\). Work on any slot with \(a,c\ge s,\ b\ge2s\). For a complete relative mark write its finite groups \(A\) in the physical transfer frame with their original bounded-width outer clock shifts. Each raw group is bounded by a polynomial in \(N\) in operator norm (bare magnetic and the grouped force terms), or satisfies
\[
 AA^\dagger,\ A^\dagger A\ \preceq C(1+\mathcal C),
 \qquad \mathcal C=V_s^{-1}\sum_e C_e
\]
by the actual electric/CAR bound of NEAR_POLE_SPATIAL_SUM_AND_MARKED_MASS_RESPONSE. Any half-step modular prefactors can be absorbed by losing a fixed number of powers from the two cushions below. This assumes the undifferentiated width and extra centered shifts are bounded independently of \(N\), and is applied only to disjoint true unmarked scalar slots.

For nonnegative \(u,v\) of order \(s\), let \(p=N/(u+v)\), \(q=N/u\ge2\). With the actual thermal state \(\omega(Y)=\operatorname{Tr}(X^NY)/Z\), Schatten Hölder and positive Araki--Lieb--Thirring give
\[
 \|X^u A X^v\|_p
 \le \|X^u A\|_q\|X^v\|_{N/v}
 \le C\, Z^{(u+v)/N}\,\omega((1+\mathcal C)^{q/2})^{1/q}.
 \tag{3}
\]
The last inequality follows by positive order on \(X^u AA^\dagger X^u\), then applying the trace-power inequality to \(X^u(1+\mathcal C)X^u\), with \(uq=N\). Bounded groups use their operator bounds directly instead. Positive spectral compression and passage to the weighted ideal justify the same estimate for the full original electric groups; no active charge cutoff remains in the expression.

This estimate permits \(s=\lfloor N/(\log N)^r\rfloor\), any fixed \(r>0\), rather than only a fixed fractional clock. For \(q=O((\log N)^r)\) use the *explicit-in-order* original signed local Casimir estimate in physical_local_casimir_moments.md, equation (1), with one link and \(k=\lceil q/2\rceil\). Convex averaging of the commuting link Casimirs extends it to \(\mathcal C\), with only a fixed incidence constant to the power \(k\); here \(J=N^3+\operatorname{polylog}N\). Taking the \(1/q\) power gives a polynomial in \(N\) uniform in this range, since \(k/q\) is bounded. This use of logarithmically growing moment order is not implied merely by existence of polynomial bounds for each fixed moment.

Take a smooth high-source partition \(\chi_+(\xi/\Lambda)+\chi_-(\xi/\Lambda)\), supported in the two directions \(\pm\xi\ge\Lambda\), equal to one when \(|\xi|\ge2\Lambda\). In \(X^s A_{\rm high}X^s\), the positive-gap part is the matrix Fourier multiplier with function \(\chi_+(\xi/\Lambda)e^{-(s/2)\xi}\) applied to \(X^{3s/2} A X^{s/2}\); the negative-gap part moves the powers oppositely. Unitary modular conjugations preserve every Schatten \(p\)-norm, so the resulting multiplicative loss is bounded by the Fourier \(L^1\)-norm. In the variable \(y=\xi/\Lambda\), the standard \(H^1\) estimate for this norm gives \(C(1+s\Lambda)^2e^{-c s\Lambda}\) for \(s\Lambda\ge1\). Fixed clock offsets, including a \(\sinh\xi\) from a moved centered mark when disjoint, are incorporated in the same multiplier and only decrease the available exponent by a fixed amount. For the low component a smooth compact multiplier has bounded Fourier \(L^1\)-norm (and acquires \(O(\sinh(2\Lambda))\) for a centered shift as \(\Lambda\to0\)). Therefore all such groups are bounded by a polynomial times \(Z^{2s/N}\), and the high ones gain the indicated exponential.

Now factor exactly
\[
 {\cal I}_{A,B}
 = Z^{-1}\operatorname{Tr}\big[
 H X^{a-s} (X^s A X^s) X^{b-2s}
 (X^s B^\dagger X^s) X^{c-s}\big].
\]
Use each marked factor in Schatten \(N/(2s)\), \(H\) in operator norm, and the remaining heat powers in Schatten with reciprocal exponent equal to their clock divided by \(N\) (zero power uses operator norm). These reciprocals sum to \(1\) since neither clock is replaced. Thus the \(Z\)-powers cancel exactly. A high external source costs at most \(P(N)e^{-c s\Lambda}\), including the polynomial slot count, for some fixed polynomial \(P\) independent of the chosen \(M\) up to fixed prefactors. Take \(\Lambda=M(\log N)^{1+r}/N\). For any chosen inverse power, \(M\) can be fixed large enough. This pays the high-external-source derivative for the **whole unrestricted scalar** and for either original arc whenever the scalar is outside the \(O(s)\) endpoint neighborhoods, because the other arc has macroscopic length and thus \(b\ge2s\). Actual marked/contact slots are separate. Combining this with (2) leaves a genuine high-source/high-scalar issue only in sublinear endpoint collars, not an order-\(N\) interval on the long arc. Even now, an absolute bound on the paid interior does not justify division by the unknown original \(W\). The unsigned low-source slope, sign alignment, and actual norm floor remain open.

### Within either endpoint collar only one high-gap orientation is unpaid

If \(a<s\), the far mark \(B\) still has both cushions (\(c\gg s\), \(b\gg s\)), so its high part is paid regardless of \(A\). Give \(A\) only a right cushion \(X^s\), paid in Schatten \(N/s\). For \(\xi_A>0\),
\[
 A_{\rm high,+} X^s
   = {\cal M}_{\chi_+(\cdot/\Lambda)e^{-s(\cdot)/2}}
        (X^{s/2} A X^{s/2}),
\]
which has the identical high decay by (3) and Schatten Fourier averaging. The unnormalized residual \(Z\)-power is \(Z^{s/N}\) and is again exactly canceled by the other factors. A fixed original relative shift may be put in the same multiplier. For a low or transition part of \(A X^s\) without one of the two cushions, its bounded smooth spectral multiplier acts directly on the one-sided Schatten norm; the norm of \(A X^s\) is supplied by the adjoint form of (3), using \(A^\dagger A\). All factorizations for the other endpoint \(c<s\) follow after replacing \(B^\dagger\) with the adjoint of \(B\) and using the marked same-orientation gap \(\xi_B\).

Thus at the near-\(A\) collar only high \(\xi_A<-\Lambda\) in a trace with nonhigh \(B\) is unpaid, and conversely for \(B\). More precisely, if \(|\xi_A|>2\Lambda\) and \(|\xi_B|\le 2\Lambda\) no strict scalar floor follows right at the cutoff. With a separate collar threshold \(|\xi_A|>4\Lambda\), the unresolved \(\xi_A< -4\Lambda\), \(|\xi_B|\le2\Lambda\) entails \(\xi_H>2\Lambda\) by the exact triangle. The reverse orientation applies at the collar of \(B\). The complementary low-scalar estimate in §B is independent of this finer orientation. There is no assumption that the opposite scalar transition signs cancel when the original arcs are added.

### Polylogarithmic endpoint width at a vanishing microscopic radius

Equation (1) of the original Casimir-moment donor is explicit for every integer \(k\), and more is true than the logarithmically growing order used above. For one active link and \(k=O(N)\), its displayed \(J=J_0+N^3+24(k+1)(J_0+2)\) is \(O(N^3)\), since \(J_0=O(\beta+(k+1)^2)\). With \(k=\lceil q/2\rceil\), the \(1/q\) root is still bounded by a fixed polynomial, uniformly for \(2\le q\le C N\). Thus whenever the existing heat cushions are at least a large fixed number of steps, equation (3) remains an original-\(Z\) polynomial estimate. For any fixed \(r>0\) choose instead \(s=\lceil(\log N)^{1+r}\rceil\) and \(\Lambda=M\log N/s=O((\log N)^{-r})\). This pays the high-external-source derivative outside a truly polylogarithmic collar on **both** thermal arcs at a vanishing microscopic threshold. For example, \(r>1\) puts the threshold below the bare pole scale \(1/\beta\). It leaves all frequencies below that threshold unconstrained, and in particular is **not** a compact physical energy-difference estimate. The preceding \(s=N/(\log N)^r\) choice is available when the source radius must be closer to the true physical scale. Both are alternatives in the exact split, not changes of the regulator.
