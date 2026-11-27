# Proper time inversion: ordinary Ward parity is not a signed cancellation
Pinned #160 b8a7149566fab1068bc71aeb92610c329c9df02f mixed N36 Wilson–Majorana full χ source. Fixed original bare β, θ=0, AP time. No sampling/GPU/Git; no physical β0 claim.

Let R(x0,x1,x2,x3)=−(x0,x1,x2,x3), determinant +1, fixing the source. On oriented bonds U^R_(x,μ)=U_(−x−eμ,μ)^−1. This is product-Haar measure preserving and S_g invariant by permutation/inversion of oriented plaquettes. Lift spinors via the proper spin representative γ5, with γ5^-1 γμ γ5=−γμ and γ5^T C γ5=C; use antiperiodic temporal section on the cover. Thus Wilson–Majorana matrices are congruent including the AP seam (the spinor lattice pullback is a signed permutation repeated 12 times, so the charge-normalized Pf orientation is unchanged). Full χ is a spinor under R; T0,S0 pick one extra minus and so do their centered time differences, leaving the divergences spinors as well. The traces with I and γ0 contribute signature +/− respectively. For any of the three rows, original fixed-field raw or normalized mark M in their domain obeys the cover identity
```
M_1(U^R;t) = M_1(U;−t),   M_2(U^R;t) = −M_2(U;−t).
```
After folding negative t by AP, these are −M_1(U;N−t), +M_2(U;N−t). This controls separated times jointly, not ± parities at the **same** t=N/3. In particular, on an R-invariant remaining integration domain, first moments at t are the integrals of [M_1(t)−M_1(N−t)]/2 and [M_2(t)+M_2(N−t)]/2 respectively (keep signed original weights). At t=N/2 this would kill the first projection, but N/2 is not the original observable or a workaround. Spatial proper rotations and closed center twists already act identically on the six fixed-t rows, giving no sign cancellation.

## A genuine null partner, not an opposite sign partner
At the actual mixed field, R sends electric links q at t=1,12,13 to q^−1 at t=35,24,23. The exact uniform F12 magnetic clover survives. F01^3 remains +4/5 at the probe t0 but vanishes at sink 11,12,13. Thus tau_1=tau_2=0 in the R field and its fixed-field P=D=0; the original has tau_1>5/4 and D<−8. Their actual signed weight is identical and positive on the bracket. This disproves any channelwise equal/opposite parity for tau at fixed t, or pointwise opposite/equal sign determinant pairing by this involution. The true reflected marks, coarse-source identity and raw pair are checked exactly in pair.py (not inferred from changing the probe). In particular form first-moment mean Mbar=(M(U)+M(U^R))/2 before building either determinant:
 
| original bare m | P(Mbar) | D(Mbar) |
|---|---:|---:|
| −1/20155392 | +2.540263486347812e−7 | −4.710400467405615 |
| 0 | 0 | −4.7104 |
| +1/20155392 | −2.540262856178185e−7 | −4.7103995325887675 |

Uniform analytic relation: the constant magnetic contribution to s is the same on both fields, so sbar=−taubar+s^mag and taubar=tau/2. Hence P(Mbar)=P(M)/2 on the entire interval (equality to determinant averaging for P is accidental; D numbers already disprove it). With E=4/5, M=2, paired c1=2(E²+2M²)y0(12), c2=2(2M²−E²)y1(12), tau1bar=E²(y1(13)+y1(11)), tau2bar=−E²(y0(13)+y0(11)), thus Dbar≤−4E²(2M²−E²)(49/100)^2<−9/2 uniformly.

## Haar pairing and what remains
Reflect the 96-copy union A and take A∪R(A); the two supports are actually disjoint. At t=11 a positive electric plaquette along the original designated axis has trace/2=3/5 (t11→t12 pulse), whereas all reflected electric plane plaques at t11 are identity (t11 and t12 reflected links identity). Proper spatial copies and center twists preserve this comparison. The separation is 2/5, much greater than 8δ, so all 192 copies are distinct. The two halves have equal restricted mass at every bare m. Paired local normalized moments differ from the exact pair by eps≤1.620e−10; using baseline |marks|≤9 gives product drift 36eps+2eps²<1e−8. Thus its actual positive-Haar restricted first-moment pair still has D<−9/2 throughout and strict endpoint P beyond ±2.4e−7. A∪R(A) is R-invariant, so the remaining complement genuinely admits the R averaging identity above. It neither supplies the missing N−t mixed responses nor makes them sign-controlled; the fixed-field null-partner example is a direct obstruction to replacing those responses by zero. No assertion about total signed remaining first moments, interacting P or D, or negative-only reflected chart.
 
Replay: `python3 -W error -B pair.py > pair.json`, exact fractions, CPU under one second.
