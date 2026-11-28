# Complete independent exposed fifth SU2: retained denominator and three marked modes

Original regulator N6, beta8, mathematical m=−1/5184, AP odd screw, same two centred exterior defects. Actual exposed link h=U0(t=0,x=e1) is the other temporal side of the shared original q/s/w Wilson plaquette. No Git, queues, GPU or chains. The full five-link *marked* integral remains unknown; the statements below separate exact completed sub-integrals.

## Native shared face and full h denominator

The original oriented plaquette word is w s h⁻¹ q⁻¹, verified on all 7776 genuine forward/backward plaquette words with exact rational noncommuting unit quaternions. For the actual reference exterior
`W=45−3q0−5s0−4r0−5w0−3h0−Re(w s h⁻¹ q⁻¹)`.
The conditional real field seen by independently Haar h is H=3e0+q⁻¹ w s in R^4, tilt κ=8|H| in [16,32]. This is the unaltered physical shared face, not independently tilted h or an h=I approximation. The other links r and h are conditionally independent in the **bare** Wilson law given q,s,w; their full actual Pf/cofactor is always retained.

Each of the five varied actual edges has an untouched length-3 detour via +e2, exact congestion ≤2, no temporal seam in these detours. Therefore free W≤7 retained W as forms; original AP screw free gap >1/8 gives actual Re D>1/57 over all five entire SU2 spaces. The full native Pf has its fixed positive orientation across that complete physical fibre. The exposed extra projected temporal update adds exactly rank12: directed 60-port true colour-scalar Gram yields ||K||2<.234030, trace-log Neumann parameter <.468060. Using the native heat-character convolution on q,s,w,h (I-ratios of true bare scalar tilts) and actual r32, integrate exact unmarked bare heat =1048.0093090002572 displayed. True full five-link unmarked denominator ∈[836.1598055450,1122.4137706243] relative to common physical prefactor e^-360 Pf0 Z24(q) Z40(s) Z32(r) Z40(w) Z24(h). This is a rigorous full independently varying h SU2 denominator, not a h-centre estimate. It does not fix the sign of the full marked numerator.

## Exactly three needed contracted marked modes, with real observations

The physical temporal h is absent from the spatial source clovers. At fixed q,s,r,w its raw Pf/cofactor is centre-even and degree≤4 on S³ (native single-link adjoint exterior-power bound). It may have 35 uncontracted real harmonics in degrees n=0,2,4. Integrating first r32 exactly, then h about its actual axis Ĥ, requires only the three zonal contractions P_0(Ĥ), P_2(Ĥ), P_4(Ĥ). Conditional h azimuth average is a linear combination c0 U0(x)+c2 U2(x)+c4 U4(x) at x=h·Ĥ; P_n(Ĥ)=(n+1)c_n. Three real polar magnitudes x=0,1/2,1 give an exactly invertible 3×3 map, e.g. c4=(p(1)−4p(1/2)+3p(0))/12. Equatorial icosahedral angular average needs six antipodal representatives, x=1/2 needs 12, and polar x=1 one native orientation. Hence only 19 directed settings (not 35 interpolation coefficients) for each q,s,w conditional h contraction, with 36 r reads each. The tilted scalar moments are exactly outward Taylor/Haar, not numerical samples. If using representation Bessel moments, E U_n=(n+1) I_{n+1}(κ)/I_1(κ); independent three-mode reproduction intersects the exact direct radial quadrature in each measured case.

Full h and r marked checked at five actual pinned q,s,w bank triples. Four normalized conditional signs are strictly positive, one strictly negative. Representative positive idx0 (w0=3/5,c+): [1.91036365,1.91036750]e−8; actual negative idx7 (w0=3/5,c−): [−5.902422,−5.902380]e−9. Every actual tilt κ and r/h marked/unmarked enclosure is saved. All three signed modes are nonzero on the measured triples, and their signs/cancellations are recorded. The negative sign persists in a genuine q/s/w product of chord-2^-45 balls, with r and h still independently *full* SU2: normalized [−8.38122,−3.42358]e−9. The idx0 positive signs analogously persist for q/s/w chords 2^-44, normalized [1.41460,2.40613]e−8. These neighbourhoods use actual physical density and clover variation; tiny widths apply only to outer q,s,w, never to independent h/r. No common sign at all active triples follows.

For the still missing full q/s/w conditional integral, the unknowns can be taken as the three homogeneous contractions Q_n(q,s,w)=P_n(q,s,w;H), n=0,2,4. Indeed integrating *unnormalized* h tilt gives
`∫ exp(8 H·h) P_n(h) dμ_h = 4^n Q_n(H) Σ_j (16|H|²)^j/[j!(n+1+j)!]`.
Here |H|²=10+6Re(q⁻¹ w s) and full h orientation is no longer a singular fitted phase. The positive Bessel series has exact rational geometric tail using term ratio ≤256/[(j+1)(n+j+2)]. This reduces the next outer integration to three marked polynomial contractions and a scalar kernel expansion, but the old 710 at h=I does not give those rotated contractions. There are finitely many actual local observations here, not a rigorous quadrature of unknown q/s/w surfaces. Neither sign of full five-link marked G4 follows.

## Exact centre-orbit cross-check, distinct from full h SU2

Six actual temporal neighbours of w on this t0 slice have no plaquette containing two of them. For **arbitrary SO3 orientations** of those spectators, Pf and literal mark are independent of the Z2 lifts (temporal only), and the lifted Wilson average is exactly the product of six cosh factors of actual signed real staples. This is an exact Haar disintegration dμ_SU2=(1/2)Σ_lifts dμ_SO3; it does not replace the unintegrated SO3 sectors. At their physical representative centre configuration, true irrelevant Wilson sums are (3,5,5,5,5,5) and one shared active face each. The complete 64 independent lift sum has all flipped weights jointly ≤1.266417e−14 relative to the old density and therefore strictly positive original normalized G4 [2.18250877,7.85242326]e−9 on that centre quotient point. At the specific h=−I opposite centre, full active q/s/r/w native sum from all 710 changes shared kernel to exp(−8u_face), plus unrelated scalar e^-48; exact direct row result [−1.68243,3.72732]e−12 in bare reference units, sign unresolved. No centre result is used to infer sign over continuous h.

## Exact replay

Sibling native/legacy inputs and saved original proof/cold pins remain unchanged. Use OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1:
```sh
python -B -W error fifth-exact-word.py ../e07_screw_lowN_true_shared_face/native.py ../legacy
python -B -W error fifth-full-den.py ../e07_screw_lowN_true_shared_face/native.py ../legacy
python -B -W error fifth-full-mark-triples.py ../e07_screw_lowN_true_shared_face/native.py ../legacy
python -B -W error fifth-zonal-modes.py
python -B -W error fifth-triple-box.py
python -B -W error six-center-geometry.py ../e07_screw_lowN_true_shared_face/native.py ../legacy
python -B -W error six-center-orbit.py
python -B -W error fifth-minus-integrate.py
```
The last command is exact same 710 saved-row integration with parity-shifted shared kernel, no new factors. Ordinary inspection can start from retained native directional records. Only the full marked case at five real triples is completed; global native sign not decided.
