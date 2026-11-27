# Canonical color-singlet charge on the true physical transfer, with exact contact obstruction
Pinned original Wilson–Majorana canonical source maps and Fock density: aac65b7e7e20d09d761487254c62fb962c06301c canonical source compatibility Eq3–4, signed_mass_transfer_boundary Eq1–5, PR105 b4a66ceb81c213c5c6a01308e2c49afa52611745 current_review.md. Same original space/AP transfer and source normalizations. No sampling/GPU/Git. This tests a genuine central color-singlet canonical number charge (N_F), not an asserted implementation of the original Euclidean axial generator.

## An actual charge and the exact physical breaking matrix element
Let N_F=Σ c†c on the full physical Fock space. It is even, gauge-invariant, commutes with Gauss projection and with the original pure gauge K and v. Write P=−cᵀA_can c/2, L=e^P, H_B=det B Γ(B^-1), F=L H_B L†. Since [N_F,P]=−2P, the annihilation bilinears in P commute with it, and H_B preserves degree, exact canonical CAR gives
```
[N_F,F] = −2 P F + 2 F P†,
[N_F,T] = K^(1/2) v [N_F,F] K^(1/2).
```
This is not negligible by color singlet symmetry. On the physical filled Fock state Ω_top (gauge-constant, top determinant of adjoint det=1) H_B Ω_top=Ω_top and L†Ω_top=Ω_top. Hence the two-hole part of [N_F,F]Ω_top is exactly −2 PΩ_top, with no spectator-number approximation. For N≥4, all directed spatial hops entering A_can are separate in spatial matrix support. In each direction the two adjoint shifts give Frobenius square 2·3V_s, the two-spin epsilon sigma factor has Frobenius square 2, and the prefactor i/2 has squared magnitude 1/4. Thus ||A_can||_F²=9V_s and ||PΩ_top||²=Σ_(i<j)|A_ij|²=9V_s/2 for every U. At N36 these exact values are 419904 and 209952, respectively. Angular content has precisely one adjoint group matrix (l=2) per term, other spatial bonds singlet. The Gauss-covariant contraction makes the full two-hole vector physical, even though individual canonical components carry color.

Let b=3V_s spatial bonds and λ_l denote genuine positive one-link kinetic multipliers. Then Ω_top is K-eigen with λ0^b, and PΩ_top with λ2 λ0^(b−1). On the complete original physical T (integrated gauge convolution, original spatial Wilson v and full Fock):
```
< PΩ_top, [N_F,T] Ω_top >
= −2 λ0^(b/2) [λ2 λ0^(b−1)]^(1/2) (9V_s/2) ∫ v(U) dU < 0 .
```
This exact sign follows from positivity of v, not from an extrapolation of a frozen gauge field. In particular [N_F,T²] is nonzero too because T is the positive square root of T² and bounded N_F would otherwise commute by functional calculus. Both [T²,N_F] and any direct even color-singlet charge commutator remain even (T preserves fermion parity); they cannot be equated directly with the odd χ strips.

## Exact strip contact when attempting an odd product charge
Use one original canonical magnetic-clover creation row a(U), a color-singlet from same-site F^a times creation row. Its original coherent source order gives the one-step marked operator (T_a=K^{1/2} v F a K^{1/2}), not (T a) after prematurely pulling a(U) through the gauge convolutions. Complete to two steps with an ordinary T on its chosen right as (W=T_a T) (left padding has corresponding product order). The exact sought CAR contact is
```
[N_F,W] = W + (K^(1/2) v [N_F,F] a K^(1/2)) T + T_a [N_F,T].
```
For the original annihilation component W appears with minus sign; full χ retains both canonical spin pieces. In particular the separately retained term W is a source contact, not a derivative of the gauge weight. For any tried odd product Q=N_F a at a slice, [T²,Q]=[T²,N_F]a+N_F[T²,a]; this endpoint identity does not remove the independently fixed central contact. The common factor converting physical source rows is fixed, never adjusted to create a gap. An actual recovery of W from another odd Q could only follow from physical transfer spectral support and an explicit remainder; none is proved by this identity.

## True fixed-gauge magnetic path blocks a pointwise extraction
For any spatial period divisible by 4, take authentic periodic links U2(x1)=r^x1, r=−iσ3, others identity, same static spatial U at all three times and U0=I. The four 12 clover leaves have F12^3=2 at each site; F01=0 so electric χ is absent on that path. Neutral color/spatial constant p=0 mode has B=b_m I_2, b_m=1+m, A_can=0, no mixing with spectator modes. Full canonical F factors this mode from spectators. Removing the common positive spectator/kinetic scalar(s) for comparison, the neutral Fock factor on occupations empty/up/down/full is diag(b_m²,b_m,b_m,1). This is a fixed-path **Fock restriction**, not the spectrum of the original kinetic convolution T.

The canonical creation spin row of the original spatially summed χ contains a neutral normalized zero-momentum source of amplitude 2 sqrt(V_s)=432 at N36. The double strip contact (one genuine a at center) on the vacuum→created neutral transition is 432 b_m³ in these units. Any frozen-path candidate [T_fr²,Q] has corresponding matrix element (b_m²−b_m⁴) Q_10. At m=0 the gap is exactly zero while the contact is exactly 432, so for any bounded or unbounded candidate defined on both states the commutator cannot recover this matrix element. On the two diagnostic nearby masses m=±1/20155392, matching only that entry would require |Q_10|≈4.35356e9 in frozen units; not a uniformly small substitute. This is an actual field obstruction to **pointwise/canonical proof by division by transition separation**, and further physical gauge averaging can change spectra. It is expressly not a proof of global source degeneration for interacting T or a computed complement Ward sign.

Exact arithmetic checker validates the native clover/adjoint sparse row and Frobenius count on an actual periodic N4 representative of the same magnetic pattern, then the N36 color-neutral factor without allocating the entire Fock space. Source port labels retained. Quantum Ward P/D still require actual original χ-column, axial contacts and/or explicit verified odd transfer commutator + small residual on the same law. No physical β0 or signed overlap budget activated.

Replay `python3 -W error -B check.py > charge.json` (~0.04s Mac), with pinned source documentation. No production, samples, GPU or Git.
