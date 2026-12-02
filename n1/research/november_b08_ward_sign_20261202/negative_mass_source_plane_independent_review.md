# Independent mathematical review: complete source-plane coercivity

Task cliff40-16, original Wilson–Majorana B08.3, Issue #150. Human operator: 李博滔. Reviewer: ChatGPT GPT-6 Astra Pro, `/root/acceptance_audit`, distinct from the source-plane author `/root/ward_mass` and the quantitative physical Gram-floor contributor `/root`. The native input is PR #292 at `9a2f1dde337c2d8b9cfd75f07f4e14abcaa338ad`.

**Verdict: accepted within the stated source-plane scope.** The proof supplies the complete complex electric/magnetic source-plane bounds, both closed inverse-transfer forms, the explicit original-normalization thermal Gram floor, and the stated positive-form moment estimates throughout `-3/4<=m<=1/2592`, `beta>=1`, and every original `N>=36` divisible by three. It does not establish the negative Ward sign or a tuned trajectory.

## Reviewed bytes

| File | SHA-256 |
| --- | --- |
| negative_mass_source_plane_coercivity.md | `73bd160ff6cbde07ca7561f9e8b87f20bdcd1562a4aa72e9f2838c39b721cb78` |
| verify_negative_mass_source_plane_coercivity.py | `8271e1cfa5308cd0b245b9fac51370eceeab2328751c04f0f1bf1fe56ee902d2` |
| negative_mass_source_plane_sources.json | `25e190a593f237c8eb41541b38729905b5a5c6aadd47ebd9ac333d344caa8d44` |
| negative_mass_source_plane_receipt.json | `3b3c4c424e5cb51a0845fac0698a984a2973b5a5f5934ce787df96409635a68b` |

I independently checked the byte lengths, SHA-256 hashes and Git-blob hashes of all seven source files. I also refetched the substantive short-time, negative-mass and bilinear/score donors at their immutable commits and matched their advertised blobs to the cached bytes. Their respective Git blobs are `4512df67272327851a26cf643faaedea4158a4e0`, `d2f5ae701d9a543cf0525137374889a0ba318a21` and `3ed2f6fe864bbe0926cdd6a2c53373b87c7237e7`.

## Mathematical audit

The enlarged mass interval is justified directly. The original matrix obeys `I/4<=B_m<(8I)`. Counting all unoccupied eigenvalues in the complete density and retaining both pairing factors gives `exp(-30N^3)I<=F_m^can<=exp(36N^3)I`. The complete one-bond relative derivative costs `6/(1+m)<=24`; the two incident derivatives cost at most 48. I checked the underlying local Haar proof: its mass dependence is precisely this positive-matrix bound and the path factor `6pi/(1+m)`. No separate negative-mass-only hypothesis prevents the stated interval extension.

The filled-state calculation retains the full canonical density and all higher-hole terms. Its exact one-hole coefficient is the original coherent coefficient, and the derivative of that coefficient vanishes because the corresponding full-density matrix element is exactly one. The auxiliary vectors are physical test vectors for the unchanged complete operator. The electric coefficient in equation (10) contains both the Wilson force and twice the differentiated smoothed scalar. Their combined weighted squared norm is exactly equation (12), including its factor `8/beta^2`. The full-spinor electric/magnetic cross inner product vanishes only after Haar integration by parts and the literal transverse support of every clover leaf. It is not set to zero pointwise. Consequently the diagonal weighted test bound applies to arbitrary constant complex coefficient pairs.

I independently checked the separate coherent adjoints in the native gamma frame. The electric coefficient has the additional minus from Haar skew adjunction; the magnetic coefficient does not. Both then obey the same original unitary row-adjoint relation. Complex conjugation of the two source coefficients therefore proves the right inverse-form bound with the same budget, without assuming that a complex source equals its own adjoint.

The positive-gradient identity (14) follows by the full product rule and the exact commutation of each original derivative with the positive Wilson convolution. Its second inner product is nonnegative and is retained. The exceptional outgoing bond contributes four terms `-sin(1/(16sqrt(beta)))/2`, while the incoming bond has zero force at the center. The eight complete differentiated plaquettes have total perturbation at most sixteen radii. Thus the force lower bound, both complete Haar-cap measures and the Cauchy denominator `36beta^2N^3` are valid. Their exact combination is

\[
 \frac{2^{-23}}{9N^3}
 e^{-2N^3}2^{-432N^3}\beta^{-18N^3-2},
\]

which dominates the stated electric overlap `exp(-462N^3) beta^(-20N^3)`.

The inverse smoothing argument treats the force polynomial and the differentiated convolution separately. Each differentiated plaquette uses four distinct links and its original generator of norm one half; the second term is exactly `K^(1/2)D_i^j v^(1/2)` after the inverse half convolution. This gives the complete electric inverse-test budget `2^46N^6`, and the combined plane budget `2^50N^6`. Both outer density factors and both original convolutions survive the subsequent matrix element. The two Cauchy inequalities therefore give the fourth power of the positive overlap, with the exact lower bound

\[
 2^{-124}N^{-18}e^{-2160N^3}\beta^{-80N^3}
 \ge e^{-2400N^3}\beta^{-80N^3}.
\]

The left inverse-transfer identity is a closed-factorization statement using the unitary polar factor of the complete injective transfer construction. No bounded inverse of the physical transfer is assumed. The absolute kernel bounds apply separately to the electric and magnetic coefficients, so they remain valid for every unit complex pair.

The thermal argument also retains ordered spectral weights. Exponential tilting decreases the mean of its own combined exponent; it does not require interchange symmetry of the two spectral indices. The exact arc-length factor is `(N-4)/(N/3-2)<=16/5`. The physical Gram floor additionally keeps the full partition function: the entire kernel gives `Tr_phys T^2<=exp(86N^3)`, and dividing by `Z_N` leaves the factor `||T||_kin^(-2)>=exp(-80N^3)`. Thus equation (27b), including the constant `2566=2400+86+80`, is correct and implies

\[
 \langle\Phi,\Phi\rangle_t
 \ge e^{-2640N^4}\beta^{-80N^4}(|v_1|^2+|v_2|^2).
\]

The positive-form applications use the same complete source and the same polar transformation at their specified cuts. Both component currents transform by the same spinor law under proper spatial rotations, justifying division by all `3N^3` bonds or plaquettes for every complex combination. The two potential coefficients are exactly `16935/2` and `521/2`; the fundamental auxiliary index retains its factor two. Polarization supplies the mixed forms in the actual source-plane Gram. It does not change their normalization to the full-current norm alone.

## Independent execution

I inspected the verifier and ran

```sh
python3 -I -B verify_negative_mass_source_plane_coercivity.py --source-cache /workspace/scratch/5efe8a5d4b15/source-cache
```

from the packet directory. It completed with exit code zero and **702 exact assertions**, agreeing with the frozen receipt and artifact hashes. The six groups contain 8 source-integrity assertions, 50 full-spinor/adjoint assertions, 245 complete canonical-density/source assertions, 96 clover/force assertions, 63 gradient/budget assertions and 240 outer-factor/spectral assertions. The six-mode canonical fixture retains all 64 Fock states, nonzero pairing and a noncommuting one-particle variation. The geometry fixtures enumerate 2,835 spatial plaquettes and all 24 specified clover leaves. The six complex coefficient pairs and asymmetric ordered spectral fixtures check that no real-source or exchange-symmetry assumption enters the interpolation. These exact finite checks support the analytic proof; they are not an evaluation of an interacting physical Ward integral.

## Novelty and acceptance boundary

The native donor controlled the complete sum of the electric and magnetic current. The new positive electric test and its mixed cancellation supply quantitative control for the entire complex source plane, including the pure electric source. The additional floor is in the original physical `Z_N` normalization. I checked the new PR #268 files through `e458b887c3448ceed6cc2cb2b6fcbfbbff181cb9`; its point-split cubic reduction and one-history moment criteria do not already supply this source-plane theorem.

The primary November `Calibration.lean` declarations require the actual marked density and its same-run unmarked density, with the original transported-calibration condition. The note correctly treats these declarations as scope requirements and does not claim to prove that calibration or import a different fermion theorem.

The exponentially cutoff-dependent Gram floor gives no cutoff-independent condition number. The additional differentiated-density columns, ordered Haar derivatives, cubic residual terms and transported curvature differences still require their own exact marked comparisons. All terms internal to the complete electric current remain present in the proved operator. Both independently integrated histories in the original Ward products remain unchanged. The negative endpoint inequality, original determinant guard and compatible mass selection are not proved; B08.3.3 and the critical-trajectory criteria are not closed. No rubric, ledger, score or frozen donor file is changed by this review.
