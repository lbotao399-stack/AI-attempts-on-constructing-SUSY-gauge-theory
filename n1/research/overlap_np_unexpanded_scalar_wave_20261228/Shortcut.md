# Direct unexpanded evaluation of the original finite scalar and wave fit

December 28 research only. This is a separate supplement to the frozen effective singleton/selection algorithm. It reduces the unmarked finite numerical scalar/wave fitting problem without changing the original Common choice book. It does not eliminate the marked short-support program needed for actual singleton columns.

## 1. Exact cancellation of the short gauge subtraction in the full reading

Use the literal Reset overlap_occupied_reset_dec24.md, blob 24c9d1a2838b102f244d857bf10b0a29ab61f043 §§2–3(2)–(6), and increasing Common Step overlap_schedule_step_dec26.md, 6733e4b85872a5f19ef58c725d7b51242c4d2bd8 §3(7)–(8). Denote the regular scalar sum immediately after the wave fit and its two-leg redistribution, but before the short scalar adjustments, by \(E_0\). It is not the whole microscopic vacuum free energy. Its extracted action coefficient at that step is \(\beta_*=\beta_{s+1}+u_{g,s}+u_{f,s}\); use the actual unit classical action \(S_{\rm cl}\), including its original clipping and both classical corrections, and the unchanged loop row.

The first scalar reset removes the constants of the short entries and their clover Hessians, inserts the compensating classical-action terms and changes the extracted scalar coupling by \(-d_{\rm loc}\). Reset §2 keeps the signed indicator differences and the forced clippings, so the **whole** exponent identity is exact. On an identity neighborhood in the output link coordinates, every good indicator is one and every term attached to an output flag vanishes. This is the flat germ used by the actual full gauge reading (4). The full sum of the scalar correction there after the first adjustment therefore satisfies
\[
              E_1 = E_0 - c_{\rm num}-d_{\rm loc}S_{\rm cl}
\]
on that germ, with \(c_{\rm num}\) the extracted numerical constant. This does not assert equality of individual support records; the clover atoms and their difference with the prescribed unit action cancel only in the full sum. It uses the exact old indicator/forced complement signs of Reset §2. The preceding wave redistribution is a two-leg operation with no scalar entry.

The gauge read \(G_q\) in Reset (4) is the per-site Hessian of the entire regular scalar array at the specified sine test, not its short subarray. It is linear and kills \(c_{\rm num}\). With \(\kappa_q=G_q(S_{\rm cl})>0\), use the exact second reset \(d_q=-G_q(E_1)/\kappa_q\). Then
\[
 \boxed{\Delta_s=d_{\rm loc}-d_q
                 =\frac{G_q(E_0)}{\kappa_q}.}
\]
This is an exact equality for the numerical fitted gauge coefficient in the original step. In particular to *evaluate that coefficient alone* one needs only the full pre-reset scalar germ and the known unit response. One need not first evaluate every individual \(d_{\rm loc}\) contribution. Conversely, to continue the original local source algorithm one still needs its actual short zeros, padded supports, and forced terms; the displayed equality does not equate two source registries or allow dropping the original reset in their coefficient norm.

## 2. Recover the full pre-reset scalar and wave readings from the unexpanded ket

The exact earlier primary kinetic-reading note overlap_occupied_readings_dec24.md, a92a78a081cec9d934485e182e62f6b4763a7286 (1)–(2), supplies this method. At held output links U its ket \(\mathcal H_s(U)\) is the actual fine gauge integral of the complete centered characteristic polynomial after all normalized auxiliary likelihoods and repairs and the prescribed wave substitution. Its scalar paired reading against the actual reference \(\Psi_{H_s(U)}\) and its two-leg paired coefficients are obtained from (2). The identity is written at level zero, and applies to every finite prefix ending at s by the very same ordered column substitution (the primary proof is purely finite and does not use the size of level zero). Use AP signs and the actual Common variable ratios, maps and reference projections. Limits 6cb1cb6755310124994ad9b99596bf95b2c66336 §2 explicitly constructs the unexpanded conditional substitution on the entire ket with the actual fixed finite choice laws; the auxiliary projections and stationary rows used in the estimates do not enter that unexpanded substitution. Their prescribed values do enter the read coordinate/reference subtraction.

Write \(p_s(U;z)=\langle\Psi_{H_s(U)},\mathcal H_s(U;z)\rangle\) at a trial output wave \(z\), before the final gauge reset. On the identity output germ, the paired line kills all nonempty excitation monomials, exactly as Trajectory 861e6c03a5bd8857304e336f339076d1115f7b58 (2). The known stationary scalar row \(I_s\), the loop row \(S_{\rm loop,s}\), \(\beta_*\), and the total constant therefore give
\[
     \log p_s(U;z)
          =c_s(z)-\beta_* S_{\rm cl,s}(U)-S_{\rm loop,s}(U)-I_s(U)
                                    +E_{0,\emptyset}(U;z)
\]
when \(z\) is subsequently the fitted wave. The scalar logarithm is the actual regular paired-line branch on this germ, not a logarithm of the massless vacuum Pfaffian at each fine gauge field. At real original fitted data it is nonzero by the primary regular exponential representation. Using the identity of §1, the exact output gauge coefficient is
\[
 \boxed{\displaystyle
 \beta_s^{\rm out}
   =\beta_*-\Delta_s
   =\frac{G_q[-\log p_s-S_{\rm loop,s}-I_s]}
          {G_q(S_{\rm cl,s})}. }
\]
This is precisely the primary terminal normalization formula (2) applied at this one intermediate step, with its own prescribed rows. The sign can also be checked on \(E_0=0\), which gives \(\beta_s^{\rm out}=\beta_*\) as required.

For the wave test before fitting \(z\), use the two-excitation paired coefficients at flat output U=1 divided by \(p_s(1;z)\), exactly Readings (2). The stationary displacement \(C_s(1)=0\), because its two curvature orders have no constant term (Stationary be6db9289afcec35ad04616a858153b785a437dd (1), and Common Stationary history 2aed01970a66f66d323d33ed362d1e66aabe5280 §2). Thus these ratios are the entire two-leg graph coefficients of the regular output exponential at identity: higher excitation degrees and scalar exponential do not enter the normalized two-leg coefficient. All forced coefficients vanish on this output identity germ. Apply the original output band/spin projection \(W^\chi_{q_f}\) of AP Hierarchy §3 and Step (7), including the actual antiperiodic Fourier signs. This gives exactly the trial wave reading \(W^\chi_{q_f}(F_s(z))\) of the verified contraction, not a bare projected Dirac matrix. As expected the stationary scalar subtraction and constant prefactor cancel in this two-leg ratio. The reference frame is the actual original one at the output, and the precise fine-to-coarse phase remains that of Words/Chain.

These formulas compute both kinetic readings from the full finite ket before paired vacuum normalization — not from separately reconstructed local short arrays. The paired scalar \(p_s\) is an *auxiliary* integrated line, not the physical vacuum scalar; its original nonvanishing on the regular flat chart permits these ratios, and one must certify its denominator interval for numerical use. All microscopic rank singularities and zero-mode coefficients are retained by the complete ordered polynomial before the gauge integration. No fine \(p_0(U)\) inversion or global log is introduced.

## 3. Literal trial recursion when the coupling equations are not yet imposed

The original fixed scalar Banach map (Trajectory (4)–(6)) evaluates consecutive trial array updates at the prescribed trial input couplings, keeping the previous output discrepancy as a separate equation. At a trial \(\boldsymbol\beta\), suppose a direct unexpanded calculation of the step from s+1 to s gives output density \(\mathcal H_s^{\rm out}(U)\) with the actual extracted coefficient \(\beta_s^{\rm out}\) as in §2. Reexpressing this same post-reset array with *trial* input \(\beta_s\) for the next step while keeping its correction entries is equivalent, on the full held ket, to the multiplication
\[
     \mathcal H_s^{\rm trial}(U)=
     \exp[-(\beta_s-\beta_s^{\rm out})S_{\rm cl,s}(U)]
                        \,\mathcal H_s^{\rm out}(U).
\]
Indeed the correction exponent, graph, scalar, loop and stationary row are held fixed at that trial step; the extracted action is affine in its coupling with derivative exactly \(S_{\rm cl,s}\) by Reset §2. This is an identity of the full multiplicative factor, including the original clipped price and classical corrections, not just of a gauge Hessian. The subsequent normalized auxiliary likelihood uses the actual trial \(\beta_s\) as its parameter, with the same choice/tag rules. The multiplication is an algorithmic trial mismatch, not a redefinition of the physical microscopic measure: it is identically one when the simultaneous coupling equations hold. If a primary implementation keeps additional declared trial scalar reference factors independent of the action, retain those separately in the entire ket and the paired scalar; do not remove a contribution of the actual stationary rows.

Thus an explicit direct finite unmarked fit algorithm is:

1. Feed one actual original physical bare AP density at the trial \(\beta_N\), zero mass, original collar and occupied ket. Keep the original common normalized auxiliary conditional law, path/repair selectors and stationary graph/scalar/loop/reference rows at each step.
2. For each trial wave z use the exact unexpanded conditional integral to form the held output ket, evaluate its flat two-leg reading via §2, and solve \(z+W^\chi(F_s(z))=z\) by the original 3/16 contraction with residual interval. Freeze that wave once for this trial step.
3. Evaluate the paired scalar germ and its prescribed gauge Hessian in §2, divide by the known positive clover unit response to obtain \(\beta_s^{\rm out}\). Equivalently obtain the actual \(\Delta_s\) directly by §1; no numerical Hessian split into individual short atoms is needed for that number.
4. Before passing to the next trial step apply the exact mismatch factor above and continue with the trial-coupling auxiliary likelihood. Record the whole real wave/coupling history and the \(\Delta_s\).
5. This realizes the same scalar map \(\Phi_\delta\) of the fixed original fit; iterate with its 1/400 residual certificate. At the solution all mismatches vanish. Supply that precise original bare value to the matched Common schedule without refitting a new target.

The same method evaluates Common Step (10) on its own trial terminal domain if needed, with the literal Common output graph, rows, choices and band history. Physical Common continuation instead receives the original matched bare value and directly uses its actual consecutive output fits (no independently chosen terminal target). The statement for trial mismatch assumes the literal primary reset description of replacing the extracted coupling while keeping the post-reset arrays. It is not a claim about changing stationary data or a separately defined trial schedule.

## 4. Numerical feasibility and the remaining role of short support

Readings (1)–(2) give a finite whole-ket formula at any fixed number of steps: substitute the transposed product of actual columns into the complete microscopic source polynomial, remove its joint half form, and integrate the complete actual gauge history with its likelihoods. For trial mismatches multiply additionally by the displayed known factors at the intervening levels. This permits a conceptually direct unexpanded finite integration route for scalar and wave fits, with the previously reviewed all-rank polynomial primitive. It may require the entire exterior ket or determinant/paired-bra evaluations and is far more expensive than a successful implemented cluster expansion. No polynomial complexity or feasible selected-mesh execution is claimed.

The finite numerical primitives still need genuine actual stationary row data, normalized auxiliary kernels/tag draws, held-chart tests, phase and gap/denominator enclosures, derivatives of the scalar pairing on its flat neighborhood, and effective integration of the actual finite branch choices. For \(G_q(\log p)\) one may use \(p''/p-(p'/p)^2\) on a certified nonzero line; this does not require choosing a global complex logarithm numerically. The finite conditional integration may use direct compact/auxiliary error bounds with the actual derivative rules; it is not automatically certified by the previous bare Haar quadrature when the additional held-output maps or selectors have no effective interval evaluator. The scalar-fit reduction means that implementing every connected-tree atom or individual short Hessian is not a mathematical precondition for evaluating the **finite unmarked kinetic numbers**. It does not give those numbers without actual input and subroutines.

In contrast the singleton linear reading \(P_w\) in Columns acts only on the prescribed short regular entries with actual support records; the full unexpanded held ket does not encode that distinction by its Taylor coefficient alone. Therefore the direct unmarked calculation does not by itself evaluate the exact singleton \(\mathcal T_s\) or prove equality to a different raw-source prescription. One must still implement the original marked short/forced coefficient map or prove a support-respecting alternative. The previous selection and physical-source normalization issues also remain. The simplification is confined to the original unmarked finite scalar and wave fit, not a numerical rho/u, an unconditional actual selected implementation or E12 score.


### Evaluating the sine Hessian without differentiating an arbitrary hard branch

At fixed s,d the primary read is the second derivative of the full flat-output regular germ along the exact sine path \(U(v)=\exp(vA_q)\). If the genuine full paired-scalar path \(p(v)=p_s(U(v);z_s)\) has certified third/fourth derivative bounds \(M_3,M_4\) on \([-h,h]\), provided by the actual finite regular directional estimates on the original open flat chart, then direct finite evaluations at \(v=-h,0,h\) suffice:
\[
 \left|p'(0)-\frac{p(h)-p(-h)}{2h}\right|\le M_3 h^2/6,\qquad
 \left|p''(0)-\frac{p(h)-2p(0)+p(-h)}{h^2}\right|\le M_4 h^2/12.
\]
They follow by two-sided Taylor with integral remainder, and apply to complex coefficients componentwise or in norm. Directed numerical errors of p at these three arguments enter with the indicated inverse h powers. Since \(G_q\) is \(n_s^{-4}\) times the second derivative of its scalar argument, the logarithmic piece is computed by \(n_s^{-4}[p''/p-(p'/p)^2]\) and its certified disk division on \(p(0)\ne0\). The stationary row and unit response readings are the prescribed finite derivatives. In particular one can evaluate the actual unexpanded finite conditional integrals only on three small real held-link perturbations plus the flat two-leg coefficients, without assigning a numerical derivative to a branch selector away from the regular germ. A fixed chart derivative bound and the original effective integral enclosures on those arguments are still required; no automatic effective rate follows merely from smoothness or from a Borel transfer norm.

## Independent review (944math, December 28)

Narrow ACCEPT unexpanded unmarked scalar/wave shortcut. Read exact Reset §§2–3: extracted β_*→β_*−d_loc requires full correction subtract d_loc S_cl with forced differences held; flat germ all actual flags off, constants numerical, E1=E0−const−d_loc S_cl in complete scalar sum. d_q=−G(E1)/κ gives Δ=G(E0)/κ, sign confirmed Trajectory(2) −log paired scalar−S_loop−I divided by κ. Actual Readings finite prefix and stationary C_s(1)=0 ⇒ two-leg paired ratio = trial Wχ(F_s(z)), no micro p0 log/inverse. Trajectory(4) explicit trial array updates with prescribed input β and scalar discrepancy retained; full mismatch exp[−(β_s−β_out)S_cl] correct if stationary/reference constants held per actual trial program and next normalized likelihood uses trial β_s; exactly1 only solution. Unexpanded finite scalar/wave evaluation does not retain marked short support registry, no inference to P_w/T_s or alternate source equality; actual derivative/branch/denominator interval evaluator still separate.

Derivative supplement ACCEPT: central two-point p' remainder M3 h²/6; three-point p'' remainder M4 h²/12 via symmetric Taylor (complex norm bound real line), then exact logarithmic Hessian p''/p−(p'/p)² with certified denominator and n_s^-4. Genuine flat chart derivative sup and numerical interval errors still required.
