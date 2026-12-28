# Full retained kernel-coefficient weight and screened raw reconstruction with actual A-dependent loss

Research only. Corrected consequence of accepted actual opposite-line supermultiplicativity 0fd6ccbf…, screened scalar ddd61940…, and #1324 exact Compression/Defect/Gram. This DOES NOT give unweighted full Λ raw inverse defect bound or arbitrary low double projected error globally. The missing A-dependent factor is explicit, not silently dropped. Same actual original history, q=a/β, Probe, no new source or grade.

## 1. Stronger full-h subset bound for kernel coefficient

Full-column BΠ, paired frame B=(H,h), hΠ=0, f=g+τH actual comparison F row, gΠ=0. Keep e a positive microscopic complete line, either chirality (eΠ=0 and partner too). In P_s(e) any nonzero complete output subset necessarily contains ALL H kernel-leading lines, because e,h annihilate kernel and those H rows exhaust the independent needed kernel coordinates. The remaining arbitrary h subset yields true complete complement coefficient after extracting Ω_H. In P_s(f,e) choose, for each H line j, **all H except j and any h subset**, independently of f/e physical root metadata. The compulsory kernel must be filled by f and its partner as the only available two missing coordinates. Its determinant relative to omitted j line equals d_j², where d_j is quaternion norm of τ's coefficient for j, as Defect §2. Importantly all other selected positive slots including e and arbitrary h remain the same complement as in the corresponding term of P_s(e); f's positive part cannot enter since both its coordinates already occupy the two kernel slots. All coefficients nonnegative by original Square. Different j yield distinct output subset choices, and for each j different h subsets also distinct. Repeated actual physical rows which force zero do so for the corresponding companion term, no independent duplicate counting. Thus EXACTLY

           P_s(f,e) ≥ ||τ||² P_s(e)      for EVERY positive e of either sign.          (1)

With no e the same all-h subset argument gives P_s(f)≥||τ||² P_s(∅)=Λ||τ||². Also P_s(g)≤P_s(f), P_s(g,e)≤P_s(f,e) for positive e: in the latter choose all H output (necessary for any nonzero g,e kernel-free coefficient); subtract τH from the f complete pair without changing this word by exterior alternation. In both cases the complete subset signs exact; positivity allows restrict and sum. No claim if e has kernel component (we later restrict e to positive microscopic frame). In particular from original Defect(1) all actual F rows and paired frame invariance,

 [Λ||τ||²]≤ε_N,     q[||τ||² M_pos]≤ε_N,       M_pos=Σ_(all positive micro lines e) P_s(e).                 (2)

This is a sharp strengthening of previous κ-weighted τ terms, because every actual h subset has been retained, not solely zero/one. Deficient BΠ rank: these τ quantities undefined then set weighted ratio zero; single complex f cannot fill deficiency≥2, but paired f can fill it and actual P_s(f,e) remain nonnegative. No removal of such source terms from original normalization.

## 2. Correct reconstruction identity and explicit A factor

Use plus f,g and X=K C^-1 mixed block, A=h_+ X h_-^T. Define the actual strictly positive output factors D_+=(I+A A†)^−1/2, D_-=(I+A† A)^−1/2 and S=h_+X. Normalized one-excitation plus g response vector is v_g=g X h_-^T D_- (as Gram #1324); since f's τ hole component orthogonal on filled H, original exact singleton pairing gives

       P_s(f)=Λ(||τ||²+||v_g||²),                                  (3)

up to one fixed normalized row-coordinate convention (can bound by a fixed constant if using different complete-pair multiplicity). The Gaussian singleton decomposition really has orthogonal hole excitations on filled H and h BCS excitations. For positive microscopic opposite (-) row e, its normalized h-sector vector has metric D_+ on h_+ X e^T, so paired coordinate Parseval gives

       ||D_+ S||HS² = C M_opp^pos/Λ                                (4)

with fixed C (two complex coordinates per line, source sign conventions). Here M_opp^pos is complete opposite microscopic line sum restricted positive subspace, and no kernel holes for those rows. Exact screened bilinear R of ddd619… yields

 gX = gR+gX h_-^T A† (I+AA†)^-1 h_+ X
    = gR+ v_g A† D_+ S.                                            (5)

The last equality uses D_-^-1 A†=A†D_+^-1, genuine singular calculus. **Do not drop A† in the last expression.** Although ||A†D_+||≤1, this bounds the second term by ||v_g||||S||, NOT by ||v_g||||D_+S||. The estimate with the latter would implicitly use ||A†||≤1 and is false in general. Exact correct bound is

 Λ ||gX||²/(1+||A||op²) ≤ 2Λ ||gR||² + C Λ ||v_g||² ||D_+ S||²
                         ≤ 2Λ ||gR||² + C P_s(f) M_opp^pos/Λ.       (6)

Second term paid by actual opposite-line supermultiplicativity (0fd6… (3)), pointwise ≤C Σ_(e opposite positive) P_s(f,e). First paid by ddd619… screened true vacuum component and the same Probe. Thus

      [Λ q||gK||²/(1+||A||op²)] ≤ε_N,                              (7)

and for f=h actual adapted output row (τ=0,g=h), same bound ≤C, using actual P_s(h,e)≤P_s(e) and summing fixed output dimension. Charge unitary does not change row norms. These are genuine full-retained-ket **weighted raw** moments, denominator 1+||A||² not removable by this proof.

Multiply the h-row pointwise version of (6) before integration by ||τ||² for some actual defect f. Both terms on RHS are bounded pointwise by constant times P_s(h,e) summed over opposite positive lines, hence by M_pos (both signs allowed depending on h); this follows from screened bound (3) in ddd619… summed and opposite supermul. Apply (2). Therefore

 [Λ q||τ||²||hK||HS²/(1+||A||op²)]≤ε_N.                            (8)

This is stronger joint Λ/(1+A²) analogue of #1324 κ Defect, also retains exact full Λ||τ||² in (2). It does not give full Λ raw hK moment.

## 3. Actual independent two projected slots with one defect: weighted rapid, polynomial-A restriction

On full-column, for actual f=F chiral, positive projected fE_c has no kernel component, so its singleton ket uses normalized response of fE_c against remaining actual h rows. Normalize by Λ and drop positive Gaussian metric contraction (D_± norm≤1); as ordinary spectral orthogonal Cauchy and f=g+τH yield

  S_f^+ ≡ Σ_(c>0)||𝒲_s(fE_c)||
    ≤ Λ (||gK|| ||h|| + ||τ|| ||H|| ||hK||)
    ≤ Λ √q P_N (||gK||+||τ||||hK||).                                (9)

Actual B row cap from #1324 Defect(1); no numerical g or τ cap. Hence (7),(8)

  [ (S_f^+)²/(Λ(1+||A||²)) ]≤ε_N.                                 (10)

For another actual row v=B or T with pure SAME chirality, Signed(3) gives S_v^+≤||v||E, and Retained/Signed(2) exact E²=2Λ M, so [(S_v^+)²/Λ]≤P_N q[M]≤P_N. Gram #1324 (1),(2) gives pointwise for arbitrary independently selected positive heights

 Σ_(c,d>0)||𝒲_s(fE_c,vE_d)|| ≤ S_f^+ S_v^+/Λ .

Cauchy in original dµ/Z combining (10) and S_v bound proves **rapid error with weight (1+||A||²)^−1/2**, or rapid unweighted on any actual event ||A||≤fixed polynomial in x. This is valid at arbitrary remaining unprojected retained spectator degree. Deficient BΠ: two positive projected rows cannot fill missing kernel, hence zero, no ratio used. Positive-height only here; mixed zero requires exact original kernel case separately. No arbitrary independent pair options (these are two whole external row masks).

## 4. Why the weight cannot be discarded from present suppliers

Explicit finite Gaussian example illustrates lost A factor: one paired plus/minus output block with A=λ times identity (λ≫1), input f proportional to a selected actual h_+ line by δ. Then v_g≈δ normalized, actual raw fX can be δ λ times a fixed coordinate inverse scale, while screened fR is divided by 1+λ². Actual opposite complete-pair moment P_s(f,e) can be ≤δ² P_s(e) by row duplication and selecting the corresponding output subset; P_s(e) only controls normalized response ∥hX∥²/(1+λ²). Thus no bound on raw Λ||fX||² solely from these screened/singleton positives with constant independent λ. This is a finite algebra illustration, not a claim about actual distribution of λ on physical trajectory. Even with actual positive source λ mass bounds, need genuine source-weighted high-A occupancy/tail or a cancellation-preserving spectral alignment. The known #1324 [κ U²] bound and [Λ] bound do NOT imply Λ-weighted moments of A: large occupied pairs can make Λ/κ large while κ small. Splitting by A rank/occupations may be fruitful but no actual original high-A moment proved here. Thus corrected (7),(8),(10) are the partial result; no global unweighted double-F comparison, no T,T critical bound, higher independent masks, or U09/U07 score.
