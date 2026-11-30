# Uniform true same-V conditional small-field exit on a small held collar

Independent continuation of `replica_switch_rough_path_draft.md` §2 and `clean_box_harmonic_transport_draft.md`; original October/ W5 pins therein. Fixed actual L,J,p>0, cutoffs, admitted bare m, compatible local injective boxes. Uses exact original rooted-H cell quotient and actual positive Pf body. No new interpolation regulator or chart masks. This is a true conditional bound for fixed arbitrary compact far exterior, with explicit GOOD local exterior and target collar required. It is not dense arbitrary-V mixing or a multiscale traversal theorem.

## 1. Complete local terms versus held-only witnesses

Let A be fixed finite subset of whole coarse primitive blocks, v=|A|, all residual fine link Haar variables and original seeds and independent H rotations as in exact rooted quotient. Let T_A include EVERY original Wilson and weighted noise term whose complete possible primitive support intersects A. These have finite fixed read radius (all possible predictor branches, tag and seed reads); T_A count with weights bounded by C_t v. Terms with complete supports outside A are independent of active x, so their exact factors cancel from actual conditional denominator. Define H_A^y(x) as sum of the nonnegative original scalar energy terms in T_A. The positive conditional density is exactly exp(−βH_A^y(x)) f_m(x,y) against interior product base; all deterministic original noise factors cancel only here.

Take a fixed padded region A^pad sufficiently large to contain both cell-root trees of all active residual edges, every witness fine-face box K_e and complete predictor/noise/seed read of its witnesses, plus complete local target alignment boxes for T_A and these witnesses. All enlargements fixed L,J geometry. Assume every actual coarse face in this pad has chord≤s_o, and each held residual link in this pad outside A has chord to deterministic coarse lift Z#(V)≤s_o. Far exterior and all seeds arbitrary. Local lex square swaps of actual target V yield a local pure-gauge comparator with each target link within C_lex s_o on the relevant fixed boxes; use cell-constant gauge to reduce it to identity (no global gauge assumption). Then any fine residual held link near lift differs from corresponding pure-gauge fine comparator by O(s_o). If a witness's complete support lies wholly outside A, all its reads are held near this comparator; its actual fine face chord≤4 times discrepancy, or actual target/predictor mismatch chord≤(2C times discrepancy)+C_lex s_o by the literal near-flat branch comparison dense_rough_marginal §6 uniformly all tags. Hence there is a fixed C_o with every such **held-only** witness chord≤C_o s_o for small s_o. This step is essential: a large held-only constant energy cannot be used to prove a conditional exit on A.

For each active e, use replica_switch (2): if every fine/noise witness in its complete Γ_e has chord≤s then chord(Z_e,Z#_e)≤C_w s for small s≤s_w. Define residual chord exit event E_A(t)={some active e: chord(Z_e,Z#_e)>t}, t>0 sufficiently small. Take witness cutoff s=t/(2C_w)≤s_w. Exit forces at least one witness chord>s. If
    C_o s_o ≤ t/(2C_w),                                  (1)
this witness cannot be held-only, so its scalar term belongs to T_A and contributes at least
    H_A^y(x) ≥ e_t := c_* t²,
    c_* = min(1,p)/(8 C_w²)>0.                            (2)
Price=chord²/2; positivity of all other T_A terms suffices. No outside energy or boundary count charged a second time. This is deterministic for EVERY seed/tag selected by actual probability law; it uses witness reconstruction only, not analytic derivative of a hard guard.

## 2. Actual same-V denominator lower trial and conditional upper tail

Restrict every active residual link to chord ε around its actual deterministic coarse lift Z#. Tree links I; seeds/H unrestricted. All T_A complete local scalar reads (including held near lift) then lie within O(s_o+ε) of the local pure-gauge target comparator. By the same quantitative literal original branch argument, every actual fine plaquette chord and target/predictor mismatch in T_A ≤C'(s_o+ε) whenever s_o+ε small enough. Hence uniformly all seeds,
    H_A^y(x) ≤ K v (s_o+ε)²                              (3)
on this trial, with fixed K from C_t and actual patched comparison. No assumption trial is a true minimizer, and all actual boundary-crossing terms included once in T_A.

On the fixed held exterior, varying all active residual links changes log f by at most one-link bound 10r_L/γ from dense_rough_raw_dobrushin §2, times at most 4L⁴v links. Thus f_max/f_min ≤exp(C_f v), C_f=40L⁴ r_L/γ, for the actual positive body as interior varies, uniform volume and exterior. Interior trial has probability Haar at least b_ε^(4L⁴v) with b_ε≥ε³/(12π) at ε≤1; centers arbitrary compact lift values by Haar bi-invariance. Exact primitive seeds have mass one and no likelihood division. Comparing exit numerator by (2), denominator by (3) and trial measure gives the true same-V conditional
    ν_V(E_A(t)|outside=y)
      ≤ exp[−β c_*t² + β K v(s_o+ε)²
                        + C_f v+4L⁴ v log(12π/ε³)].        (4)
All original scalar conditional normalization kept and no global rarity used. The same bound applies for an exit outside a fixed product log cube |a_e^j|≤a0: choose chord t<2 sin(a0/2) so chord≤t implies log angle<a0 and all components in cube, hence cube-exit⊂E_A(t). Exponential log coordinate injectivity here only needed near identity lift, not all compact fields.

## 3. Nested moving thresholds and actual clean-block error

Choose arbitrary small t (may run at stage) and fixed block A. Take
    δ_A = min(1/2,1/(2 C_w C_o), sqrt(c_*/(16 K v))).
Require held collar and local coarse faces s_o≤δ_A t. Choose ε=β^−1/2. For sufficiently large β with ε≤δ_A t and local comparator smallness holds, condition (1) is paid and βK v(s_o+ε)²≤β c_*t²/4. If in addition
    C_f v+4L⁴ v[log(12π)+(3/2)logβ]≤β c_* t²/4,
then (4) yields
    ν_V(E_A(t)|outside=y) ≤ exp(−β c_* t²/2).             (5)
For fixed geometry and fixed v, this holds in actual late band at t=a temp(x)>0, a fixed constant, because β temp(x)²/logβ→∞ (earlier marginal theorem). Also holds for fixed sufficiently small t. Thus at the actual moving threshold there is uniform clean conditional exit suppression given a STRICTER local collar/target threshold δ_A t, including arbitrary far rough field. It does not require V globally all-good. Fixed p>0 essential in c_*, and no parameter-uniform step beyond explicit receipt above. For growing A, δ_A and all explicit entropy/energy inequalities must be rechecked, not inferred.

For two such good held exteriors, the exact unrestricted conditional differs from its normalized small product chart by TV ≤the exit probability; combine with the simultaneous clean transport coupling of clean_block_wasserstein using its fixed small log cube (or a product log cube whose chord containment meets the above fixed smallness). In particular fixed cube comparison error is exp(−cβ) at moving held threshold, and one may similarly pay a suitably chosen moving cube exit exp(−c βtemp²). This supplies a **conditional** rare clean-block error rather than the prior averaged tower alone. It is not yet a product path estimate: the held collar was required to be cleaner by a fixed δ_A, and resampling only ensures the interior at the larger t threshold. Iterating with same threshold without an additional center contraction/state-dependent exploration proof would invalidate (1)/(3). No claim of full C15 or arbitrary rough-V normalized log.

## 4. Finite checks

`CleanConditionalExit.lean` four declarations witness_price, trial_reserve, normalize_tail, exit_exponent compile exit 0 under Lean 4.36.0/Mathlib v4.36.0, standard axioms only. `verify_clean_conditional_exit.py` PASS 1,000 exact rational witness lower-price, nested trial quarter, positive conditional denominator and exponent reserve cases. Actual complete held-only support exclusion, local pure gauge comparator, Haar/Pf conditional integrals and moving-threshold asymptotic are source-pinned written analysis, not fully formalized by these scalar reductions. Independent review requested.

## Independent AI review
Fresh_scope_audit independently checked complete active-term reads, held-only local witness bound, actual near-lift trial and sole physical conditional denominator, Pf and Haar cost, nested thresholds and moving-temperature entropy. Take nonempty A (v>0); empty A is trivial. Four Lean declarations independently compile exit 0 standard axioms only; exact 1000 controls PASS. No same-threshold arbitrary-distance exploration estimate is established.
