# Actual stationary Gaussian local quadratic mark: geometric trace decay after its projected support becomes microscopic

Research-only continuation of 9c5c40cf Gaussian Schur/entropy telescope and aa118a actual weighted trace localization. Uses the literal original full-row M_f kernel (original Theorem8.1 pre-L row C_J L^-2 in coarse distance, positive completion (8.33), same active stationary fluctuation). No physical connected or charged marked source is presumed. This controls the number of stages over which a local quadratic mark can have substantial trace mass, not merely its entropy budget.

Fix genuine J, actual neighboring data, positive stiffness and any θ_*<1 before L, with original sufficiently large odd L. Work on a genuine fixed-L,J plateau and same actual normalized flat Gaussian split. Let H_j be the actual projected deterministic support of the initial mark on each native lattice, defined by its parent cells with at most a fixed bounded coordinate enlargement if required. For these parent maps, native radius b_j obeys b_{j-1}≤b_j/L+C0 with C0 fixed independent of L (ordinary root projection; any complete geometry with larger radius must retain its actual C0). Let K_j≥0, K_j≤I be the genuine propagated quadratic operator from9c5, with same true complete row spaces; let m=Tr K_initial and T_j=Tr(e^{c d(·,H_j)}K_j e^{c d(·,H_j)}) for a fixed small positive native rate c chosen before L, below the actual pre-L mixed row rate. The verified weighted trace recurrence aa118a gives T_j≤C_L m on the fixed plateau, with TrK_j≤m.

The stronger local estimate uses the true pre-L row bound of A=M_f. In the original mixed units (fine positions x, coarse y),
     sup_x Σ_y e^{c' d_coarse(x/L,y)} |A_{x,y}| ≤ C_J L^-2,
with actual finite orientation/color/doubled row components and complete paths included (choose c'<the supplied true rate). This is the genuine original curvature prolongation/positive completion row; it is not inferred from global ℓ² contraction. For W_f=e^{c d_fine(x,H_j)}, W_c=e^{c d_coarse(y,H_{j-1})}, use true parent distance as before:
 W_c(y) ≤ C W_f(x)^(1/L) e^{c d_coarse(x/L,y)} .
Consequently the full weighted map has the Hilbert-Schmidt estimate
 || W_f^-1 A W_c ||_HS²
  ≤ C Σ_x e^{-2c(1−1/L) d_fine(x,H_j)}
                     (Σ_y e^{c d_coarse(x/L,y)} |A_{x,y}|)^2
  ≤ C_{J,c} (1+b_j)^4 L^-4.                                     (1)
The final actual site sum counts the exponential enlargement of the true ball containing H_j, bounded by C_c(1+b_j)^4 uniformly for L≥3; finite component multiplicities unchanged. On finite periods use true periodic distances/absolute periodized coefficient rows; if the initial support wraps, its actual covering multiplicity must be retained. No assumed exponentially localized positive square root of K is used.

From exact K'=A* K_eff A, 0≤K_eff≤(1−θ_*)^-1 K, obtain the sharper T recurrence using the FULL weight W_f rather than its fractional power:
 T_{j-1} ≤ (1−θ_*)^-1 Tr[K A W_c² A*]
         ≤ (1−θ_*)^-1 ||W_f^-1 A W_c||² · Tr(W_f K W_f)
         ≤ C_{J,c,θ_*}(1+b_j)^4 L^-4 · T_j.                      (2)
The first operator inequality is by positive trace pairing, the second from the stated conjugated operator norm, bounded by its actual HS norm. This is a decay estimate for the same positive propagated mark, not for a desired separate local source.

As b_j contracts geometrically to ≤b_* for a fixed b_* depending only on C0, after at most C+ceil(log_L(1+b_initial)) steps. Choose the true L sufficiently large at its original preselection so C_{J,c,θ_*}(1+b_*)^4 L^-4<1/2. It remains below1/2 at every subsequent step on this plateau by the actual support recurrence. Thus T_j decreases geometrically once the projected support is fixed microscopic size. Combining with aa118a uniform T_j≤C_L m on the preceding steps gives
         Σ_{j on this plateau} T_j ≤ C_L m [1+log_L(1+b_initial)].
The same bound holds for the total weighted trace correction of the exact tilted covariance by aa118a; its UNWEIGHTED total already has the stronger O(m) entropy loss budget of9c5. The exact shifted mean rows are retained and can use their corresponding weighted HS bound. For different actual L,J plateaus use the literal recurrence with their actual parent C0, rates and pre-L constants; this statement does not silently provide uniform variable-index allowances.

At an initial weak local energy roster of m~β/S² rows, b polynomial β, with the actual S=exp[(loglogβ)^2] delaying scale, even m(1+logβ)=o(β). This is only an illustrative entropy arithmetic budget: a genuine local marked scalar must actually pay its per-stage nonlinear corrections proportional to the marked size rather than a full background volume. The Gaussian algebra has now provided a possible local trace/size quantity that can telescope independently of the enormous backward raw roster. It does not prove any original nonlinear marked source is bounded by T_j, nor a true weak tilt MGF under the actual charged coefficient, actual masks, stationarity of a local tilted trajectory or a physical pressure. No score.
