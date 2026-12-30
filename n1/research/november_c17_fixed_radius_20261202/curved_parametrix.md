# Fixed-radius curved Schur transfer by a covariant inverse parametrix

**Scope.** Pointwise on every real curved link field in an explicit plaquette and incoming-kernel tube; not a gauge-integrated one-step theorem. The fast operator, averaging and contact are those of ratio three in #157. No global choice of a nearby flat gauge field is assumed. Uniform over volumes, toron sectors in the tube, mass/wave inputs in the cap below, and earlier RG depth when the same input norm is supplied. No scoring claim and no Lean build.

## 1. Gauge-covariant block lift

Use block roots 3X and subcells d in {-1,0,1}^4. Transport each fine spinor to its own block root by a fixed fine shortest path (the unitary change J). Let V_U be the coarse connection made of straight three-link fine paths. Use the full antiperiodic temporal lift, or work on the cover then periodize with its signs. Write delta=sup_fine_plaquette ||Ad(U_p)-I||. A coarse elementary square has error <=9 delta by tiling it into nine fine squares and telescoping in unitary norms. For a translation-invariant block matrix symbol A (spin/subcell indices), let L(A) carry each coefficient K_A(r) with the symmetric average of coarse shortest transports along r, retaining winding terms. For s>=0 and j=0,1,2 set

    M_j(A;s) = sum_r |r|_1^j exp(s |r|_1)||K_A(r)||,   |0|^0=1.

Use the maximum of exponential row and column sums for operator kernels in block coordinates. Then ||L(A)||_s<=M_0(A;s), L(A*)=L(A)*, and

    ||L(A)L(B)-L(AB)||_s <= 36 delta M_2(A;s) M_2(B;s).       (A)

Indeed, a path for r then one for t can be changed into any shortest path for the identical cover displacement r+t by canonical sorting into axis runs and deleting immediate backtracks. Sorting both signed words costs <=(|r|+|t|)^2 adjacent orthogonal swaps, and a swap is one coarse plaquette. If r or t vanishes the defect is exactly zero; otherwise (|r|+|t|)^2<=4|r|^2|t|^2. Average these bounds and sum the convolution using exp(s|r+t|)<=exp(s|r|)exp(s|t|). Reversal is a bijection of shortest paths. Seam signs agree on contractible plaquettes and no winding amplitude is dropped; projection from the cover can only decrease the row/column bound.

## 2. Actual compact fast-matrix error, without global flat gauge

Let D0 be the fine translation-invariant reference kernel, D_ref(U) its usual symmetric fine path lift [#177, (13)], and D_in(U) the actual incoming bilinear. Compact fast matrices are F=J[D_in(U)+Q_3(U)^TQ_3(U)]J^-1 and flat F0=D0+P^*P in folded block coordinates, where P=Q_3(1) is the constant onsite averaging row, and in the root frame write Q=Q_3(U)J^-1. Put epsilon=||J(D_in(U)-D_ref(U))J^-1||_s. Set

    C_D = 81 exp(8s/3) sum_u exp((s/3)|u|)(|u|+16)^2 ||K_D0(u)||,
    E = epsilon + (C_D+12) delta .

Then ||F-L(F0)||_s<=E. A fine reference entry between d at X and e at X+r compares the original shortest path u=3r+e-d to the root-transported coarse path. Both path lengths are <=3|r|+8; sorting/backtracks bounds the number of fine swaps by (3|r|+8)^2<=(|u|+16)^2. For each d the map (r,e)->u is bijective, and exp(s|r|)<=exp(8s/3)exp((s/3)|u|). Bound the block matrix norm by its sum of subcell block norms and sum over 81 values of d. Also ||Q||,||P||<=1 and ||Q-P||<=6 delta: the 81 cell rows carry weights 1/9 and each differs from its fixed rooted path by at most six fine swaps; use the norm of the row on the direct sum. Hence the contact difference is <=12 delta. A fine row/column estimate on the incoming error at exponent s/3 supplies epsilon at cost <=81 exp(8s/3), since J is block-onsite unitary.

## 3. Uniform curved gap, inverse and Schur estimate

Suppose Re F0>=gamma I and ||F0||_a<=M-gamma/2 for a>0 fixed, M>=gamma. Put omega=a gamma/(4M+gamma), s=omega/2; write S_j(s)=sum_r |r|^j exp(-s|r|) (all finite). Both G0=F0^-1 and H=(Re F0-gamma I/2)^(1/2) have explicit coefficient envelopes

    g_j = (2/gamma) S_j(s),       h_j = 2 sqrt(M) S_j(s).

Proof: analytic extension of each Fourier symbol to |Im p|_infinity<=omega costs at most omega/(a-omega) M=gamma/4 in sup difference from its real momentum value. For H first extend A=Re F0-gamma I/2 as the Fourier symbol of the self-adjoint kernel, then use the convergent binomial series in I-A/M, whose norm is <=1-gamma/(4M) on the strip and whose series absolute coefficient sum is 2. Bound G0 by real accretivity plus the same perturbation. Shift Fourier contours to omega and then sum at s. One may use F2=M_2(F0;s)<=M sup_{t>=0} t^2 exp(-(a-s)t) <= 4M/(a-s)^2.

Assume both inequalities below on the current field and actual incoming D_in:

    E + 36 delta h_2^2 <= gamma/4,
    kappa := E g_0 + 36 delta F2 g_2 <= 1/2.                 (B)

Then Re F>=gamma I/4. Indeed Re L(F0)=gamma I/2+L(H*H), and by (A) it is within 36 delta h_2^2 of the manifestly positive correction L(H)*L(H). Moreover F L(G0)=I+B with ||B||_s<=kappa, again by (A); Neumann inversion in the weighted row/column algebra gives

    ||F^-1||_s <= 2 g_0,
    ||F^-1-L(G0)||_s <= 2 g_0 kappa.

Thus for the actual ratio-three retained bilinear D'=3I-3Q F^-1 Q*,

    ||D'-L(D'_flat)||_s <= 6 g_0 kappa + 36 g_0 delta,
    D'_flat=3I-3P G0 P*.

Here P is onsite, so sandwiching by it commutes exactly with the lift. If the physical coarse link V is within eta of V_U in oriented adjoint link norm in the matching frame, the corresponding comparison to the lift on V costs an additional eta M_1(D'_flat;s) by telescoping; eta is a separate gauge-block condition. Re F>=gamma/4 also maintains the positive Gaussian Pfaffian orientation whenever the original skew and Majorana reality are retained, by the straight accretive homotopy from identity. No physical signed partition normalization is inferred.

## 4. Concrete flat reference parameters and outstanding work

One may use D0=D_{mu,z} from #177 (4),(7), real |mu|<=2^-22 and |z-1|<=2^-17. The massless Wilson orbit gap #156 (14)-(15) survives the D_{0,1} flat limit by #177 (25). The real perturbation from mass and wave costs at most 512|mu|+4|z-1|<=5/32768 by #177 (21) and §5, so gamma=1/6000 is valid (1/2916-5/32768>1/6000). One can include bare D_W(0) with its separate #156 (16) gap and enlarge M once. At a=2^-24, M=2+gamma/2+81 exp(8a/3)[3 S_0(2a/3)+4+8 exp(a/3)] bounds both reference folds; use the #177 (8b) kernel envelope, the bare finite-hop row, and the contact norm 1.

This replaces the shrinking curved locality strip within the pointwise perturbative tube, not the physical closure of that tube. It is necessary to bound actual generated epsilon(s) and the curved-output mismatch to the chosen gauge predictor along one admissible tuned history, and integrate the complementary sectors plus complete interactions/sources. The coefficient of epsilon in this estimate is not <1: do not iterate it as a contraction. The November donor Run.Carried/Run.Actual conditions still require exactly that integrated membership.