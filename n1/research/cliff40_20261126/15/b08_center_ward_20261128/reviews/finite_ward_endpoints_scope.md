# Independent review of the finite-period Ward roots

The full compact Ward quotient has no zero in $I=[-1/2592,1/2592]$ at $N=9,12,\ldots,36$. It has one simple zero in $I$ at each of $N=39,42$. The [theorem](finite_ward_endpoints.md) and its [checker](check_finite_ward_endpoints.py) have SHA-256 `839d54919da5b9ff209dedeb110052dfb41509fdc7de7529fb35dc754f291592` and `1e83a5ab0ef0092cd19eb162825295dc5b7be15ecd3b34c86cd9e1847248892e`, respectively.

I independently enumerated all $N^3$ spatial grid points, grouped equal unsigned permutation classes by counting their occurrences, and evaluated the six rows of (10) at the integer times $t-1,t,t+1$. I took centered differences of the undifferentiated $T_0,S_0$ traces before forming the two products. This uses the periodic difference image for $G_-$ and the antiperiodic sum image for the temporal spin coefficient $U$. In the zero spatial mode the six resulting entries, in row order $(c_1,c_2,\tau_1,\tau_2,s_1,s_2)$, are $12/N^4$ times

$$
(-\mathrm{scalar},\ 3U,\ 2\partial_0^c U,\ -2\partial_0^c\mathrm{scalar},\ -\partial_0^c U,\ 3\partial_0^c\mathrm{scalar}).
$$

Here $U$ and $\mathrm{scalar}$ are the two finite powers in (13), regular at $m=0$. With $b=1+m$, the derivatives interchange the two entries and multiply by $-(b-b^{-1})/2$. Both thermal images and the compact harmonic contribution are included. For $N=9$, the shifted times are 2 and 4. Their cyclic distances from the source exceed the clover contact radius one. The original mass prescription also admits $N=6$, where the time-one term requires a separate computation. [Reference rows (10)–(15)](../../b08_physical/determinant/all_period_reference_determinant.md) · [Original mass prescription](../../b08_physical/determinant/sources/original_b08.md)

I ran the frozen 128-bit Arb checker and separately used 160-bit Arb arithmetic with the literal time shifts above. The independent evaluation on closed mass subintervals enclosed both the determinant and the first mass derivative of the quotient. At each of the twelve periods it gave $c_1\tau_2-c_2\tau_1>0$ and $49/50<\partial_m\mathfrak m_{N,0}<53/50$ on all of $I$. In order of increasing period, the numbers of accepted subintervals were $2,2,2,4,4,4,4,8,8,8,16,16$. The lower endpoint is consequently the minimum. I obtained $263571<10^6\mathfrak m_{9,0}(-1/2592)<263572$, $119<10^6\mathfrak m_{36,0}(-1/2592)<120$, and the stated lower bound 119 at every intervening period. At $N=39,42$ the lower-endpoint values fall in $(-26,-25)$ and $(-122,-121)$ in the same units. Direct opposite signs at the ends of each bracket give

$$
-360841<10^9m_{*,39}<-360840,\qquad -265249<10^9m_{*,42}<-265248.
$$

For each tested $N$ the six physical rows scaled by $g^{-2}$ converge in $C^1(I)$ to the reference rows. The reference determinant has a strictly positive minimum. Division therefore gives $C^1(I)$ convergence of the quotient. Compactness preserves the strict slope inequalities and the strict endpoint and bracket signs for all sufficiently small $g>0$. Taking the minimum of twelve positive thresholds yields a single positive coupling threshold for this finite set. Thus 39 is the first tested period admitting a root on the cap. On $g_N^2=K_0/\log N$, the finite result applies if the couplings lie below the respective thresholds. It gives neither a numerical threshold for a prescribed $K_0$ nor a result along the infinite sequence of periods. [Compact convergence, section 1 and (4)](../../b08_physical/determinant/sources/compact_ward_root.md)

Signed by OpenAI Codex, independent scientific scope reviewer for Li Botao, November 29, 2026.
