"""Finite checks on reflection signs and depth loss. No continuum inference."""
from fractions import Fraction as Q
from itertools import product

# A_ThetaI = i^(b mod 2) Theta_p A_I. The anti-linear map conjugates
# the conversion coefficient of H_I. Check also multiplicative concatenation.
for b, c in product(range(24), repeat=2):
    phase = 1j**(b % 2)
    reversal = (-1)**(b*(b-1)//2)
    assert reversal * 1j**b == phase
    assert reversal * phase == phase * phase.conjugate() * 1j**b
    assert 1j**((b+c) % 2)*(-1)**(b*c) == phase*1j**(c % 2)

# At each ordered crossing choose either a creation or a removal channel.
# Use a two-mode exterior algebra and test the sign directly on every state.
def create(state, mode, dagger):
    bit = 1 << mode
    if bool(state & bit) == dagger:
        return 0, state
    return (-1)**((state & (bit-1)).bit_count()), state ^ bit


def act(state, word):
    value = 1
    for op in reversed(word):
        sign, state = create(state, *op)
        value *= sign
    return value, state if value else 0


for state in range(4):
    for dagger in (False, True):
        # theta_p a(v)=i a^dag(Rv), theta_p a^dag(v)=-i a(Rv).
        sign, ket = act(state, [(0, not dagger), (1, dagger)])
        hopping = [(1, True), (0, False)] if dagger else [(0, True), (1, False)]
        coeff, target = act(state, hopping)
        assert (1j*(-1j if dagger else 1j)*sign, ket) == (-coeff, target)

# Boundary projector in a basis where gamma_4 is off-diagonal.
def mul(a, b):
    return [[sum(x*y for x, y in zip(row, col)) for col in zip(*b)] for row in a]


def scale(a, s):
    return [[s*x for x in row] for row in a]


gamma = [[1, 0], [0, -1]]
gamma4 = [[0, 1], [1, 0]]
for sign in (-1, 1):
    P = scale([[1, sign], [sign, 1]], Q(1, 2))
    assert mul(P, P) == P
    crossed = scale(mul(mul(gamma4, gamma), P), -1)
    assert crossed == scale(mul(gamma, P), sign)
    if sign > 0:
        assert crossed != scale(mul(gamma, P), -1)  # periodic sign at exit

# Simultaneous mass update at both endpoints of the slot ratio, including
# arbitrarily large ratio changes. The old L^(3/2) weight fails here.
lost = 0
for i, j, rho, sigma in product(range(1, 9), (0, 1), (Q(1, 2), 2), (1, 2)):
    j += i
    Ai, Aj = 2**(12+i), 2**(12+j)
    Li, L = 3**(32*i), 3**(32*i*(4 if j > i else 1))
    lam = Q(L, sigma**2)
    C = 2**j
    # W_{s+1}=1, W_s=rho.
    trial = (2*Q(rho, Ai*Li)+C*(Q(rho, L)+Q(2, Aj*L)))/lam
    upper = Q(16*Aj, Ai*Li)+Q(8*C*(Aj+1), L)
    assert Aj*L*trial <= upper < Q(1, 64)
    lost += L > Li**3
# Check 4-fold jump of the log ratio as allowed by divisibility.
assert lost == 32
assert 3**128 > (3**32)**3

# Verify the retained scale window without floating point at exponents
# near the endpoints. Here ratios grow at most quadratically in the step.
for a in (Q(1, 40), Q(3, 20), Q(249, 1000)):
    alpha = (a - Q(1, 1000))/20
    eps = Q(1, 1000)
    assert 20*alpha < a < Q(1, 4) and a*(4+eps) < 1
    for bits in (400, 800, 1600):
        B, t = 1, 0
        while True:
            L = 3**(1+(t+1).bit_length())
            if (B*L)**a.denominator > 1 << (bits*a.numerator):
                break
            prev, B, t = B, B*L, t+1
        assert t and prev <= B
        assert B**a.denominator <= 1 << (bits*a.numerator)
        assert (prev*(B//prev)*L)**a.denominator > 1 << (bits*a.numerator)
        assert (B**(4*eps.denominator+eps.numerator)).bit_length() <= bits*eps.denominator
print("Reflection checks passed, 576 phases, both seams, 64 pair transports, 9 depth windows")
