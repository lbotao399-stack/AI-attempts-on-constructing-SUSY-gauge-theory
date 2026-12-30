"""Exact arithmetic behind the powers in tilt, concentration, history and angle.md."""
from fractions import Fraction as F
pi_up, pi_lo = F(22,7), F(333,106)
h = F(511,512); S0 = F(168,25)
assert S0 < F(27,4)                                          # below the concentration threshold
assert F(99,100)*3/pi_up**2*S0 > 2+F(1,64)                   # strong-face price, z/log(1/a) -> 3/pi^2
assert -4+2*h+2+F(1,64) == F(3,256)                          # sites * h^2 * price
assert F(3,256)-F(1,256) == F(1,128)                         # Markov at a^(1/256)
assert 1-F(1,256) >= F(99,100)+F(1,200)                      # reserve on faces above 64 tau, with b_f < 1/8
assert 2*h-2 == -F(1,256) and 1-h == F(1,512)                # physical floor and source error
for alpha in (F(1), F(1,7), F(1,1000)):
    chi = alpha/64; g = chi/32
    assert 8*g-chi == -F(3,4)*chi <= -chi/2                  # face chords after all moving levels
    assert 2*chi-1 < 0 and F(1,8) > g                        # k small against a box; R/T -> 0
    assert -alpha/8+2*chi+4*g == -6*chi+4*g < 0              # mass on the irregular sites
    terms = [2*g-chi, 2*g-6*chi+4*g, 4*g-chi, -6*chi+4*g]    # R^2 W, R^2 mass, R^4 delta^2, mass
    assert max(terms) == -F(7,8)*chi < -chi/2 == -16*g       # deficit against epsilon
print('PASS')
