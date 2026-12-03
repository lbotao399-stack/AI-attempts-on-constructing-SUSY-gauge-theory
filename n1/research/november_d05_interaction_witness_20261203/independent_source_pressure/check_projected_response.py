"""Check the signed slice-density moments with exact rational thermal traces.

The observing algebra consists of the three diagonal bins in each fixture.
The source commutes with those bins and generally fails to commute with the
positive transfer. These fixtures test the interpolation statement only.
"""
from itertools import product

import sympy as sp


def main():
    moment_checks = 0
    endpoint_checks = 0
    for normal, rates, marks in product(
        [(1,2,3), (1,3,-2), (4,-2,1)],
        [(1,3,7), (1,5,11), (8,3,1)],
        [(0,1,0), (1,0,sp.Rational(2,5))]
    ):
        vector = sp.Matrix(normal)
        reflection = sp.eye(3)-2*vector*vector.T/vector.dot(vector)
        transfer = reflection*sp.diag(*rates)*reflection.T
        source = sp.diag(*marks)
        for period in (6,8):
            powers = [transfer**k for k in range(period+1)]
            trace = powers[-1].trace()
            probabilities = [powers[-1][i,i]/trace for i in range(3)]
            mean = (source*powers[-1]).trace()/trace
            cap = max(mean, 1-mean)
            variance_cap = mean*(1-mean)
            for distance in range(period):
                arc = min(distance, period-distance)
                joint = powers[distance]*source*powers[period-distance]
                density = [joint[i,i]/(trace*probabilities[i])-mean for i in range(3)]
                assert sum(mu*h for mu,h in zip(probabilities,density)) == 0
                if arc in (0, period//2):
                    assert max(map(abs,density)) <= cap
                    endpoint_checks += 1
                    continue
                exponent = sp.Rational(2*period,period-2*arc)
                if exponent.q != 1:
                    continue
                moment = sum(mu*abs(h)**exponent for mu,h in zip(probabilities,density))
                assert moment <= variance_cap*cap**(exponent-2)
                moment_checks += 1
    print(f"PASS: {moment_checks} exact signed slice-density moments (orders 3,4,6,8),"
          f" {endpoint_checks} equal/antipodal essential-supremum checks.")


if __name__ == "__main__":
    main()
