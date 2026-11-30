"""Certify the angular mass-window inequalities with rational Taylor remainders."""
from fractions import Fraction as F
from math import factorial


def exp_upper(x):
    terms = 48
    partial = sum(x**k / factorial(k) for k in range(terms + 1))
    return partial + x**(terms + 1) / factorial(terms + 1) / (1 - x/(terms + 2))


def log_lower(x):
    assert x >= 1
    y = (x-1)/(x+1)
    return 2*sum(y**(2*k+1)/(2*k+1) for k in range(24))


def returns(axes, limit):
    # In each axis the numbers of positive and negative letters must agree.
    axis = [F(1, factorial(k)**2) for k in range(limit + 1)]
    powers = [F(1)] + [F(0)] * limit
    for _ in range(axes):
        powers = [sum(powers[i]*axis[k-i] for i in range(k+1)) for k in range(limit + 1)]
    return [factorial(2*k)*powers[k] for k in range(limit+1)]


def check_direct(axes, depth, lam, mass):
    u = 18*mass + F(1,5000)
    a = 2*axes
    for _ in range(depth):
        a = a*a - 2*axes
    moment_upper = (1 - 1/exp_upper(4*lam))/(4*lam)
    power = 2**depth
    rate_exp_upper = a*exp_upper(power*2*lam*u)*moment_upper**(power*(axes-1))
    assert rate_exp_upper < F(9999,10000)
    return u


def check_direct_flat(axes, lam, mass):
    u = 18*mass + F(1,10**6)
    counts = returns(axes, 16)
    partial = sum(counts[k]/(2*k*(2*axes)**(2*k)) for k in range(1,17))
    moment_upper = (1 - 1/exp_upper(4*lam))/(4*lam)
    assert 2*axes * exp_upper(2*lam*u-partial)*moment_upper**(axes-1) < F(99999,100000)
    return u


def check_forced(axes, lam, mass):
    u = mass + F(1,10**6)
    counts = returns(axes, 16)
    partial = sum(counts[k]/(2*k*(2*axes)**(2*k)) for k in range(1,17))
    log_argument = (1+4*lam/3)**(axes-1)/(2*axes)
    margin = log_lower(log_argument) + partial - 2*lam*u
    assert margin > F(1,100000)
    return u


if __name__ == '__main__':
    assert returns(4,5)[1:] == [8,168,5120,190120,7939008]
    for args in [(4,1,F(5,4),F(63,1000)), (3,2,F(25,16),F(7,200))]:
        print('direct',args[0],'axes, b =',args[-1], 'and u =',check_direct(*args))
    for args in [(4,F(5,4),F(633,10000)),(3,F(25,16),F(709,20000))]:
        print('direct flat',args[0],'axes, b =',args[-1],'and u =',check_direct_flat(*args))
    for args in [(4,F(19,8),F(4803,10000)), (3,F(25,8),F(103,400))]:
        print('forced',args[0],'axes, b =',args[-1], 'and u =',check_forced(*args))
