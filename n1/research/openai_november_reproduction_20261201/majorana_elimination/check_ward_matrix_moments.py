"""Exact primal and dual bounds for the real ordered three-clock moment data."""
from fractions import Fraction
from itertools import product
import json
from math import ceil, floor
from pathlib import Path

from sympy import Poly, oo, symbols

from check_ward_thermal_planes import field_means


def entries(fields, symmetric):
    keys = [(k,s,i,j) for s in (1,-1) for k in (-1,0,1) for i,j in product('EB',repeat=2)]
    rows = []
    for field in fields:
        row = []
        for k,s,i,j in keys:
            direct = field[k,s,i,j]
            if symmetric:
                transpose = field[k,s,j,i]
                direct = tuple((a+b)/2 for a,b in zip(direct,transpose,strict=True))
            row.append(direct)
        rows.append(row)
    return keys,rows


def check_price(certificate, fields):
    n = certificate['period']//3
    keys,rows = entries(fields,certificate['symmetric'])
    orders = [1+k if s==1 else n+1-k for k,s,i,j in keys]
    coefficients = list(certificate['price'])
    assert len(coefficients)==24 and certificate['pad']>=0
    for i,(key,order) in enumerate(zip(keys,orders,strict=True)):
        if order in (0,n+2) and key[2]==key[3]:
            coefficients[i] += certificate['pad']
    physical = symbols('q')
    matrix = {(i,j):0 for i,j in product('EB',repeat=2)}
    for k,degree,value in zip(keys,orders,coefficients,strict=True):
        matrix[k[2:]] += value*physical**degree
    diagonal = matrix['E','E']
    determinant = 4*diagonal*matrix['B','B']-(matrix['E','B']+matrix['B','E'])**2
    for polynomial in (diagonal,determinant):
        exact = Poly(polynomial,physical)
        assert exact.eval(0)>0 and exact.count_roots(0,oo)==0

    norm = sum(map(abs,coefficients))
    allowance = Fraction(certificate['lift_error'])
    prices = [sum(c*box[int(c>0)] for c,box in zip(coefficients,row,strict=True))/norm+allowance
              for row in rows]
    assert max(prices)<0
    lower = floor(-max(prices)*10**12)

    totals = certificate['probabilities']
    assert len(totals)==len(rows) and min(totals)>=0 and sum(totals)>0
    probabilities = [Fraction(w,sum(totals)) for w in totals]
    model = [Fraction(0) for _ in keys]
    for raw,u,v,count in certificate['atoms']:
        q = Fraction(raw)
        assert q>0 and count>0 and u*u+v*v>0
        w = Fraction(count,10**17)/(1+q**(n+2))/(u*u+v*v)
        direction = {'E':u,'B':v}
        for j,((k,s,a,b),degree) in enumerate(zip(keys,orders,strict=True)):
            model[j] += w*q**degree*direction[a]*direction[b]
    residuals = []
    for j,value in enumerate(model):
        interval = [sum(p*row[j][end] for p,row in zip(probabilities,rows,strict=True)) for end in (0,1)]
        residuals.append(max(abs(x-value) for x in interval)+allowance)
    upper = ceil(max(residuals)*10**12)
    print(certificate['name'],'symmetric' if certificate['symmetric'] else 'raw',
          'distance x 1e12',lower,upper,'finite atoms',len(certificate['atoms']))
    return lower,upper


def main():
    file=Path(__file__).with_name('ward_matrix_moment_prices.json')
    q=Fraction(1,30000)
    total=Fraction(6*36**4,80)*q**6/(1-q)
    allowance=2*2*36*105*max(Fraction(103,10**27),Fraction(41,10**26),total/(1-total))
    for certificate in json.loads(file.read_text()):
        assert certificate['period']==36 and Fraction(certificate['lift_error'])>=allowance
        fields = field_means() if certificate['name']=='four origins' else field_means(complete=True)
        bounds = check_price(certificate,fields)
        assert 0 < bounds[0] <= bounds[1]


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable certificate assertions')
    main()
